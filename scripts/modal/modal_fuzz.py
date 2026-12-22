"""Modal back end for the differential fuzzer (scripts/fuzz/campaign.py drives it).

optimize_batch: CPU. For each program, prints the pass-by-pass pipeline as MLIR generic form
  S0 parse only
  S1 canonicalize
  S2 canonicalize, cse                                  (= -O1)
  S3 canonicalize, cse, cuda-tile-licm                  (= -O2)
  S4 ... , loop-split{split-threshold=1}
  S5 ... , canonicalize                                 (= -O3)
  plus the custom-syntax output of `cuda-tile-optimize --opt-level=0` and `--opt-level=3`.
gpu_batch: L4. For each item, compiles IR at O0 and O3 with tileiras at -O0 and -O3 and runs the
  requested configurations with tile_runner2, returning buffer contents.
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
vol = modal.Volume.from_name("tiv-cuda-tile")
BIN = "/vol/v13.5.0/bin"
cpu_image = modal.Image.debian_slim(python_version="3.12").apt_install("libstdc++6")
gpu_image = (modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
             .add_local_file(ROOT / "scripts" / "modal" / "tile_runner2.cpp", "/work/tile_runner2.cpp"))
app = modal.App("tiv-fuzz")

STEPS = {
    "S0": "",
    "S1": "canonicalize",
    "S2": "canonicalize,cse",
    "S3": "canonicalize,cse,cuda-tile-licm",
    "S4": "canonicalize,cse,cuda-tile-licm,loop-split{split-threshold=1}",
    "S5": "canonicalize,cse,cuda-tile-licm,loop-split{split-threshold=1},canonicalize",
}


def _sh(cmd, timeout=120):
    import subprocess
    try:
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT"


def _optimize_one(item):
    import os, tempfile
    name, text = item
    d = tempfile.mkdtemp()
    src = os.path.join(d, "in.mlir")
    open(src, "w").write(text)
    out = {"name": name}
    for k, passes in STEPS.items():
        pipe = f"--pass-pipeline='builtin.module(cuda_tile.module(cuda_tile.entry({passes})))'" if passes else ""
        rc, so, se = _sh(f"{BIN}/cuda-tile-opt {src} {pipe} --mlir-print-op-generic")
        out[k] = so if rc == 0 else None
        out[k + "_err"] = se[-2000:] if rc else ""
    for lvl in (0, 3):
        o = os.path.join(d, f"o{lvl}.mlir")
        rc, so, se = _sh(f"{BIN}/cuda-tile-optimize --opt-level={lvl} {src} -o {o}")
        out[f"O{lvl}"] = open(o).read() if rc == 0 else None
        out[f"O{lvl}_err"] = se[-2000:] if rc else ""
        if rc == 0:
            rc2, so2, _ = _sh(f"{BIN}/cuda-tile-opt {o} --mlir-print-op-generic")
            out[f"O{lvl}_generic"] = so2 if rc2 == 0 else None
    return out


@app.function(image=cpu_image, volumes={"/vol": vol}, cpu=16, timeout=3600)
def optimize_batch(items: list) -> list:
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(16) as ex:
        return list(ex.map(_optimize_one, items))


@app.function(image=cpu_image, volumes={"/vol": vol}, cpu=2, timeout=600)
def optimize_level(text: str, level: int) -> dict:
    """One input, one level, for `tiv optimize-and-verify` (spec §6.2): the generic-form
    import of the input, `cuda-tile-optimize --opt-level=N` (no other flags) output in custom and
    generic form, its stderr, and the tool's --version."""
    import os, tempfile
    d = tempfile.mkdtemp()
    src = os.path.join(d, "in.mlir"); open(src, "w").write(text)
    out = {"level": level}
    rc, so, se = _sh(f"{BIN}/cuda-tile-opt {src} --mlir-print-op-generic")
    out["input_generic"] = so if rc == 0 else None
    out["input_err"] = se[-4000:]
    o = os.path.join(d, "out.mlir")
    rc, so, se = _sh(f"{BIN}/cuda-tile-optimize --opt-level={level} {src} -o {o}")
    out["optimized"] = open(o).read() if rc == 0 else None
    out["stderr"] = se[-8000:]
    out["returncode"] = rc
    if rc == 0:
        rc2, so2, se2 = _sh(f"{BIN}/cuda-tile-opt {o} --mlir-print-op-generic")
        out["optimized_generic"] = so2 if rc2 == 0 else None
    out["version"] = _sh(f"{BIN}/cuda-tile-optimize --version")[1]
    return out


@app.function(image=gpu_image, gpu="L4", volumes={"/vol": vol}, timeout=3600, cpu=8)
def gpu_batch(items: list) -> dict:
    """items: [{name, O0, O3, spec, configs: [(ir_level, tileiras_level), ...]}] (custom syntax)."""
    import os
    rc, _, err = _sh("g++ -O2 /work/tile_runner2.cpp -o /work/tile_runner2 -I/usr/local/cuda/include "
                     "-L/usr/local/cuda/lib64 -L/usr/local/cuda/lib64/stubs -lcuda")
    meta = _sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; tileiras --version | tail -1")[1]
    if rc:
        return {"meta": meta, "error": err, "results": []}
    results = []
    for it in items:
        d = f"/work/{it['name']}"
        os.makedirs(d, exist_ok=True)
        open(f"{d}/spec.txt", "w").write(it["spec"])
        row = {"name": it["name"]}
        for ir in sorted({c[0] for c in it["configs"]}):
            open(f"{d}/ir{ir}.mlir", "w").write(it[f"O{ir}"])
            _sh(f"{BIN}/cuda-tile-translate {d}/ir{ir}.mlir --mlir-to-cudatilebc --no-implicit-module -o {d}/ir{ir}.tilebc")
        for ir, ti in it["configs"]:
            cub = f"{d}/ir{ir}_t{ti}.cubin"
            rc, _, err = _sh(f"tileiras --gpu-name sm_89 --opt-level={ti} {d}/ir{ir}.tilebc -o {cub}", timeout=300)
            if rc:
                row[f"ir{ir}_t{ti}"] = f"COMPILE_ERROR {err[-500:]}"
                continue
            rc, so, err = _sh(f"/work/tile_runner2 {cub} kernel {d}/spec.txt", timeout=60)
            row[f"ir{ir}_t{ti}"] = so.strip() if rc == 0 else f"RUN_ERROR rc={rc} {err[-300:]}"
        results.append(row)
    return {"meta": meta, "results": results}
