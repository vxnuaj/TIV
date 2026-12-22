"""Modal back end for the GPU litmus stress runs (scripts/litmus_gpu.py drives it).

run_tests (L4, sm_89), run_tests_b200 (B200, sm_100) and run_tests_mc (two B200s, multicast): for each test, prints the kernel in generic form (for the local interpreter),
translates it to bytecode, compiles it with tileiras at each requested level for sm_89, and runs it
with tile_runner4, which repeats the launch and histograms the per-instance result pairs.
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
vol = modal.Volume.from_name("tiv-cuda-tile")
BIN = "/vol/v13.5.0/bin"
gpu_image = (modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
             .add_local_file(ROOT / "scripts" / "modal" / "tile_runner4.cpp", "/work/tile_runner4.cpp")
             .add_local_file(ROOT / "scripts" / "modal" / "mc_runner.cpp", "/work/mc_runner.cpp"))
app = modal.App("tiv-litmus_full")


def _sh(cmd, timeout=300):
    import subprocess
    try:
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"


def _run(tests: list, ti_levels: list, sm: str, runner: str = "tile_runner4") -> dict:
    import os
    rc, _, err = _sh(f"g++ -O2 /work/{runner}.cpp -o /work/{runner} -I/usr/local/cuda/include "
                     "-L/usr/local/cuda/lib64 -L/usr/local/cuda/lib64/stubs -lcuda")
    meta = _sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; tileiras --version | tail -1")[1]
    if rc:
        return {"meta": meta, "error": err, "results": []}
    results = []
    for t in tests:
        d = f"/work/{t['name']}"
        os.makedirs(d, exist_ok=True)
        open(f"{d}/k.mlir", "w").write(t["mlir"])
        open(f"{d}/spec.txt", "w").write(t["spec"])
        row = {"name": t["name"]}
        rc, so, err = _sh(f"{BIN}/cuda-tile-opt {d}/k.mlir --mlir-print-op-generic")
        row["generic"] = so if rc == 0 else None
        if rc:
            row["error"] = f"PARSE_ERROR {err[:1200]}"
            print(t["name"], row["error"][:400], flush=True)
            results.append(row)
            continue
        rc, _, err = _sh(f"{BIN}/cuda-tile-translate {d}/k.mlir --mlir-to-cudatilebc --no-implicit-module -o {d}/k.tilebc")
        if rc:
            row["error"] = f"TRANSLATE_ERROR {err[-600:]}"
            print(t["name"], row["error"][:400], flush=True)
            results.append(row)
            continue
        for ti in ti_levels:
            cub = f"{d}/t{ti}.cubin"
            rc, _, err = _sh(f"tileiras --gpu-name {sm} --opt-level={ti} {d}/k.tilebc -o {cub}")
            if rc:
                row[f"t{ti}"] = f"COMPILE_ERROR {err[-600:]}"
                print(t["name"], ti, row[f"t{ti}"][:400], flush=True)
                continue
            rc, so, err = _sh(f"/work/{runner} {cub} kernel {d}/spec.txt", timeout=t.get("timeout", 120))
            row[f"t{ti}"] = so.strip() if rc == 0 else f"RUN_ERROR rc={rc} {err[-300:]}"
            print(t["name"], ti, row[f"t{ti}"][:200], flush=True)
        results.append(row)
    return {"meta": meta, "results": results}


@app.function(image=gpu_image, gpu="L4", volumes={"/vol": vol}, timeout=3600, cpu=4)
def run_tests(tests: list, ti_levels: list) -> dict:
    return _run(tests, ti_levels, "sm_89")


@app.function(image=gpu_image, gpu="B200", volumes={"/vol": vol}, timeout=3600, cpu=4)
def run_tests_b200(tests: list, ti_levels: list) -> dict:
    """Blackwell (sm_100), for operations Ada does not have (`mmaf_scaled`)."""
    return _run(tests, ti_levels, "sm_100")


@app.function(image=gpu_image, gpu="B200:2", volumes={"/vol": vol}, timeout=3600, cpu=4)
def run_tests_mc(tests: list, ti_levels: list) -> dict:
    """Two NVSwitch-connected B200s (sm_100) for the multimem operations: mc_runner builds a
    multicast group with one replica per GPU and launches on GPU 0 (MD-30)."""
    return _run(tests, ti_levels, "sm_100", "mc_runner")

