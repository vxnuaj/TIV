"""GPU confirmation of the loop-split witnesses (spec §12a / §8.5).

For each witness, compiles the cuda-tile-optimize -O0 and -O3 outputs (experiments/out/loopsplit)
to Tile IR bytecode with the pinned cuda-tile-translate (Modal volume), then to a cubin with
tileiras from CUDA Toolkit 13.5, launches both on an L4 (sm_89), and records the stored value.
Also records `tileiras --version`, the driver version, and every command's output.

Usage:  .venv/bin/modal run scripts/modal/modal_gpu_confirm.py
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
CUDA_IMAGE = "nvidia/cuda:13.5.0-devel-ubuntu24.04"
image = (
    modal.Image.from_registry(CUDA_IMAGE, add_python="3.12")
    .add_local_file(ROOT / "scripts" / "modal" / "tile_runner.cpp", "/work/tile_runner.cpp")
    .add_local_dir(ROOT / "experiments" / "out", "/work/in", ignore=["gpu_confirm/**", "*.generic.mlir", "*.json"])
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-gpu-confirm", image=image)
BIN = "/vol/v13.5.0/bin"

CASES = [
    # (dir/stem, gpu args after "out", expected original, expected if defect)
    ("loopsplit/family1_signed_max_dynamic", ["i32:0", "i32:4", "i32:2147483647"], 6, 4006),
    ("loopsplit/family1_signed_max_dynamic", ["i32:0", "i32:4", "i32:1"], 2006, 2006),  # control
    ("loopsplit/family2_unsigned_dynamic", ["i64:3", "i64:27", "i64:2"], 48, 1056),
    ("loopsplit/family2_unsigned_dynamic", ["i64:3", "i64:27", "i64:15"], 2036, 2036),  # control
    # variants found by scripts/coverage.py (evaluator predictions)
    ("corpus/split_le_step3", ["i32:2147483647"], 10155, 155),
    ("corpus/split_le_step3", ["i32:10"], None, None),  # control: O0 == O3 expected
    ("corpus/split_unsigned_step2", ["i64:-1"], 16240, 240),
    ("corpus/split_unsigned_step2", ["i64:10"], None, None),  # control
]


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=1800)
def confirm() -> dict:
    import subprocess

    log = []

    def sh(cmd):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True)
        log.append(f"$ {cmd}\nrc={p.returncode}\n{p.stdout}{p.stderr}")
        return p.returncode, p.stdout.strip(), p.stderr.strip()

    sh("nvidia-smi --query-gpu=name,driver_version,compute_cap --format=csv")
    sh("which tileiras; tileiras --version; nvcc --version | tail -2")
    rc, _, _ = sh("g++ -O2 /work/tile_runner.cpp -o /work/tile_runner -I/usr/local/cuda/include "
                  "-L/usr/local/cuda/lib64 -L/usr/local/cuda/lib64/stubs -lcuda")
    if rc:
        return {"log": "\n".join(log), "results": []}
    results = []
    sh("mkdir -p /work/loopsplit /work/corpus")
    for stem in sorted({c[0] for c in CASES}):
        for lvl in (0, 3):
            src = f"/work/in/{stem}.O{lvl}.mlir"
            bc, cubin = f"/work/{stem}.O{lvl}.tilebc", f"/work/{stem}.O{lvl}.cubin"
            sh(f"{BIN}/cuda-tile-translate {src} --mlir-to-cudatilebc --no-implicit-module -o {bc}")
            sh(f"tileiras --gpu-name sm_89 {bc} -o {cubin}")
    for stem, args, exp_orig, exp_defect in CASES:
        row = {"kernel": stem, "args": args, "expected_original": exp_orig, "expected_if_defect": exp_defect}
        for lvl in (0, 3):
            rc, out, err = sh(f"/work/tile_runner /work/{stem}.O{lvl}.cubin kernel 1 out {' '.join(args)}")
            row[f"O{lvl}"] = out if rc == 0 else f"ERROR rc={rc}: {err[-300:]}"
        results.append(row)
    return {"log": "\n".join(log), "results": results}


@app.local_entrypoint()
def main():
    import json

    r = confirm.remote()
    out = ROOT / "experiments" / "out" / "gpu_confirm"
    out.mkdir(parents=True, exist_ok=True)
    (out / "log.txt").write_text(r["log"])
    (out / "results.json").write_text(json.dumps(r["results"], indent=2))
    print(json.dumps(r["results"], indent=2))
    print("log:", out / "log.txt")
