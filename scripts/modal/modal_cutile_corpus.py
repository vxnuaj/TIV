"""Harvest realistic Tile IR from NVIDIA's cuTile Python samples (coverage audit).

Runs each sample in NVIDIA/cutile-python@a25c2de/samples on an L4 with CUDA_TILE_DUMP_BYTECODE set,
converts every dumped .tileirbc to MLIR text with the pinned cuda-tile-translate, and returns them.
The local entrypoint writes them to experiments/optimizer/realistic/cutile_<sample>_<n>.mlir, so that
scripts/modal/modal_optimize.py and scripts/coverage.py treat them like the rest of the corpus.

Usage:  .venv/bin/modal run scripts/modal/modal_cutile_corpus.py
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
CUTILE_COMMIT = "a25c2de"
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("git")
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install("cuda-tile", "numpy")
    .run_commands(f"git clone https://github.com/NVIDIA/cutile-python.git /cutile && cd /cutile && git checkout -q {CUTILE_COMMIT}")
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-cutile-corpus", image=image)
BIN = "/vol/v13.5.0/bin"
SAMPLES = ["VectorAddition", "MatMul", "BatchMatMul", "LayerNorm", "Transpose", "AttentionFMHA", "MoE", "FFT"]


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=3600)
def harvest() -> dict:
    import glob, os, subprocess

    log, out = [], {}

    def sh(cmd, env=None, timeout=900):
        try:
            p = subprocess.run(cmd, shell=True, capture_output=True, text=True, env=env, timeout=timeout)
            log.append(f"$ {cmd}\nrc={p.returncode}\n{p.stdout[-2000:]}{p.stderr[-4000:]}")
            return p.returncode
        except subprocess.TimeoutExpired:
            log.append(f"$ {cmd}\nTIMEOUT")
            return -1

    sh("pip show cuda-tile torch | grep -E '^(Name|Version)'; nvidia-smi --query-gpu=name,driver_version --format=csv")
    sh(f"{BIN}/cuda-tile-translate --help | grep -i cudatilebc")
    for s in SAMPLES:
        d = f"/dump/{s}"
        os.makedirs(d, exist_ok=True)
        env = dict(os.environ, CUDA_TILE_DUMP_BYTECODE=d)
        sh(f"cd /cutile/samples && python {s}.py", env=env)
        for i, bc in enumerate(sorted(glob.glob(f"{d}/*.tileirbc"))):
            mlir = bc[:-len(".tileirbc")] + ".mlir"
            if sh(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir {bc} -o {mlir}") == 0:
                out[f"cutile_{s}_{i}.mlir"] = (f"// Harvested from NVIDIA/cutile-python@{CUTILE_COMMIT} samples/{s}.py "
                                               f"({os.path.basename(bc)})\n" + open(mlir).read())
    return {"log": "\n".join(log), "files": out}


@app.local_entrypoint()
def main():
    r = harvest.remote()
    dst = ROOT / "experiments" / "optimizer" / "realistic"
    dst.mkdir(parents=True, exist_ok=True)
    for name, text in r["files"].items():
        (dst / name).write_text(text)
    (ROOT / "experiments" / "out").mkdir(parents=True, exist_ok=True)
    (ROOT / "experiments" / "out" / "cutile_harvest_log.txt").write_text(r["log"])
    print(len(r["files"]), "kernels harvested:", sorted(r["files"]))
