"""Triton kernels through NVIDIA's Triton-to-Tile IR backend, for TIV (B.1).

Compiles experiments/triton/kernels/kernels.py with the triton_tileir 3.7.1 wheel (Tile IR 13.4) and
ENABLE_TILE=1 on an L4, collects every .tileir bytecode file from the Triton cache, converts each
to MLIR text with the pinned 13.5 cuda-tile-translate (3.7.1 caches text already), and runs cuda-tile-optimize at -O0..-O3 with
generic-form printing (as scripts/modal/modal_optimize.py does for the cuTile corpus).

Usage:  .venv/bin/modal run scripts/modal/modal_triton_tileir.py
Writes experiments/out/triton_tileir/<kernel>_<hash>.O<N>[.generic].mlir and log.txt.
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
WHEEL = ("https://github.com/triton-lang/Triton-to-tile-IR/releases/download/v3.7.1-tileir-13.4.0/"
         "triton_tileir-3.7.1%2Btileir13.4.0-cp312-cp312-linux_x86_64.whl")
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("wget")
    .pip_install("torch", "numpy", index_url="https://download.pytorch.org/whl/cu130")
    .run_commands(f"wget -q -O /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl '{WHEEL}'",
                  "pip install --no-cache-dir --no-deps --target /opt/triton_tileir /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl")
    .add_local_file(ROOT / "experiments" / "triton" / "kernels" / "kernels.py", "/work/kernels.py")
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-triton-tileir", image=image)
BIN = "/vol/v13.5.0/bin"


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=3600)
def run() -> dict:
    import glob, os, subprocess
    log, files = [], {}

    def sh(cmd, timeout=900):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        log.append(f"$ {cmd}\nrc={p.returncode}\n{p.stdout[-1500:]}{p.stderr[-3000:]}")
        return p.returncode, p.stdout, p.stderr

    sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader")
    sh(f"{BIN}/cuda-tile-optimize --version")
    sh("cd /work && PYTHONPATH=/opt/triton_tileir ENABLE_TILE=1 TRITON_CACHE_DIR=/tmp/tc python kernels.py /work/out_tileir",
       timeout=2400)
    for bc in sorted(glob.glob("/tmp/tc/**/*.tileir", recursive=True)):
        name = f"{pathlib.Path(bc).stem}_{pathlib.Path(bc).parent.name[:8]}"
        # triton_tileir 3.7.1 caches MLIR text under the .tileir name; bytecode is converted.
        if open(bc, "rb").read(1) == b"\x7f":
            rc, _, err = sh(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir {bc} -o /tmp/{name}.mlir")
            if rc != 0:
                files[f"{name}.translate_error.txt"] = err
                continue
        else:
            sh(f"cp {bc} /tmp/{name}.mlir")
        files[f"{name}.mlir"] = open(f"/tmp/{name}.mlir").read()
        for lvl in range(4):
            rc, _, err = sh(f"{BIN}/cuda-tile-optimize --opt-level={lvl} /tmp/{name}.mlir -o /tmp/o.mlir")
            if rc != 0:
                files[f"{name}.O{lvl}.error.txt"] = err
                continue
            files[f"{name}.O{lvl}.mlir"] = open("/tmp/o.mlir").read()
            rc, gen, err = sh(f"{BIN}/cuda-tile-opt --mlir-print-op-generic /tmp/o.mlir")
            files[f"{name}.O{lvl}.generic.mlir"] = gen if rc == 0 else f"// rc={rc}\n// {err}"
    return {"log": "\n".join(log), "files": files}


@app.local_entrypoint()
def main():
    r = run.remote()
    d = ROOT / "experiments" / "out" / "triton_tileir"
    d.mkdir(parents=True, exist_ok=True)
    for k, v in r["files"].items():
        (d / k).write_text(v)
    (d / "log.txt").write_text(r["log"])
    print(r["log"][-4000:])
    print(sorted(r["files"]))
