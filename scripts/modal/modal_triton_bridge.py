"""Differential test of NVIDIA's Triton-to-Tile IR backend on an L4.

Installs torch (cu130) with its matching upstream Triton, plus the triton_tileir 3.7.1 wheel
(Tile IR 13.4) into an isolated directory as documented in the incubator's INSTALL.md. Runs
experiments/triton/kernels/kernels.py under the PTX backend and under the Tile IR backend, then compares
both against the PyTorch reference and against each other.
Usage:  .venv/bin/modal run scripts/modal/modal_triton_bridge.py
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
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .run_commands(f"wget -q -O /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl '{WHEEL}'",
                  "pip install --no-cache-dir --no-deps --target /opt/triton_tileir /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl")
    .add_local_file(ROOT / "experiments" / "triton" / "kernels" / "kernels.py", "/work/kernels.py")
)
app = modal.App("tiv-triton-bridge", image=image)


@app.function(gpu="L4", timeout=3600)
def run() -> dict:
    import subprocess
    out = {}
    meta = subprocess.run("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; pip show torch triton | grep -E '^(Name|Version)'",
                          shell=True, capture_output=True, text=True).stdout
    for name, env in (("ptx", ""), ("tileir", "PYTHONPATH=/opt/triton_tileir ENABLE_TILE=1 TRITON_CACHE_DIR=/tmp/tc ")):
        p = subprocess.run(f"cd /work && {env}python kernels.py /work/out_{name}", shell=True, capture_output=True, text=True)
        out[name] = f"rc={p.returncode}\n{p.stdout}\n{p.stderr[-3000:]}"
    cmp = subprocess.run(["python", "-c", """
import torch
a=torch.load('/work/out_ptx/results.pt'); b=torch.load('/work/out_tileir/results.pt')
for k in a:
    x,y=a[k][0],b[k][0]
    if x.dtype.is_floating_point: print(k,'ptx_vs_tileir_max_abs_diff',(x.float()-y.float()).abs().max().item())
    else: print(k,'ptx_vs_tileir_mismatches',(x!=y).sum().item())
"""], capture_output=True, text=True)
    out["compare"] = cmp.stdout + cmp.stderr[-2000:]
    tc = subprocess.run("find /tmp/tc -name '*.tileir*' -o -name '*.tilebc' | head -20", shell=True, capture_output=True, text=True).stdout
    out["meta"], out["tile_cache"] = meta, tc
    return out


@app.local_entrypoint()
def main():
    r = run.remote()
    d = ROOT / "experiments" / "out" / "triton_bridge"
    d.mkdir(parents=True, exist_ok=True)
    text = f"{r['meta']}\n===== PTX backend\n{r['ptx']}\n===== Tile IR backend\n{r['tileir']}\n===== PTX vs Tile IR\n{r['compare']}\n===== Tile IR cache files\n{r['tile_cache']}"
    (d / "log.txt").write_text(text)
    print(text[-5000:])
