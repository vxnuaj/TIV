"""Report the NVIDIA driver and max CUDA version on a Modal GPU host (seconds of L4 time).

Usage:  .venv/bin/modal run scripts/modal/modal_gpu_probe.py
"""
import modal

app = modal.App("tiv-gpu-probe", image=modal.Image.debian_slim())


@app.function(gpu="L4", timeout=300)
def probe() -> str:
    import subprocess

    return subprocess.run(
        "nvidia-smi; nvidia-smi --query-gpu=name,driver_version,compute_cap --format=csv",
        shell=True, capture_output=True, text=True,
    ).stdout


@app.local_entrypoint()
def main():
    print(probe.remote())
