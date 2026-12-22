"""Run experiments/optimizer/cutile/loopsplit_cutile.py with the latest cuTile Python on an L4.

Records package versions and the dumped Tile IR, and saves both to experiments/out/cutile_bug/.
Usage:  .venv/bin/modal run scripts/modal/modal_cutile_bug.py
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install("cuda-tile", "numpy")
    .add_local_file(ROOT / "experiments" / "optimizer" / "cutile" / "loopsplit_cutile.py", "/work/loopsplit_cutile.py")
)
app = modal.App("tiv-cutile-bug", image=image)


@app.function(gpu="L4", timeout=1200)
def run() -> dict:
    import glob, os, subprocess

    env = dict(os.environ, CUDA_TILE_DUMP_TILEIR="/dump")
    meta = subprocess.run("pip show cuda-tile torch | grep -E '^(Name|Version)'; "
                          "nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; tileiras --version | tail -1",
                          shell=True, capture_output=True, text=True).stdout
    p = subprocess.run("cd /work && python loopsplit_cutile.py", shell=True, capture_output=True, text=True, env=env)
    dumps = {os.path.basename(f): open(f).read() for f in sorted(glob.glob("/dump/*"))}
    return dict(meta=meta, stdout=p.stdout, stderr=p.stderr[-4000:], rc=p.returncode, dumps=dumps)


@app.local_entrypoint()
def main():
    r = run.remote()
    out = ROOT / "experiments" / "out" / "cutile_bug"
    out.mkdir(parents=True, exist_ok=True)
    (out / "log.txt").write_text(f"{r['meta']}\nrc={r['rc']}\n{r['stdout']}\n{r['stderr']}")
    for name, text in r["dumps"].items():
        (out / name).write_text(text)
    print(r["meta"]); print(r["stdout"]); print(r["stderr"][-1500:])
