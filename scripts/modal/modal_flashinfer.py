"""Harvest Tile IR from FlashInfer's own cuTile backend, as scripts/modal/modal_tilegym.py does for TileGym.

Runs TileGym's own pytest files, one Modal container per file, with CUDA_TILE_DUMP_BYTECODE set,
keeps every dumped .tileirbc (the optimizer's real input) together with its MLIR text from the pinned
cuda-tile-translate (v13.5.0), and returns the unique kernels with the pytest output of each file.
The local entrypoint writes experiments/tilegym/kernels/<entry name>_<hash>.{tileirbc,mlir} and
appends one record per test file to experiments/tilegym/harvest.jsonl.

The bytecode is kept because the textual form of v13.5.0 does not round-trip: `load_ptr_tko` with a
padding value and no mask prints as `%src, %pad`, which the parser reads as a mask.

Usage:
  .venv/bin/modal run scripts/modal/modal_tilegym.py                       # all test files, L4, first config
  .venv/bin/modal run scripts/modal/modal_tilegym.py --gpu B200 --full --files a.py,b.py
"""
import json
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
TILEGYM_COMMIT = "ebae13b348ae"   # flashinfer-ai/flashinfer main, 7 Dec 2026
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("git")
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install("cuda-tile[tileiras]==1.8.1", "numpy", "pytest", "pytest-timeout", "einops")
    .run_commands(
        f"git clone https://github.com/flashinfer-ai/flashinfer.git /tg && cd /tg && git checkout -q {TILEGYM_COMMIT} && git submodule update --init --recursive -q || true",
        "cd /tg && grep -vE '^[[:space:]]*#|^[[:space:]]*$|^torch' scripts/requirements.txt > /tmp/req.txt && pip install -r /tmp/req.txt einops ninja",
        "cd /tg && BUILD_NVEP=0 BUILD_NIXL_EP=0 BUILD_NCCL_EP=0 pip install --no-build-isolation --no-deps -e . || pip install --no-deps -e .",
        "python -c 'import flashinfer, tqdm; print(flashinfer.__version__)'",
    )
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-flashinfer", image=image)
BIN = "/vol/v13.5.0/bin"


def _harvest(test_file: str, full: bool, limit: int = 1500) -> dict:
    import glob, hashlib, os, re, subprocess

    import shutil
    d = "/dump"
    shutil.rmtree(d, ignore_errors=True)   # containers are reused across test files
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, CUDA_TILE_DUMP_BYTECODE=d)
    # full: every configuration except the benchmarks (test_perf*), which only time kernels already compiled
    opts = '-k "not perf and not benchmark"' 
    cmd = f"cd /tg && timeout {limit} python -m pytest -q -p no:cacheprovider --timeout 600 {opts} {test_file}"
    p = subprocess.run(cmd, shell=True, capture_output=True, text=True, env=env)
    tail = (p.stdout + p.stderr)[-6000:]
    summ = re.findall(r"=+ (.*?(?:passed|failed|skipped|error|deselected|no tests ran).*?) =+", p.stdout)
    gpu = subprocess.run("nvidia-smi --query-gpu=name --format=csv,noheader", shell=True,
                         capture_output=True, text=True).stdout.strip()
    files, bad = {}, []
    for bc in sorted(glob.glob(f"{d}/**/*.tileirbc", recursive=True)):
        mlir = "/tmp/k.mlir"
        r = subprocess.run(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir {bc} -o {mlir}", shell=True,
                           capture_output=True, text=True)
        if r.returncode != 0:
            bad.append({"bytecode": os.path.basename(bc), "err": r.stderr[-500:]})
            continue
        text = open(mlir).read()
        raw = open(bc, "rb").read()
        h = hashlib.sha256(raw).hexdigest()
        files[h] = {"text": text, "bytecode": os.path.basename(bc), "bc": __import__("base64").b64encode(raw).decode()}
    return {"test_file": test_file, "rc": p.returncode, "summary": summ[-1] if summ else None, "tail": tail,
            "gpu": gpu, "full": full, "kernels": files, "translate_failures": bad}


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=1800, max_containers=5)
def harvest_l4(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full)


@app.function(gpu="B200", volumes={"/vol": vol}, timeout=1800, max_containers=2)
def harvest_b200(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full, limit=420)   # $7.49/hour: seven minutes per test file at most


@app.function(gpu="RTX-PRO-6000", volumes={"/vol": vol}, timeout=1800, max_containers=2)
def harvest_sm120(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full, limit=600)


@app.function(timeout=600)
def list_tests() -> list:
    import glob
    return sorted(p[len("/tg/"):] for p in glob.glob("/tg/tests/**/test_*cutile*.py", recursive=True)
                  if "/cpu/" not in p)


@app.local_entrypoint()
def main(gpu: str = "L4", full: bool = False, files: str = ""):
    tests = files.split(",") if files else list_tests.remote()
    fn = {"B200": harvest_b200, "RTX-PRO-6000": harvest_sm120}.get(gpu, harvest_l4)
    out = ROOT / "experiments" / "flashinfer"
    kdir = out / "kernels"
    kdir.mkdir(parents=True, exist_ok=True)
    log = out / "harvest.jsonl"
    n = 0
    for r in fn.map(tests, kwargs={"full": full}, return_exceptions=True):
        if isinstance(r, Exception):
            with log.open("a") as f:
                f.write(json.dumps({"error": repr(r)[:2000]}) + "\n")
            continue
        names = []
        for h, k in r["kernels"].items():
            text = k["text"]
            import re
            m = re.search(r"entry @(\w+)", text)
            name = (m.group(1) if m else "kernel")[:150] + "_" + h[:10]
            path = kdir / f"{name}.mlir"
            if not path.exists():
                path.write_text(f"// Harvested from flashinfer-ai/flashinfer@{TILEGYM_COMMIT[:7]} {r['test_file']} "
                                f"({k['bytecode']}, {r['gpu']}, cuda-tile 1.8.1)\n" + text)
                (kdir / f"{name}.tileirbc").write_bytes(__import__("base64").b64decode(k["bc"]))
                n += 1
            names.append(path.name)
        rec = {k: v for k, v in r.items() if k != "kernels"}
        rec["kernel_files"] = sorted(names)
        with log.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(r["test_file"], r["summary"], len(names), "kernels", flush=True)
    print(n, "new kernel files")
