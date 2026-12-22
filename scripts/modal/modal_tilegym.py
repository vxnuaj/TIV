"""Harvest Tile IR from NVIDIA TileGym.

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
  .venv/bin/modal run scripts/modal/modal_tilegym.py --launches-only --files a.py   # Launch log only
  TILEGYM_CUTILE=1.9.0 .venv/bin/modal run scripts/modal/modal_tilegym.py --files a.py --outdir experiments/tilegym/rerun_cutile_1_9_0
"""
import json
import os
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
TILEGYM_COMMIT = "81b3b24dbd19b7fe95f5b455acfcc3b4ef68ec63"
# cuTile Python version; 1.9.0 (16 Dec 2026) carries the fixes of cutile-python#127 and #156
CUTILE = os.environ.get("TILEGYM_CUTILE", "1.8.1")
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("git")
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install(f"cuda-tile[tileiras]=={CUTILE}", "numpy", "pytest", "pytest-timeout", "einops")
    .run_commands(
        f"git clone https://github.com/NVIDIA/TileGym.git /tg && cd /tg && git checkout -q {TILEGYM_COMMIT}",
        "cd /tg && pip install -r scripts/requirements.txt && pip install --no-deps -e .",
    )
    .add_local_file(str(ROOT / "scripts" / "modal" / "tilegym_launchlog.py"), "/plugin/tilegym_launchlog.py")
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-tilegym" if CUTILE == "1.8.1" else f"tiv-tilegym-{CUTILE}", image=image)
BIN = "/vol/v13.5.0/bin"


def _harvest(test_file: str, full: bool, limit: int = 1500) -> dict:
    import glob, hashlib, os, re, subprocess

    import shutil
    d = "/dump"
    shutil.rmtree(d, ignore_errors=True)   # containers are reused across test files
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, CUDA_TILE_DUMP_BYTECODE=d, TILEGYM_LAUNCH_LOG="/tmp/launches.jsonl",
               PYTHONPATH="/plugin")
    if os.path.exists("/tmp/launches.jsonl"):
        os.remove("/tmp/launches.jsonl")
    # full: every configuration except the benchmarks (test_perf*), which only time kernels already compiled
    opts = '-k "not perf"' if full else "--first-config-only"
    cmd = (f"cd /tg && timeout {limit} python -m pytest -q -p no:cacheprovider -p tilegym_launchlog "
           f"--timeout 600 {opts} {test_file}")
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
    launches = open("/tmp/launches.jsonl").read() if os.path.exists("/tmp/launches.jsonl") else ""
    return {"test_file": test_file, "rc": p.returncode, "summary": summ[-1] if summ else None, "tail": tail,
            "gpu": gpu, "full": full, "kernels": files, "translate_failures": bad, "launches": launches}


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=1800, max_containers=5)
def harvest_l4(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full)


@app.function(gpu="B200", volumes={"/vol": vol}, timeout=1800, max_containers=2)
def harvest_b200(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full, limit=600)   # $7.49/hour: ten minutes per test file at most


@app.function(gpu="RTX-PRO-6000", volumes={"/vol": vol}, timeout=1800, max_containers=2)
def harvest_sm120(test_file: str, full: bool) -> dict:
    return _harvest(test_file, full, limit=600)


@app.function(timeout=600)
def list_tests() -> list:
    import glob
    return sorted(p[len("/tg/"):] for p in glob.glob("/tg/tests/**/test_*.py", recursive=True)
                  if p.startswith(("/tg/tests/ops", "/tg/tests/suites", "/tg/tests/transformers")))


@app.local_entrypoint()
def main(gpu: str = "L4", full: bool = False, files: str = "", launches_only: bool = False, outdir: str = ""):
    tests = files.split(",") if files else list_tests.remote()
    fn = {"B200": harvest_b200, "RTX-PRO-6000": harvest_sm120}.get(gpu, harvest_l4)
    out = pathlib.Path(outdir) if outdir else ROOT / "experiments" / "tilegym"
    kdir = out / "kernels"
    kdir.mkdir(parents=True, exist_ok=True)
    log = out / "harvest.jsonl"
    n = 0
    for r in fn.map(tests, kwargs={"full": full}, return_exceptions=True):
        if not isinstance(r, Exception) and r.get("launches"):
            with (out / "launches.jsonl").open("a") as f:
                for line in r["launches"].splitlines():
                    f.write(json.dumps(dict(json.loads(line), test_file=r["test_file"], gpu=r["gpu"])) + "\n")
        if launches_only:   # Keep only the launch log; kernels and harvest.jsonl stay as they are
            print(r["test_file"] if not isinstance(r, Exception) else repr(r)[:300],
                  len(r.get("launches", "").splitlines()) if not isinstance(r, Exception) else 0, "launches", flush=True)
            continue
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
                path.write_text(f"// Harvested from NVIDIA/TileGym@{TILEGYM_COMMIT[:7]} {r['test_file']} "
                                f"({k['bytecode']}, {r['gpu']}, cuda-tile {CUTILE})\n" + text)
                (kdir / f"{name}.tileirbc").write_bytes(__import__("base64").b64decode(k["bc"]))
                n += 1
            names.append(path.name)
        rec = {k: v for k, v in r.items() if k != "kernels"}
        rec["kernel_files"] = sorted(names)
        with log.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(r["test_file"], r["summary"], len(names), "kernels", flush=True)
    print(n, "new kernel files")
