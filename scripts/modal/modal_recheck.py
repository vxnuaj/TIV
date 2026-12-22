"""Full certificate recheck on Modal CPU containers (the parallel form of scripts/recheck_all.sh).

The image installs Lean through elan, copies this repository and builds the library once. Each call
then checks one item in its own container (1 core, memory billed as used, up to 24 GB):
  - a certificate file, with `lake -d lean env lean` (as scripts/recheck_certs.py);
  - one of the 90 Tier K real-kernel pairs, with scripts/tierk_recheck.py (RECHECK_PAIRS);
  - one pair of the TileGym Tier K sample, with scripts/tilegym_tierk.py.
Results are appended to experiments/out/recheck/modal_{files,tierk,tilegym}.jsonl; items already
recorded as ok there or in files.jsonl are skipped, so the run can be repeated.

    .venv/bin/modal run scripts/modal/modal_recheck.py [--only files|tierk|tilegym]
"""
import json
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
OUT = ROOT / "experiments" / "out" / "recheck"

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "build-essential", "procps")
    .run_commands("curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
                  " | sh -s -- -y --default-toolchain none")
    .env({"PATH": "/root/.elan/bin:/usr/local/bin:/usr/bin:/bin"})
    .pip_install("numpy==2.2.6")
    .add_local_dir(ROOT, "/tiv", copy=True,
                   ignore=[".lake", ".venv", ".git", "experiments/out/recheck", "**/__pycache__"])
    .run_commands("cd /tiv && lake -d lean build 2>&1 | tail -3", "mkdir -p /tiv/.venv/bin && ln -s $(which python) /tiv/.venv/bin/python")
)
app = modal.App("tiv-recheck", image=image)
# results also go to a persisted Dict, so a run launched with --detach survives the local client
RESULTS = modal.Dict.from_name("tiv-recheck-results", create_if_missing=True)
KW = dict(cpu=1.0, memory=(2048, 24576), timeout=8 * 3600, max_containers=30)


@app.function(**KW)
def check_file(path: str) -> dict:
    import subprocess, time
    t0 = time.time()
    try:
        p = subprocess.run(["lake", "-d", "lean", "env", "lean", path], cwd="/tiv", capture_output=True, text=True, timeout=7200)
        ok, log = p.returncode == 0 and "error" not in (p.stdout + p.stderr), (p.stdout + p.stderr)[-500:]
    except subprocess.TimeoutExpired:
        ok, log = False, "timeout"
    text = open(f"/tiv/{path}").read()
    r = {"file": path, "ok": ok, "tier": "N" if "native_decide" in text else "K",
            "seconds": round(time.time() - t0, 1), **({} if ok else {"log": log})}
    RESULTS[f"file:{path}"] = r
    return r


@app.function(**KW)
def check_pair(pair: str) -> dict:
    import os, subprocess
    out = "/tiv/experiments/tier_k/runs/recheck.jsonl"
    if os.path.exists(out):
        os.remove(out)
    env = dict(os.environ, RECHECK_PAIRS=pair, RECHECK_CAP_GB="23")
    p = subprocess.run(["python", "-I", "scripts/tierk_recheck.py"], cwd="/tiv", env=env, capture_output=True, text=True)
    rows = [json.loads(l) for l in open(out).read().splitlines() if l.strip()] if os.path.exists(out) else []
    r = rows[0] if rows else {"pair": pair, "ok": False, "error": (p.stdout + p.stderr)[-800:]}
    RESULTS[f"pair:{pair}"] = r
    return r


@app.function(**KW)
def check_sample(short: str) -> dict:
    import os, subprocess
    out = "/tiv/experiments/tilegym/tierk.jsonl"
    if os.path.exists(out):
        os.remove(out)
    p = subprocess.run(["python", "-I", "scripts/tilegym_tierk.py", short], cwd="/tiv", capture_output=True, text=True)
    rows = [json.loads(l) for l in open(out).read().splitlines() if l.strip()] if os.path.exists(out) else []
    r = rows[0] if rows else {"short": short, "ok": False, "error": (p.stdout + p.stderr)[-800:]}
    RESULTS[f"short:{short}"] = r
    return r


def _ok(path, key):
    if not path.exists():
        return set()
    return {json.loads(l)[key] for l in path.read_text().splitlines() if l.strip() and json.loads(l).get("ok")}


@app.local_entrypoint()
def main(only: str = "", fetch: bool = False, limit: int = 0, pairs: str = ""):
    OUT.mkdir(parents=True, exist_ok=True)
    if fetch:   # write every result stored in the Dict to the jsonl files (after a detached run)
        files = {"file": OUT / "modal_files.jsonl", "pair": OUT / "modal_tierk.jsonl", "short": OUT / "modal_tilegym.jsonl"}
        rows = {k: [] for k in files}
        for k, v in RESULTS.items():
            rows[k.split(":", 1)[0]].append(v)
        for k, path in files.items():
            path.write_text("".join(json.dumps(r) + "\n" for r in rows[k]))
            print(k, len(rows[k]), "results,", sum(not r.get("ok") for r in rows[k]), "failed")
        return
    jobs = []
    if only in ("", "files"):
        done = _ok(OUT / "files.jsonl", "file") | _ok(OUT / "modal_files.jsonl", "file")
        files = [l for l in (OUT / "files.txt").read_text().splitlines() if l.strip() and l not in done]
        jobs.append((check_file, files, OUT / "modal_files.jsonl", "file"))
    if only in ("", "tierk"):
        done = _ok(OUT / "modal_tierk.jsonl", "pair")
        want = pathlib.Path(pairs).read_text().strip().split(",") if pairs else \
            json.loads((ROOT / "experiments/tier_k/runs/tierk_pairs.json").read_text())
        pairs = [p for p in want if p not in done]
        jobs.append((check_pair, pairs, OUT / "modal_tierk.jsonl", "pair"))
    if only in ("", "tilegym"):
        import re
        src = (ROOT / "scripts/tilegym_tierk.py").read_text()
        shorts = re.findall(r'^\s+\("(\w+)", "', src, re.M)
        done = _ok(OUT / "modal_tilegym.jsonl", "short")
        jobs.append((check_sample, [s for s in shorts if s not in done], OUT / "modal_tilegym.jsonl", "short"))
    # the slow items (Tier K pairs, TileGym sample) first, so the long tail starts early
    jobs.sort(key=lambda j: j[0] is check_file)
    if limit:   # smoke test
        jobs = [(fn, items[:limit], out, key) for fn, items, out, key in jobs]
    for fn, items, out, key in jobs:
        print(key, len(items), "items", flush=True)
    calls = []
    for fn, items, out, key in jobs:
        for it in items:
            calls.append((fn.spawn(it), out, key, it))
    n = bad = 0
    for call, out, key, it in calls:
        try:
            r = call.get()
        except Exception as e:
            r = {key: it, "ok": False, "error": repr(e)[:500]}
        with out.open("a") as f:
            f.write(json.dumps(r) + "\n")
        n += 1
        bad += not r.get("ok")
        print(f"[{n}/{len(calls)}] {'ok ' if r.get('ok') else 'FAIL'} {it}", flush=True)
    print(n - bad, "of", n, "ok")
