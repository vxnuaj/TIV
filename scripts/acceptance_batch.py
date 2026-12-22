"""Spec §8.2 acceptance runs: `tiv_cli.py verify` with a contract on each selected pair, one
at a time, results appended to experiments/optimizer/evaluation/acceptance/results.jsonl (resumable).

    .venv/bin/python -I scripts/acceptance_batch.py [--contracts DIR --out DIR] [pair ...]

With --contracts DIR, every pair takes its contract from DIR/<kernel>.json (
experiments/contracts/unbounded, written by scripts/unbound_contracts.py).
"""
import json, os, pathlib, subprocess, sys, time
ROOT = pathlib.Path(__file__).resolve().parent.parent
argv = sys.argv[1:]
CDIR = None
OUT = ROOT / "experiments/optimizer/evaluation/acceptance"
while argv and argv[0] in ("--contracts", "--out"):
    if argv[0] == "--contracts":
        CDIR = ROOT / argv[1]
    else:
        OUT = ROOT / argv[1]
    argv = argv[2:]
OUT.mkdir(parents=True, exist_ok=True)
RES = OUT / "results.jsonl"

def sources(pair):
    k, lvl = pair.rsplit("_O", 1)
    if k.startswith("cutile_"):
        d, c = "realistic", ROOT / f"experiments/contracts/realistic/{k[len('cutile_'):]}.json"
    else:
        d, c = "corpus", ROOT / f"experiments/contracts/corpus/{k}.json"
    if CDIR is not None:
        c = CDIR / f"{k}.json"
    return (ROOT / f"experiments/out/{d}/{k}.O0.generic.mlir", ROOT / f"experiments/out/{d}/{k}.O{lvl}.generic.mlir", c)

def default_pairs():
    rs = json.load(open(ROOT / "experiments/out/acceptance_certs.json"))
    out = []
    for r in rs:
        pr = r["pair"]
        if not r.get("tier") or r["identical"] or r.get("strict_ub") is False or "nsw_speculated" in pr:
            continue
        P, Q, C = sources(pr)
        if not C.exists():
            continue
        if pr.startswith("cutile_") and not pr.endswith("_O3"):
            continue
        out.append(pr)
    return out

done = set()
if RES.exists():
    done = {json.loads(l)["pair"] for l in RES.read_text().splitlines() if l.strip()}
pairs = argv or default_pairs()
print(len(pairs), "pairs,", len([p for p in pairs if p not in done]), "to run", flush=True)
for pr in pairs:
    if pr in done:
        continue
    P, Q, C = sources(pr)
    t0 = time.time()
    subprocess.run([str(ROOT / ".venv/bin/python"), "-I", str(ROOT / "scripts/tiv_cli.py"), "verify",
                    "--before", str(P), "--after", str(Q), "--contract", str(C), "--out", str(OUT / pr)],
                   capture_output=True, text=True, timeout=7200)
    v = {}
    try:
        v = json.loads((OUT / pr / "verdict.json").read_text())
    except Exception:
        pass
    r = {"pair": pr, "status": v.get("status"), "tier": v.get("tier"), "source_safe": v.get("source_safe"),
         "source_safe_note": v.get("source_safe_note"), "seconds": round(time.time() - t0)}
    with open(RES, "a") as f:
        f.write(json.dumps(r) + "\n")
    print(pr, r["status"], r["tier"], r["source_safe"], r["seconds"], "s", flush=True)
