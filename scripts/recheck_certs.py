"""Re-check committed Lean certificates, one Lean job at a time under the memory cap.

    .venv/bin/python -I scripts/recheck_certs.py acceptance   # experiments/optimizer/evaluation/acceptance/*/{certificate,source_safe}.lean
    .venv/bin/python -I scripts/recheck_certs.py certs        # proofs/certs/*.lean (the acceptance batch)
    .venv/bin/python -I scripts/recheck_certs.py <file.lean> ...
    .venv/bin/python -I scripts/recheck_certs.py @list.txt --out results.jsonl   # one path per line; resumable
Environment: RECHECK_MEMORY_MB (default 8192), RECHECK_TIMEOUT seconds (default 3600).

Each file is checked as written (Tier K `decide_cbv` or Tier N `native_decide`). Exits non-zero if
any certificate fails; a summary is written next to the certificates as recheck.json.
"""
import json, pathlib, sys, time
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import acceptance_certs as pc

import os
args = sys.argv[1:] or ["acceptance"]
pc.MEMORY_MB = int(os.environ.get("RECHECK_MEMORY_MB", pc.MEMORY_MB))
TIMEOUT = int(os.environ.get("RECHECK_TIMEOUT", "3600"))
files, out, jsonl = [], None, None
if "--out" in args:
    jsonl = pathlib.Path(args[args.index("--out") + 1]).resolve()
    args = [a for k, a in enumerate(args) if a != "--out" and (k == 0 or args[k - 1] != "--out")]
for a in args:
    if a == "acceptance":
        d = ROOT / "experiments/optimizer/evaluation/acceptance"
        files += sorted(p for p in d.glob("*/*.lean") if p.name in ("certificate.lean", "source_safe.lean"))
        out = d / "recheck.json"
    elif a == "certs":
        # tg_*.lean only stage P, Q and L0 for scripts/tierk_pieces.py (no theorem)
        files += sorted(f for f in (ROOT / "proofs" / "certs").glob("*.lean") if "theorem" in f.read_text())
        out = ROOT / "proofs/certs/recheck.json"
    elif a.startswith("@"):
        files += [(ROOT / l.strip()).resolve() for l in pathlib.Path(a[1:]).read_text().splitlines() if l.strip()]
    else:
        files.append(pathlib.Path(a).resolve())
done = set()
if jsonl and jsonl.exists():   # resume: files already recorded as ok are skipped
    done = {json.loads(l)["file"] for l in jsonl.read_text().splitlines() if l.strip() and json.loads(l)["ok"]}
res, bad = [], 0
for i, f in enumerate(files):
    if str(f.relative_to(ROOT)) in done:
        continue
    t0 = time.time()
    ok, log = pc.run_capped(["lake", "-d", "lean", "env", "lean", str(f)], TIMEOUT)
    r = {"file": str(f.relative_to(ROOT)), "ok": ok, "tier": "N" if "native_decide" in f.read_text() else "K",
         "seconds": round(time.time() - t0, 1)}
    if not ok:
        bad += 1; r["log"] = log[-500:]
    res.append(r)
    if jsonl:
        with jsonl.open("a") as fh:
            fh.write(json.dumps(r) + "\n")
    print(f"[{i+1}/{len(files)}] {'ok ' if ok else 'FAIL'} {r['tier']} {r['seconds']:7.1f}s {r['file']}", flush=True)
if out:
    out.write_text(json.dumps(res, indent=1))
print(f"{len(files) - bad}/{len(files)} certificates checked")
sys.exit(1 if bad else 0)
