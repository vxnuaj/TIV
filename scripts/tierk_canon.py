"""Pre-paper review (6 Dec 2026): the 9 canonicalizer select/if pairs that were Tier N.

`decide_cbv` got stuck on a `Prop`-valued `if` in `Check.pe`; the certificates now enable
`Check.pe_app_cbv` locally (TierK.lean) and check at Tier K. This re-checks each certificate and records
its axioms; scripts/merge_results.py reads the result.

    .venv/bin/python -I scripts/tierk_canon.py
"""
import json, pathlib, re, subprocess, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments/strict/tierk_canon.jsonl"
PAIRS = [f"{k}_O{l}" for k in ("canon_if_bool_yield", "canon_select_exti", "canon_select_same") for l in (1, 2, 3)]

OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text("")
for pr in PAIRS:
    src = ROOT / "proofs" / "certs" / f"{pr}.lean"
    tmp = src.with_suffix(".axioms.lean")
    tmp.write_text(src.read_text() + f"\n#print axioms TIV.Certs.{pr}.refines\n#print axioms TIV.Certs.{pr}.verified\n")
    t = time.time()
    r = subprocess.run(["lake", "-d", "lean", "env", "lean", "--memory=8192", str(tmp)], cwd=ROOT, capture_output=True, text=True, timeout=3600)
    tmp.unlink(missing_ok=True)
    out = r.stdout + r.stderr
    ax = [sorted(a.strip() for a in m.split(",")) for m in re.findall(r"depends on axioms: \[(.*?)\]", out, re.S)]
    ok = r.returncode == 0 and len(ax) == 2 and all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in ax)
    rec = {"pair": pr, "ok": ok, "seconds": round(time.time() - t), "axioms": ax[-1] if ax else None}
    if not ok:
        rec["out"] = out[-500:]
    with OUT.open("a") as f:
        f.write(json.dumps(rec) + "\n")
    print(pr, ok, rec["seconds"], "s", flush=True)
