"""Pre-paper review: the five loop-split refutations under NVIDIA's strict overflow reading.

The refutations are proved for `execModel` (deferred reading). Loop splitting emits no overflow flags, so
both programs are flag-free and `Meta.refines_strict_iff` carries the refutation to `execModelS`. For each
refutation certificate this writes proofs/strict/refute_<pair>.lean, a copy extended with `strictFreeP` for
P and Q (Tier K) and the strict refutation, checks it, and records the result.

    .venv/bin/python -I scripts/strict_refutations.py

Results: experiments/strict/strict_refutations.jsonl.
"""
import json, pathlib, re, subprocess, time

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments/strict/strict_refutations.jsonl"
SRC = {
    "family1_signed_max_dynamic_O3": (ROOT / "proofs/certs/refute_family1_signed_max_dynamic.lean", "refuted", "(· = L0)"),
    "family2_unsigned_dynamic_O3": (ROOT / "proofs/certs/refute_family2_unsigned_dynamic.lean", "refuted", "(· = L0)"),
    "split_gt_step4_i64_O3": (ROOT / "experiments/optimizer/evaluation/loopsplit_stepped/split_gt_step4_i64/certificate.lean", "result", "(fun L => C.admitsLaunch L = true)"),
    "split_le_step3_O3": (ROOT / "experiments/optimizer/evaluation/loopsplit_stepped/split_le_step3/certificate.lean", "result", "(fun L => C.admitsLaunch L = true)"),
    "split_unsigned_step2_O3": (ROOT / "experiments/optimizer/evaluation/loopsplit_stepped/split_unsigned_step2/certificate.lean", "result", "(fun L => C.admitsLaunch L = true)"),
}
STD = {"propext", "Classical.choice", "Quot.sound"}

OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text("")
for pair, (src, thm, contract) in SRC.items():
    text = src.read_text()
    text = re.sub(r"^import .*$", "import TIV", text, count=1, flags=re.M)
    end = re.search(r"^end (\S+)\s*$", text, re.M)
    add = f"""
theorem strict_free_P : strictFreeP P = true := by decide_cbv

theorem strict_free_Q : strictFreeP Q = true := by decide_cbv

/-- The refutation under NVIDIA's strict reading of overflow flags (`Meta.execModelS`). -/
theorem refuted_strict : ¬ Refines execModelS P Q {contract} := fun h =>
  {thm} ((refines_strict_iff execModel P Q _ strict_free_P strict_free_Q).1 h)

#print axioms refuted_strict

"""
    text = text[:end.start()] + add + text[end.start():]
    dst = ROOT / "proofs" / "strict" / f"refute_{pair}.lean"
    dst.write_text(text)
    t = time.time()
    r = subprocess.run(["lake", "-d", "lean", "env", "lean", str(dst)], cwd=ROOT, capture_output=True, text=True, timeout=3600)
    out = r.stdout + r.stderr
    m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    ax = sorted(a.strip() for a in m.group(1).split(",")) if m else None
    ok = r.returncode == 0 and ax is not None and set(ax) <= STD
    rec = {"pair": pair, "ok": ok, "seconds": round(time.time() - t), "axioms": ax}
    if not ok:
        rec["out"] = out[-800:]
    with OUT.open("a") as f:
        f.write(json.dumps(rec) + "\n")
    print(pair, ok, rec["seconds"], "s", flush=True)
