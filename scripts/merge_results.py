"""Bring experiments/out/acceptance_certs.json up to date with later results.

- Real-kernel pairs re-checked at Tier K (experiments/tier_k/runs/recheck.jsonl) get
  `tier: K`, `refines_tier: K` and `tierK_cert`, the committed certificate (a file or a module directory).
- The 9 canonicalizer pairs re-checked at Tier K (experiments/strict/tierk_canon.jsonl) get `tier: K`.
- Pairs carrying `withdrawn` get `status: COUNTEREXAMPLE` when proofs/certs/refute_<pair>.lean exists (UB under
  strict overflow semantics), otherwise `status: WITHDRAWN`.

Idempotent; scripts/acceptance_certs.py calls it after writing the file.

    python3 -I scripts/merge_results.py
"""
import json, pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
RES = ROOT / "experiments/out/acceptance_certs.json"
RECHECK = ROOT / "experiments/tier_k/runs/recheck.jsonl"
STD = ["propext", "Classical.choice", "Quot.sound"]


def cert_path(d):
    if d["kind"] == "modules":
        return f"proofs/CertsK/{d['ident']}"
    for p in (f"proofs/tier_k/{d['pair']}.lean", f"proofs/tier_k/cover/{d['pair']}.lean"):
        if (ROOT / p).exists():
            return p
    return None


def main():
    rows = json.loads(RES.read_text())
    rk = {}
    for line in RECHECK.read_text().splitlines():
        d = json.loads(line)
        if d.get("ok") and sorted(d.get("axioms", [])) == sorted(STD):
            rk[d["pair"]] = d
    canon = {}
    CANON = ROOT / "experiments/strict/tierk_canon.jsonl"
    if CANON.exists():
        for line in CANON.read_text().splitlines():
            d = json.loads(line)
            if d.get("ok") and sorted(d.get("axioms") or []) == sorted(STD):
                canon[d["pair"]] = d
    for r in rows:
        d = rk.get(r["pair"])
        if d and r.get("status") == "VERIFIED":
            r["tier"] = r["refines_tier"] = "K"
            r["tierK_cert"] = cert_path(d)
            r["tierK_source"] = "experiments/tier_k/runs/recheck.jsonl"
        c = canon.get(r["pair"])
        if c and r.get("status") == "VERIFIED":   # pre-paper: Check.pe_app_cbv (scripts/tierk_canon.py)
            r["tier"] = r["refines_tier"] = "K"
            r["tierK_source"] = "experiments/strict/tierk_canon.jsonl"
        if r.get("withdrawn"):
            ref = ROOT / "proofs" / "certs" / f"refute_{r['pair']}.lean"
            if ref.exists():  # Tier K refutation under strict UB (Meta.execModelS)
                r.update(status="COUNTEREXAMPLE", kind="UB", semantics="strict_ub (NVIDIA/cuda-tile#30)",
                         tier="K", refutation=str(ref.relative_to(ROOT)))
            else:
                r["status"] = "WITHDRAWN"
    RES.write_text(json.dumps(rows, indent=1))
    ver = [r for r in rows if r.get("status") == "VERIFIED"]
    print("VERIFIED", len(ver), "nontrivial", sum(not r["identical"] for r in ver),
          "K", sum(r.get("tier") == "K" for r in ver), "N", sum(r.get("tier") == "N" for r in ver),
          "WITHDRAWN", sum(r.get("status") == "WITHDRAWN" for r in rows),
          "COUNTEREXAMPLE (recorded here)", sum(r.get("status") == "COUNTEREXAMPLE" for r in rows))


if __name__ == "__main__":
    main()
