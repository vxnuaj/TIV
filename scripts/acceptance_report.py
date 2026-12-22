"""Spec §8.2 accounting over experiments/optimizer/evaluation/acceptance/results.jsonl. A pair counts only when
it is VERIFIED with source_safe PROVED; the classification is read from the source kernel P and its
contract. Writes experiments/optimizer/evaluation/acceptance/summary.json and prints the threshold table.

    python3 -I scripts/acceptance_report.py
"""
import json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent.parent
A = ROOT / "experiments/optimizer/evaluation/acceptance"
rows = [json.loads(l) for l in (A / "results.jsonl").read_text().splitlines() if l.strip()]
p4 = {r["pair"]: r for r in json.load(open(ROOT / "experiments/out/acceptance_certs.json"))}
OPLINE = re.compile(r'^\s*(?:(%[\w]+)(?::\d+)?\s*=\s*)?"cuda_tile\.(\w+)"\(([^)]*)\)')
MEM = ("load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko")

def classify(pair):
    d = A / pair
    src = (d / "before.mlir").read_text()
    ops, res = [], {}
    for line in src.splitlines():
        m = OPLINE.match(line)
        if m:
            name, op, args = m.group(1), m.group(2), [a.strip() for a in m.group(3).split(",") if a.strip()]
            ops.append((op, args))
            if name:
                res[name] = op
    def base(v):
        return v.split("#")[0]
    joins = {}
    for line in src.splitlines():
        m = OPLINE.match(line)
        if m and m.group(2) == "join_tokens" and m.group(1):
            joins[m.group(1)] = [base(a) for a in m.group(3).split(",") if a.strip()]
    def from_mem(v, depth=0):
        v = base(v)
        if res.get(v) in MEM:
            return True
        return depth < 8 and any(from_mem(u, depth + 1) for u in joins.get(v, []))
    mem = [a for op, a in ops if op in MEM]
    kinds = {op for op, _ in ops}
    contract = json.loads((d / "contract.json").read_text())
    k = pair.rsplit("_O", 1)[0]
    passes = set()
    if k.startswith("canon_"): passes.add("canonicalize")
    if k.startswith("cse_"): passes.add("cse")
    if k.startswith("licm_"): passes.add("licm")
    if k.startswith("split_"): passes.add("loop-split")
    return {
        "memory": len(mem) > 0,
        "token": "make_token" in kinds and len(mem) >= 2 and any(from_mem(a) for args in mem for a in args),
        "token_if_merge": k == "canon_if_merge_tokens",
        "for": "for" in kinds,
        "multiblock": contract["grid"][0] * contract["grid"][1] * contract["grid"][2] >= 2,
        "nontrivial": not p4.get(pair, {}).get("identical", True),
        "passes": sorted(passes),
    }

ok = [r for r in rows if r["status"] == "VERIFIED" and r["source_safe"] == "PROVED"]
cls = {r["pair"]: classify(r["pair"]) for r in ok}
# §8.2: token-bearing pairs must be Tier K; a token pair certified only at Tier N does not count
token_N = [r["pair"] for r in ok if cls[r["pair"]]["token"] and r["tier"] != "K"]
ok = [r for r in ok if r["pair"] not in token_N]
def count(key):
    return sum(1 for c in cls.values() if c[key])
tokK = all(r["tier"] == "K" for r in ok if cls[r["pair"]]["token"])
covered = sorted({p for c in cls.values() for p in c["passes"]})
table = [
    ("pairs VERIFIED with source_safe PROVED", len(ok), 20),
    ("nontrivial normalized change", count("nontrivial"), 10),
    ("pointer or view loads or stores", count("memory"), 8),
    ("make_token with a token dependency", count("token"), 4),
    ("contain a for", count("for"), 4),
    ("two or more tile blocks", count("multiblock"), 2),
    ("token-carrying if merge", count("token_if_merge"), 1),
]
summary = {"rows": len(rows), "accepted": len(ok), "table": [{"what": a, "have": b, "need": c} for a, b, c in table],
           "passes_covered": covered, "token_pairs_tier_K": tokK, "token_pairs_only_tier_N": token_N,
           "pairs": {r["pair"]: {**cls[r["pair"]], "tier": r["tier"]} for r in ok},
           "not_accepted": [{k: r[k] for k in ("pair", "status", "source_safe", "source_safe_note")} for r in rows if r not in ok]}
(A / "summary.json").write_text(json.dumps(summary, indent=1))
for a, b, c in table:
    print(f"{'ok ' if b >= c else 'GAP'} {a}: {b} (need {c})")
print("passes covered:", covered, "| token pairs only at Tier N (not counted):", token_N)
print("not accepted:", len(summary["not_accepted"]))
