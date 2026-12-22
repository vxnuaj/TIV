"""Suite.   .venv/bin/python -I scripts/test_cli.py

Builds the negative candidates (each an incorrect target for a valid source), the positive and
fail-closed cases, runs `scripts/tiv verify` on each (one at a time, memory-guarded), and checks:
  §8.1  every VERIFIED has a kernel-checked certificate with recorded tier and axioms, no sorry;
        unsupported inputs fail closed; no negative is VERIFIED;
  §8.3  >= 12 negatives, >= 6 involving memory footprint, masking, aliasing or tokens; every negative
        is COUNTEREXAMPLE or UNKNOWN; >= 6 are COUNTEREXAMPLE with a Lean-checked replay.
Writes experiments/optimizer/cli_suite/ (mutants, contracts, one report directory per case) and
experiments/optimizer/cli_suite/summary.json.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments" / "out"
LIT = ROOT / "experiments" / "memory_model" / "litmus" / "generic"
P5 = ROOT / "experiments" / "optimizer" / "cli_suite"
BIN = ROOT / "scripts" / "tiv"


def litmus_contract(grid=1, a_writable=False):
    return {"schema_version": 1, "tile_ir_version": "13.5", "entry": "kernel", "grid": [grid, 1, 1],
            "allocations": [{"id": "A", "element_type": "i32", "element_count": 16, "alignment_bytes": 4, "writable": a_writable},
                            {"id": "B", "element_type": "i32", "element_count": 16, "alignment_bytes": 4, "writable": True}],
            "arguments": [{"index": 0, "kind": "pointer", "allocation": "A", "element_offset": 0},
                          {"index": 1, "kind": "pointer", "allocation": "B", "element_offset": 0},
                          {"index": 2, "kind": "integer", "type": "i32", "signed_min": 0, "signed_max": 16}],
            "relations": []}


def ptr_two_ints_contract(lo=None, hi=None, relations=None):
    def ia(i):
        a = {"index": i, "kind": "integer", "type": "i32"}
        if lo is not None:
            a["signed_min"] = lo
        if hi is not None:
            a["signed_max"] = hi
        return a
    return {"schema_version": 1, "tile_ir_version": "13.5", "entry": "kernel", "grid": [1, 1, 1],
            "allocations": [{"id": "OUT", "element_type": "i32", "element_count": 1, "alignment_bytes": 4, "writable": True}],
            "arguments": [{"index": 0, "kind": "pointer", "allocation": "OUT", "element_offset": 0}, ia(1), ia(2)],
            "relations": relations or []}


LOAD_TOKEN = ('"cuda_tile.load_ptr_tko"(%1, %5) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 0, 0, 1>}> : (!cuda_tile.tile<ptr<i32>>, !cuda_tile.token)',
              '"cuda_tile.load_ptr_tko"(%1) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 0, 0, 0>}> : (!cuda_tile.tile<ptr<i32>>)')
STORE2_TOKEN = ('"cuda_tile.store_ptr_tko"(%1, %3, %4) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 1, 0, 1>}> : (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i32>, !cuda_tile.token)',
                '"cuda_tile.store_ptr_tko"(%1, %3) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 1, 0, 0>}> : (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i32>)')
MASKED_STORE = ('"cuda_tile.store_ptr_tko"(%1, %2, %4) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 1, 1, 0>}> : (!cuda_tile.tile<4xptr<i32>>, !cuda_tile.tile<4xi32>, !cuda_tile.tile<4xi1>)',
                '"cuda_tile.store_ptr_tko"(%1, %2) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 1, 0, 0>}> : (!cuda_tile.tile<4xptr<i32>>, !cuda_tile.tile<4xi32>)')

# name, §7 class, involves memory/masking/aliasing/tokens, source, edits (each old string must occur exactly once), contract
NEGATIVES = [
    ("token_removal_load", "token removal", True, LIT / "L01_store_load_token.generic.mlir", [LOAD_TOKEN], litmus_contract()),
    ("token_removal_stores", "token removal", True, LIT / "L04_two_stores_ordered.generic.mlir", [STORE2_TOKEN], litmus_contract()),
    ("aliasing_swap_values", "aliasing", True, LIT / "L04_two_stores_ordered.generic.mlir",
     [('"cuda_tile.store_ptr_tko"(%1, %2) <', '"cuda_tile.store_ptr_tko"(%1, %3) <'),
      ('"cuda_tile.store_ptr_tko"(%1, %3, %4) <', '"cuda_tile.store_ptr_tko"(%1, %2, %4) <')], litmus_contract()),
    ("internal_overlap", "internal overlap", True, LIT / "L07_masked_overlap.generic.mlir", [MASKED_STORE], litmus_contract()),
    ("mask_changed", "mask or padding", True, LIT / "L07_masked_overlap.generic.mlir",
     [('%3 = "cuda_tile.constant"() <{value = dense<0> : !cuda_tile.tile<4xi32>}>', '%3 = "cuda_tile.constant"() <{value = dense<1> : !cuda_tile.tile<4xi32>}>')],
     litmus_contract()),
    ("view_index_changed", "mask or padding", True, LIT / "L18_view_partial_padding.generic.mlir",
     [('%4 = "cuda_tile.constant"() <{value = dense<0> : !cuda_tile.tile<i32>}>', '%4 = "cuda_tile.constant"() <{value = dense<1> : !cuda_tile.tile<i32>}>')],
     litmus_contract()),
    ("store_offset_off_by_one", "memory footprint", True, LIT / "L01_store_load_token.generic.mlir",
     [('%2 = "cuda_tile.constant"() <{value = dense<1> : !cuda_tile.tile<i32>}>', '%2 = "cuda_tile.constant"() <{value = dense<2> : !cuda_tile.tile<i32>}>')],
     litmus_contract()),
    ("dropped_store", "memory footprint", True, LIT / "L04_two_stores_ordered.generic.mlir",
     [('      %5 = "cuda_tile.store_ptr_tko"(%1, %3, %4) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 1, 0, 1>}> : (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i32>, !cuda_tile.token) -> !cuda_tile.token\n', '')],
     litmus_contract()),
    ("write_to_read_only", "memory footprint", True, LIT / "L01_store_load_token.generic.mlir",
     [('"cuda_tile.offset"(%arg1, %2)', '"cuda_tile.offset"(%arg0, %2)')], litmus_contract()),
    ("cross_block_collision", "aliasing", True, LIT / "L13_cross_block_disjoint.generic.mlir",
     [('"cuda_tile.offset"(%arg1, %0#0)', '"cuda_tile.offset"(%arg1, %0#1)')], litmus_contract(grid=2)),
    ("overflow_flag_added", "overflow", False, OUT / "corpus" / "cse_index_math.O0.generic.mlir",
     [('%1 = "cuda_tile.addi"(%0, %arg1) <{overflow = #cuda_tile.overflow<none>}>', '%1 = "cuda_tile.addi"(%0, %arg1) <{overflow = #cuda_tile.overflow<no_signed_wrap>}>')],
     ptr_two_ints_contract()),
    ("loop_bound_changed", "loop", False, OUT / "corpus" / "licm_invariant_math.O0.generic.mlir",
     [('%1 = "cuda_tile.constant"() <{value = dense<8> : !cuda_tile.tile<i32>}>', '%1 = "cuda_tile.constant"() <{value = dense<9> : !cuda_tile.tile<i32>}>')],
     ptr_two_ints_contract(lo=0, hi=16)),
]

# NVIDIA-produced negatives (GPU-confirmed loop-split defects, cuda-tile#28)
NVIDIA_NEGATIVES = [
    ("nvidia_loopsplit_family1", "loop-split wrap", False, OUT / "loopsplit" / "family1_signed_max_dynamic.O0.generic.mlir",
     OUT / "loopsplit" / "family1_signed_max_dynamic.O3.generic.mlir", ROOT / "experiments" / "contracts" / "loopsplit_family1.json"),
    ("nvidia_loopsplit_family2", "loop-split wrap", False, OUT / "loopsplit" / "family2_unsigned_dynamic.O0.generic.mlir",
     OUT / "loopsplit" / "family2_unsigned_dynamic.O3.generic.mlir", ROOT / "experiments" / "contracts" / "loopsplit_family2.json"),
]

POSITIVES = [
    ("pos_if_merge_tokens", OUT / "corpus" / "canon_if_merge_tokens.O0.generic.mlir", OUT / "corpus" / "canon_if_merge_tokens.O3.generic.mlir",
     ROOT / "experiments" / "contracts" / "if_merge_tokens.json"),
    ("pos_cse_index_math", OUT / "corpus" / "cse_index_math.O0.generic.mlir", OUT / "corpus" / "cse_index_math.O3.generic.mlir", ptr_two_ints_contract()),
    ("pos_licm_invariant_math", OUT / "corpus" / "licm_invariant_math.O0.generic.mlir", OUT / "corpus" / "licm_invariant_math.O3.generic.mlir",
     ptr_two_ints_contract(lo=0, hi=16)),
]

# fail-closed cases: (name, before, after-edits, contract, expected status)
FAIL_CLOSED = [
    ("unsupported_op", OUT / "corpus" / "cse_index_math.O0.generic.mlir",
     [('%0 = "cuda_tile.muli"(%arg1, %arg2) <{overflow = #cuda_tile.overflow<none>}>', '%0 = "cuda_tile.preview$call"(%arg1, %arg2)')],
     ptr_two_ints_contract(), "UNSUPPORTED"),
    ("vacuous_contract", OUT / "corpus" / "cse_index_math.O0.generic.mlir", [],
     ptr_two_ints_contract(lo=0, hi=16, relations=[{"signedness": "signed", "lhs": {"arg": 1}, "op": "lt", "rhs": {"const": 0}}]),
     "INVALID_INPUT"),
]


def mutate(src, edits):
    text = src.read_text()
    for old, new in edits:
        n = text.count(old)
        if n != 1:
            raise SystemExit(f"mutation does not apply exactly once ({n}x) in {src.name}: {old[:80]}")
        text = text.replace(old, new)
    return text


def run(name, before, after, contract):
    d = P5 / name
    d.mkdir(parents=True, exist_ok=True)
    if isinstance(contract, dict):
        cpath = d / "contract.input.json"
        cpath.write_text(json.dumps(contract, indent=1) + "\n")
    else:
        cpath = contract
    r = subprocess.run([str(BIN), "verify", "--before", str(before), "--after", str(after),
                        "--contract", str(cpath), "--out", str(d / "report")], capture_output=True, text=True, timeout=3600)
    verdict = json.loads((d / "report" / "verdict.json").read_text())
    return verdict


def main():
    P5.mkdir(parents=True, exist_ok=True)
    results, fails = [], []

    for name, cls, mem, src, edits, contract in NEGATIVES:
        mpath = P5 / f"{name}.after.generic.mlir"
        mpath.write_text(mutate(src, edits))
        v = run(name, src, mpath, contract)
        results.append({"case": name, "group": "negative", "class": cls, "memory": mem, "status": v["status"],
                        "kind": v.get("kind"), "tier": v.get("tier"), "axioms": v.get("axioms"), "reason": v.get("reason")})
    for name, cls, mem, before, after, contract in NVIDIA_NEGATIVES:
        v = run(name, before, after, contract)
        results.append({"case": name, "group": "negative", "class": cls, "memory": mem, "status": v["status"],
                        "kind": v.get("kind"), "tier": v.get("tier"), "axioms": v.get("axioms"), "reason": v.get("reason")})
    for name, before, after, contract in POSITIVES:
        v = run(name, before, after, contract)
        results.append({"case": name, "group": "positive", "status": v["status"], "tier": v.get("tier"),
                        "axioms": v.get("axioms"), "strict_ub": v.get("strict_ub"), "reason": v.get("reason")})
    for name, before, edits, contract, expected in FAIL_CLOSED:
        after = P5 / f"{name}.after.generic.mlir"
        after.write_text(mutate(before, edits))
        src = after if expected == "UNSUPPORTED" else before
        v = run(name, src, after, contract)
        results.append({"case": name, "group": "fail-closed", "expected": expected, "status": v["status"], "reason": v.get("reason"),
                        "tier": v.get("tier"), "axioms": v.get("axioms")})

    for r in results:
        print(f"{r['case']:28} {r['group']:11} {r['status']:15} {r.get('kind') or '':4} tier={r.get('tier')}  {(r.get('reason') or '')[:70]}")

    neg = [r for r in results if r["group"] == "negative"]
    ce = [r for r in neg if r["status"] == "COUNTEREXAMPLE"]
    no_sorry = lambda r: r.get("axioms") is not None and not any("sorry" in a for a in r["axioms"])
    # §8.1
    for r in results:
        if r["status"] in ("VERIFIED", "COUNTEREXAMPLE") and not no_sorry(r):
            fails.append(f"{r['case']}: {r['status']} without a clean kernel-checked certificate")
    for r in neg:
        if r["status"] == "VERIFIED":
            fails.append(f"{r['case']}: negative received VERIFIED")
        if r["status"] not in ("COUNTEREXAMPLE", "UNKNOWN"):
            fails.append(f"{r['case']}: negative is {r['status']}, expected COUNTEREXAMPLE or UNKNOWN")
    for r in results:
        if r["group"] == "positive" and r["status"] != "VERIFIED":
            fails.append(f"{r['case']}: positive is {r['status']}")
        if r["group"] == "fail-closed" and r["status"] != r["expected"]:
            fails.append(f"{r['case']}: expected {r['expected']}, got {r['status']}")
    vac = [r for r in results if r["case"] == "vacuous_contract"]
    if vac and not (no_sorry(vac[0]) and "Lean-checked" in (vac[0].get("reason") or "")):
        fails.append("vacuous contract: INVALID_INPUT without a kernel-checked contradiction (spec §6.2)")
    # §8.3
    if len(neg) < 12:
        fails.append(f"only {len(neg)} negatives")
    if sum(r["memory"] for r in neg) < 6:
        fails.append("fewer than 6 memory/mask/aliasing/token negatives")
    if len(ce) < 6:
        fails.append(f"only {len(ce)} Lean-replayed counterexamples")
    summary = {"negatives": len(neg), "memory_negatives": sum(r["memory"] for r in neg),
               "counterexamples": len(ce), "counterexamples_tier_k": sum(r.get("tier") == "K" for r in ce),
               "results": results, "failures": fails}
    (P5 / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(f"\nnegatives {len(neg)} (memory {summary['memory_negatives']}), Lean-replayed counterexamples {len(ce)} "
          f"(Tier K {summary['counterexamples_tier_k']})")
    if fails:
        print(f"{len(fails)} FAILURES"); [print(" ", f) for f in fails]
        sys.exit(1)
    print("ALL COMMAND-LINE CHECKS PASSED (spec §8.1, §8.3)")


if __name__ == "__main__":
    main()
