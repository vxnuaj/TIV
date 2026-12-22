"""Regression suite for import and semantics edge cases (two rounds of test pairs).
    .venv/bin/python -I scripts/review_tests.py

The test pairs are the review's own files in experiments/regressions/round1/review/. For each pair, checks:
  * the Lean executable's `verify` (import, then `Check.check`) does not answer VERIFIED;
  * the identity pair P, P still verifies, so the rejection is not a failure to read P;
  * literal cases: `run` stores exactly the bits MLIR's APFloat gives for P and for Q;
  * spelling cases: import rejects Q with a canonical-form reason;
  * section C cases: the run of P stores the value NVIDIA's rules give, or reaches undefined behavior.
Exit status 0 when every check holds.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REV = ROOT / "experiments" / "regressions" / "round1" / "review"
REV2 = ROOT / "experiments" / "regressions" / "round2" / "review2" / "cases"
LEAN = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"

# finding 1 and 3: (name, P's stored bits, Q's stored bits), from APFloat nearest-even parsing
LITERALS = [
    ("exp", 0x52, 0x38),            # f8E4M3FN 10 and 1
    ("exp2", 0x49, 0x3C),           # f8E5M2 10 and 1
    ("exp3", 0x86, 0x7F),           # f8E8M0FNU 128 and 1
    ("exp4", 0x92, 0x78),           # f8E5M3FNU 10 and 1
    ("tf", 0x41200000, 0x3F800000),  # tf32 10 and 1
    ("zero", 0x80, 0x00),           # f8E4M3FN -0.0 and +0.0
    ("double", 0x39, 0x38),         # f8E4M3FN just above the 1.0625 midpoint, and 1.0
    ("floatlim", 0x7E, 0x7F),       # f8E4M3FN 449.0 (rounds to 448) and hex 0x7F (NaN)
    ("tfhex", 0x40000000, 0x00020000),  # tf32 compact hex 0x20000 (2.0) and 16 subnormal units
]
# finding 2: Q spells an attribute in a form NVIDIA's printer never produces
SPELLINGS = ["bounded", "space", "perm"]
# finding 5 and 13: module globals and allocas must agree
DEFS = ["global", "alloc"]
# the review's controls: canonical spellings, rejected by the checker itself
CONTROLS = ["boundedctl", "spacectl", "permctl"]
# section C: semantics fidelity (run P alone)
C_STORES = [
    ("red", [[1]]),      # C4: an and-reduction of two true i1 values with identity true
    ("cmp", [[0]]),      # C5: ordered not_equal with a NaN operand is false
    ("sat", [[0x7E]]),   # C5: f32 1000 to f8E4M3FN saturates to 448
    ("bool", [[2, 1]]),  # C3: an i1 view load maps the byte 2 to 1
]
C_UB = {
    "assume": "div_by",           # C1: div_by on a tensor view checks its base address
    "shape": "does not fit",      # C1: get_tensor_shape of 256 into i8
    "gather": "index space",      # C1: a gather/scatter origin outside the tensor
    "multi": "multicast",         # C1: a multicast f16 view with a 2-byte aligned base
    "ftoi": "ftoi",               # C6: ftoi of infinity
}


def tp(*args):
    r = subprocess.run([str(LEAN), *map(str, args)], capture_output=True, text=True, timeout=600)
    lines = [l for l in r.stdout.splitlines() if l.startswith("{")]
    return json.loads(lines[-1]) if lines else {"raw": r.stdout + r.stderr}


def main():
    fails = []

    def expect(ok, what):
        print(("ok    " if ok else "FAIL  ") + what)
        if not ok:
            fails.append(what)

    for n in [x[0] for x in LITERALS] + SPELLINGS + DEFS + CONTROLS:
        P, Q = REV / f"{n}.P.mlir", REV / f"{n}.Q.mlir"
        v = tp("verify", P, Q)
        expect(v.get("verdict") != "VERIFIED", f"{n}: P, Q not verified ({v.get('verdict')}: {v.get('reason', '')[:70]})")
        if n not in DEFS:  # alloc's P itself is outside the fragment
            vi = tp("verify", P, P)
            expect(vi.get("verdict") == "VERIFIED", f"{n}: identity P, P verified")
    for n, bp, bq in LITERALS:
        launch = REV / f"{n}.json"
        for side, want in (("P", bp), ("Q", bq)):
            r = tp("run", REV / f"{n}.{side}.mlir", "--launch", launch)
            got = (r.get("memory") or [[None]])[0][0]
            expect(r.get("status") == "ok" and got == want, f"{n}.{side}: stores {want:#x} (got {got if got is None else hex(got)})")
    for n in SPELLINGS:
        c = REV / f"{n}.contract.json"
        r = tp("check", REV / f"{n}.Q.mlir", *(["--contract", c] if c.exists() else []))
        expect(r.get("status") == "UNSUPPORTED" and "canonical form" in r.get("reason", ""),
               f"{n}.Q: import rejects the spelling ({r.get('reason', '')[:70]})")
    for n, want in C_STORES:
        r = tp("run", REV / f"{n}.P.mlir", "--launch", REV / f"{n}.json")
        expect(r.get("status") == "ok" and r.get("memory") == want, f"{n}: stores {want} (got {r.get('memory')})")
    for n, why in C_UB.items():
        r = tp("run", REV / f"{n}.P.mlir", "--launch", REV / f"{n}.json")
        expect(r.get("status") == "ub" and why in r.get("reason", ""), f"{n}: undefined behavior ({r.get('reason', '')[:60]})")
    # E5: a contract alignment no launch can satisfy is rejected, not silently empty
    r = tp("check", REV / "flag.P.mlir", "--contract", REV / "align.contract.json")
    expect(r.get("status") == "INVALID_INPUT" and "above 256" in r.get("reason", ""), "align: 512-byte contract alignment rejected")
    # round 2
    for n, side, want in [("iota", "Q", "INVALID_INPUT"), ("rank", "P", "UNSUPPORTED"), ("batch", "P", "INVALID_INPUT"),
                          ("mma", "P", "UNSUPPORTED"), ("get", "P", "OK"), ("umin", "P", "OK"), ("umax", "P", "OK"),
                          ("away", "P", "OK")]:
        r = tp("check", REV2 / f"{n}.{side}.mlir")
        expect(r.get("status") == want, f"round 2 {n}.{side}: import {want} (got {r.get('status')}: {r.get('reason', '')[:60]})")
    for n in ["stride", "grid"]:
        r = tp("check", REV2 / f"{n}.P.mlir", "--contract", REV2 / f"{n}.contract.json")
        expect(r.get("status") == "INVALID_INPUT", f"round 2 {n}: contract rejected ({r.get('reason', '')[:60]})")
    for n, want in [("pos_inf", [[124]]), ("neg_zero", [[128]]), ("negative", [[128]])]:
        r = tp("run", REV2 / f"{n}.P.mlir", "--launch", REV2 / f"{n}.json")
        expect(r.get("status") == "ok" and r.get("memory") == want, f"round 2 {n}: stores {want} (got {r.get('memory')})")
    for n in ["maxf", "minf"]:
        r = tp("run", REV2 / f"{n}.P.mlir", "--launch", REV2 / f"{n}.json")
        expect(r.get("status") == "ub", f"round 2 {n}: signed-zero tie makes the assumption fail ({r.get('reason', '')[:50]})")
    r = tp("strict-free", REV2 / "strict.P.mlir")
    expect(r.get("strict_free") is True, "round 2 strict: absi counts as flag-free")
    print(f"\n{len(fails)} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
