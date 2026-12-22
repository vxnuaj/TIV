"""Test suite. Run after `lake -d lean build`:  python3 -I scripts/test_frontend.py

1. Corpus: every generic-form optimizer output in experiments/out must import with the expected
   verdict (OK, or UNSUPPORTED for the kernels the initial coverage audit identified as outside §4.6).
2. Mutations: each targeted mutation of a real output must produce the expected status, stage and
   reason fragment, so every parse, round-trip, coverage and typing check is exercised.
3. Contracts: valid and invalid contract JSON against real kernels (spec §6.2).
Mutated inputs are written to experiments/optimizer/bad/ for inspection.
"""
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
OUT = ROOT / "experiments" / "out"
BAD = ROOT / "experiments" / "optimizer" / "bad"
BAD.mkdir(parents=True, exist_ok=True)
fails = []


def run(path, contract=None):
    cmd = [str(EXE), "check", str(path)] + (["--contract", str(contract)] if contract else [])
    p = subprocess.run(cmd, capture_output=True, text=True)
    return json.loads(p.stdout.strip().splitlines()[-1]), p.returncode


def expect(name, got, status, stage=None, reason=None):
    ok = got["status"] == status and (stage is None or got["stage"] == stage) and (reason is None or reason in got["reason"])
    if not ok:
        fails.append(f"{name}: expected {status}/{stage}/{reason!r}, got {got}")
    return ok


# ---------------------------------------------------------------- 1. corpus
UNSUP = {}   # extract and loop joined the fragment before the acceptance run; orderings, scopes and atomics with the full semantics (spec §5.5)
n_ok = n_unsup = 0
for f in sorted(g for g in OUT.glob("*/*.generic.mlir") if g.parent.name not in ("tilegym", "flashinfer")):   # audit statuses: experiments/{tilegym,flashinfer}/verdicts.jsonl
    stem = f.name.split(".O")[0]
    got, _ = run(f)
    if stem in UNSUP:
        n_unsup += expect(f"corpus {f.name}", got, "UNSUPPORTED", "coverage", UNSUP[stem])
    else:
        n_ok += expect(f"corpus {f.name}", got, "OK")
print(f"corpus: {n_ok} OK, {n_unsup} UNSUPPORTED as expected")

# ---------------------------------------------------------------- 2. mutations
BASE = (OUT / "corpus" / "licm_views.O0.generic.mlir").read_text()
SPLIT = (OUT / "corpus" / "split_le_step3.O0.generic.mlir").read_text()
MASK = (OUT / "corpus" / "mask_load_padding.O0.generic.mlir").read_text()
IFM = (OUT / "corpus" / "canon_if_merge.O0.generic.mlir").read_text()


def sub1(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


MUT = [
    # (name, text, status, stage, reason fragment)
    ("parse_truncated", BASE[: len(BASE) // 2], "INVALID_INPUT", "parse", None),
    ("parse_garbled_header", sub1(BASE, '"cuda_tile.make_token"()', 'cuda_tile.make_token()'), "INVALID_INPUT", "parse", "quoted op name"),
    ("roundtrip_noncanonical_type", re.sub(r'(\) -> )!cuda_tile\.tile<i32>$', r"\1!cuda_tile.tile< i32>", SPLIT, count=1, flags=re.M), "INVALID_INPUT", "roundtrip", "round trip"),
    ("invalid_function_type", sub1(SPLIT, "function_type = (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i32>)", "function_type = (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i64>)"), "INVALID_INPUT", "typecheck", "function_type"),
    ("unsupported_op_call", sub1(SPLIT, '"cuda_tile.addi"', '"cuda_tile.call"'), "UNSUPPORTED", "coverage", "cuda_tile.call"),
    ("unsupported_op_atomic", sub1(SPLIT, '"cuda_tile.addi"', '"cuda_tile.atomic_rmw_tko"'), "UNSUPPORTED", "coverage", "atomic_rmw_tko"),
    # §8.2: a non-weak ordering needs a scope, and weak takes none
    ("relaxed_ordering_without_scope", sub1(BASE, "memory_ordering_semantics = 0 : i32", "memory_ordering_semantics = 1 : i32"), "UNSUPPORTED", "coverage", "needs a memory scope"),
    ("weak_ordering_with_scope", sub1(BASE, "memory_ordering_semantics = 0 : i32", "memory_ordering_semantics = 0 : i32, memory_scope = 1 : i32"), "UNSUPPORTED", "coverage", "must not have a memory scope"),
    ("release_load", sub1(BASE, "memory_ordering_semantics = 0 : i32", "memory_ordering_semantics = 3 : i32, memory_scope = 1 : i32"), "UNSUPPORTED", "coverage", "is not allowed"),
    ("unsupported_attr", sub1(SPLIT, "<{overflow = #cuda_tile.overflow<none>}>", "<{overflow = #cuda_tile.overflow<none>, mystery = 1 : i32}>"), "UNSUPPORTED", "coverage", "mystery"),
    # f8E4M3FN is supported with the full semantics (mmaf_scaled); f6E3M2FN is not a Tile IR 13.5 type
    ("unsupported_elem_f6", re.sub(r"tile<i32>", "tile<f6E3M2FN>", SPLIT, count=0), "UNSUPPORTED", "coverage", "f6E3M2FN"),
    ("unsupported_non_pow2_dim", MASK.replace("8xi32", "6xi32").replace("8xi1", "6xi1").replace("8xptr", "6xptr"), "UNSUPPORTED", "coverage", "power of two"),
    # any rank is in the fragment since 9 Dec 2026; the element limit stays
    ("unsupported_too_many_elements", MASK.replace("8xi32", "131072xi32").replace("8xi1", "131072xi1").replace("8xptr", "131072xptr"), "UNSUPPORTED", "coverage", "65536"),
    ("unsupported_unicast_ptr", SPLIT.replace("ptr<i32>", "ptr<i32, #cuda_tile.ptr_attr<unicast>>"), "UNSUPPORTED", "coverage", "unicast"),
    ("unsupported_token_param", sub1(sub1(SPLIT, "(%arg0: !cuda_tile.tile<ptr<i32>>, %arg1: !cuda_tile.tile<i32>)", "(%arg0: !cuda_tile.tile<ptr<i32>>, %arg1: !cuda_tile.token)"),
                                     "function_type = (!cuda_tile.tile<ptr<i32>>, !cuda_tile.tile<i32>)", "function_type = (!cuda_tile.tile<ptr<i32>>, !cuda_tile.token)"),
     "UNSUPPORTED", "coverage", "MD-13"),
    ("invalid_undefined_value", sub1(SPLIT, '"cuda_tile.addi"(%arg', '"cuda_tile.addi"(%999, %arg') if False else re.sub(r'("cuda_tile\.addi"\()%[\w#]+', r"\1%999", SPLIT, count=1), "INVALID_INPUT", "typecheck", "undefined value %999"),
    ("invalid_addi_types", re.sub(r'("cuda_tile\.addi".*?: \()!cuda_tile\.tile<i32>', r"\1!cuda_tile.tile<i64>", SPLIT, count=1), "INVALID_INPUT", "typecheck", "cuda_tile.addi"),
    ("invalid_cmpi_result", re.sub(r'("cuda_tile\.cmpi".*?-> )!cuda_tile\.tile<i1>', r"\1!cuda_tile.tile<i32>", SPLIT, count=1), "INVALID_INPUT", "typecheck", "cuda_tile.cmpi"),
    ("invalid_terminator_position", sub1(SPLIT, '"cuda_tile.return"() : () -> ()', '"cuda_tile.return"() : () -> ()\n"cuda_tile.make_token"() : () -> !cuda_tile.token'), "INVALID_INPUT", "typecheck", "terminator"),
]
# an if with results whose else region is removed
m = re.search(r'\}, \{\n(.*?)\n(\s*)\}\) : \(!cuda_tile\.tile<i1>\) -> !cuda_tile\.tile<i32>', IFM, re.S)
if m:
    MUT.append(("invalid_if_without_else", IFM[: m.start()] + "\n" + m.group(2) + "}) : (!cuda_tile.tile<i1>) -> !cuda_tile.tile<i32>" + IFM[m.end():],
                "INVALID_INPUT", "typecheck", "else region"))
# for loop whose continue passes the wrong type
MUT.append(("invalid_for_continue_type", re.sub(r'"cuda_tile\.continue"\((%[\w#]+)\) : \(!cuda_tile\.tile<i32>\)', r'"cuda_tile.continue"(%arg0) : (!cuda_tile.tile<ptr<i32>>)', SPLIT, count=1),
            "INVALID_INPUT", "typecheck", None))

for name, text, status, stage, reason in MUT:
    p = BAD / f"{name}.mlir"
    p.write_text(text)
    got, _ = run(p)
    expect(f"mutation {name}", got, status, stage, reason)
print(f"mutations: {len(MUT)} run")

# ---------------------------------------------------------------- 3. contracts
K = OUT / "loopsplit" / "family2_unsigned_dynamic.O0.generic.mlir"   # (ptr<i32>, i64, i64, i64)
good = {
    "schema_version": 1, "tile_ir_version": "13.5", "entry": "kernel", "grid": [1, 1, 1],
    "allocations": [{"id": "OUT", "element_type": "i32", "element_count": 1, "alignment_bytes": 4, "writable": True}],
    "arguments": [{"index": 0, "kind": "pointer", "allocation": "OUT", "element_offset": 0},
                  {"index": 1, "kind": "integer", "type": "i64", "signed_min": 0, "signed_max": 100},
                  {"index": 2, "kind": "integer", "type": "i64"},
                  {"index": 3, "kind": "integer", "type": "i64"}],
    "relations": [{"signedness": "unsigned", "lhs": {"arg": 1}, "op": "le", "rhs": {"add": [{"arg": 2}, {"const": 0}]}}],
}


def variant(f):
    import copy
    c = copy.deepcopy(good)
    f(c)
    return c


CONTRACTS = [
    ("contract_good", good, "OK", None),
    ("contract_undeclared_key", variant(lambda c: c.__setitem__("extra", 1)), "INVALID_INPUT", "undeclared key extra"),
    ("contract_missing_relations", variant(lambda c: c.pop("relations")), "INVALID_INPUT", "missing key relations"),
    ("contract_grid", variant(lambda c: c.__setitem__("grid", [2147483648, 1, 1])), "INVALID_INPUT", "grid"),
    ("contract_dup_alloc", variant(lambda c: c["allocations"].append(dict(c["allocations"][0]))), "INVALID_INPUT", "duplicate allocation id"),
    ("contract_alignment", variant(lambda c: c["allocations"][0].__setitem__("alignment_bytes", 3)), "INVALID_INPUT", "alignment_bytes"),
    ("contract_pointee_mismatch", variant(lambda c: c["allocations"][0].__setitem__("element_type", "i64") or c["allocations"][0].__setitem__("alignment_bytes", 8)), "INVALID_INPUT", "does not match allocation"),
    ("contract_unbound_param", variant(lambda c: c["arguments"].pop()), "INVALID_INPUT", "parameter 3 is not bound"),
    ("contract_unused_alloc", variant(lambda c: c["allocations"].append({"id": "X", "element_type": "i32", "element_count": 4, "alignment_bytes": 4, "writable": False})), "INVALID_INPUT", "not used"),
    ("contract_empty_range", variant(lambda c: c["arguments"][1].update(signed_min=5, signed_max=4)), "INVALID_INPUT", "empty range"),
    ("contract_half_range", variant(lambda c: c["arguments"][1].pop("signed_max")), "INVALID_INPUT", "together"),
    ("contract_type_mismatch", variant(lambda c: c["arguments"][2].__setitem__("type", "i32")), "INVALID_INPUT", "does not match parameter"),
    ("contract_relation_ptr", variant(lambda c: c["relations"].append({"signedness": "signed", "lhs": {"arg": 0}, "op": "lt", "rhs": {"const": 1}})), "INVALID_INPUT", "not an integer argument"),
    ("contract_relation_op", variant(lambda c: c["relations"][0].__setitem__("op", "ge")), "INVALID_INPUT", "le, lt or eq"),
    ("contract_offset_outside", variant(lambda c: c["arguments"][0].__setitem__("element_offset", 1)), "INVALID_INPUT", "inside allocation"),
    ("contract_entry_name", variant(lambda c: c.__setitem__("entry", "other")), "INVALID_INPUT", "does not match the kernel"),
]
for name, c, status, reason in CONTRACTS:
    p = BAD / f"{name}.json"
    p.write_text(json.dumps(c, indent=1))
    got, _ = run(K, p)
    expect(name, got, status, "contract", reason)
print(f"contracts: {len(CONTRACTS)} run")

if fails:
    print(f"\n{len(fails)} FAILURES")
    for f in fails:
        print(" ", f)
    sys.exit(1)
print("\nALL IMPORT TESTS PASSED")
