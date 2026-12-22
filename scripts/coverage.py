"""Coverage audit over experiments/out/.

For each kernel with outputs <stem>.O{0..3}.generic.mlir, forms the pass-group pairs
(O0->O1: canonicalize+CSE, O1->O2: +LICM, O2->O3: +loop split+canonicalize), and for each pair reports:
  - in_fragment: every op, element type and memory ordering is inside spec §4 (TIV-Core-13.5)
  - nontrivial: the normalized generic forms differ (locations stripped)
  - obligation: exact-integer | same-op-float | float-rewrite | unsupported-mma
  - unsupported: the out-of-fragment ops/types found
Also cross-checks each kernel's O0..O3 outputs with scripts/mini_eval.py on random inputs where the
evaluator supports the kernel (scalar integer kernels), and reports agreement/mismatch.

Usage:  python3 -I scripts/coverage.py [--json out.json]
"""
import collections
import json
import pathlib
import random
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments" / "out"

ALLOWED_OPS = {
    "module", "entry", "return",
    "constant", "iota", "addi", "subi", "muli", "divi", "remi", "mini", "maxi", "cmpi",
    "andi", "ori", "xori", "exti", "trunci", "select",
    "broadcast", "reshape", "permute",
    "offset", "get_tile_block_id", "get_num_tile_blocks",
    "make_tensor_view", "make_partition_view", "get_tensor_shape", "get_index_space_shape",
    "make_token", "join_tokens", "load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko",
    "assume", "if", "for", "continue", "yield",
}
FLOAT_OPS = {"absf", "addf", "atan2", "ceil", "cmpf", "cosh", "cos", "divf", "exp2", "exp", "fpowf",
             "fpowi", "floor", "fma", "log2", "log", "maxf", "minf", "mulf", "negf", "remf", "rsqrt",
             "sinh", "sin", "sqrt", "subf", "tanh", "tan", "ftof", "ftoi", "itof"}
MMA_OPS = {"mmaf", "mmaf_scaled", "mmai"}
INT_ELEMS = {"i1", "i8", "i16", "i32", "i64"}


def ops_of(text):
    return re.findall(r'"cuda_tile\.([\w$]+)"', text)


def normalize(text):
    text = re.sub(r"\s*loc\([^)]*\)", "", text)
    text = re.sub(r"#loc\d*\s*=.*\n", "", text)
    return "\n".join(l.rstrip() for l in text.splitlines() if l.strip())


def fragment_issues(text):
    issues = set()
    for op in ops_of(text):
        if op not in ALLOWED_OPS:
            issues.add(f"op:{op}")
    for elem in re.findall(r"tile<(?:[\dx]*x)?(?:ptr<)?([a-zA-Z]\w*)", text):
        if elem not in INT_ELEMS and elem != "ptr":
            issues.add(f"elem:{elem}")
    for shape in re.findall(r"tile<([\dx]+)x(?:ptr<)?[a-z]", text):
        dims = [int(d) for d in shape.split("x")]
        n = 1
        for d in dims:
            n *= d
        if len(dims) > 2:
            issues.add(f"rank>{2}:{shape}")
        if n > 4096:
            issues.add(f"elems>4096:{shape}")
    for sem in re.findall(r"memory_ordering_semantics<(\w+)>", text):
        if sem != "weak":
            issues.add(f"ordering:{sem}")
    if re.search(r"tensor_view<[^>]*\?", text):
        issues.add("dynamic-view-shape")
    return sorted(issues)


def float_mma_ops(text):
    """Multiset of float/MMA op instances with their attributes and types (identity for UF reasoning)."""
    lines = re.findall(r'"cuda_tile\.([\w$]+)"\([^)]*\)([^\n]*)', text)
    return collections.Counter((op, re.sub(r"%[\w#]+", "%", rest)) for op, rest in lines
                               if op in FLOAT_OPS or op in MMA_OPS)


def obligation(a, b):
    fa, fb = float_mma_ops(a), float_mma_ops(b)
    if not fa and not fb:
        return "exact-integer"
    kind = "mma" if any(op in MMA_OPS for op, _ in fa + fb) else "float"
    return f"same-op-{kind}" if fa == fb else f"{kind}-rewrite"


EXTENSIONS = {
    "floats-as-UF": lambda i: i.startswith("elem:f") or i.startswith("elem:bf") or i.startswith("elem:tf")
                    or i.removeprefix("op:") in FLOAT_OPS,
    "mma-as-UF": lambda i: i.removeprefix("op:") in MMA_OPS,
    "dynamic-views": lambda i: i == "dynamic-view-shape",
    "size/rank-limits": lambda i: i.startswith("elems>") or i.startswith("rank>"),
    "reduce/scan": lambda i: i in ("op:reduce", "op:scan"),
}


def needed_extensions(issues):
    need = set()
    for i in issues:
        hit = [k for k, f in EXTENSIONS.items() if f(i)]
        need.update(hit or [f"other:{i}"])
    return need


def eval_kernel(path, ints):
    p = subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "mini_eval.py"), str(path)] + [str(i) for i in ints],
                       capture_output=True, text=True)
    if p.returncode != 0:
        msg = (p.stderr.strip().splitlines() or ["?"])[-1]
        return ("ERR", msg)
    return ("OK", p.stdout.strip())


def int_params(path):
    head = re.search(r"entry @\w+\(([^)]*)\)", path.read_text()).group(1)
    return re.findall(r"%\w+: (?:!cuda_tile\.)?tile<(i\d+)>", head)


def rand_value(ty, rng):
    w = int(ty[1:])
    picks = [0, 1, 2, 3, 7, -1, -2, 100, (1 << (w - 1)) - 1, -(1 << (w - 1))] if w > 1 else [0, 1]
    if w > 8:
        picks += [rng.randint(-1000, 1000) for _ in range(4)]
    return rng.choice(picks)


def main():
    rng = random.Random(0)
    rows, evals = [], []
    stems = sorted({p.name.split(".O")[0] for p in OUT.rglob("*.O0.generic.mlir")}, key=str)
    for stem_name in stems:
        files = {lvl: next(OUT.rglob(f"{stem_name}.O{lvl}.generic.mlir"), None) for lvl in range(4)}
        if any(f is None for f in files.values()):
            continue
        texts = {lvl: files[lvl].read_text() for lvl in range(4)}
        group = files[0].parent.name
        for lo, hi, label in [(0, 1, "canonicalize+CSE"), (1, 2, "LICM"), (2, 3, "loop-split+canonicalize")]:
            a, b = texts[lo], texts[hi]
            iss = sorted(set(fragment_issues(a)) | set(fragment_issues(b)))
            rows.append(dict(group=group, kernel=stem_name, pair=f"O{lo}->O{hi}", passes=label,
                             in_fragment=not iss, nontrivial=normalize(a) != normalize(b),
                             obligation=obligation(a, b), unsupported=iss))
        # evaluator cross-check on custom-syntax outputs
        custom = {lvl: files[lvl].with_name(f"{stem_name}.O{lvl}.mlir") for lvl in range(4)}
        params = int_params(custom[0])
        for trial in range(12):
            ints = [rand_value(t, rng) for t in params]
            res = {lvl: eval_kernel(custom[lvl], ints) for lvl in range(4)}
            if any(r[0] == "ERR" and "unsupported" in r[1] for r in res.values()):
                evals.append(dict(kernel=stem_name, status="evaluator-unsupported",
                                  detail=next(r[1] for r in res.values() if r[0] == "ERR")))
                break
            if res[0][0] == "ERR":
                continue  # source UB or evaluator limitation for these inputs; skip
            outs = {lvl: res[lvl] for lvl in range(4)}
            if len({o for o in outs.values()}) > 1 and all(
                    r[0] == "OK" or "deferred UB" in r[1] for r in outs.values()) and all(
                    r == outs[0] for r in outs.values() if r[0] == "OK"):
                # Target hits an overflow-flag violation only because a Pure op was speculated (LICM).
                # Not a miscompile under MD-2 (deferred UB); a miscompile under the literal immediate-UB reading.
                evals.append(dict(kernel=stem_name, status="strict-UB-only", inputs=ints,
                                  results={f"O{l}": f"{r[0]} {r[1]}" for l, r in outs.items()}))
            elif len({o for o in outs.values()}) > 1:
                evals.append(dict(kernel=stem_name, status="MISMATCH", inputs=ints,
                                  results={f"O{l}": f"{r[0]} {r[1]}" for l, r in outs.items()}))
            else:
                evals.append(dict(kernel=stem_name, status="agree", inputs=ints, result=outs[0][1]))

    def count(pred):
        return sum(1 for r in rows if pred(r))

    print(f"kernels: {len({r['kernel'] for r in rows})}, pass-group pairs: {len(rows)}")
    print(f"  in-fragment: {count(lambda r: r['in_fragment'])}")
    print(f"  nontrivial: {count(lambda r: r['nontrivial'])}")
    print(f"  in-fragment AND nontrivial: {count(lambda r: r['in_fragment'] and r['nontrivial'])}")
    print("  nontrivial by pass group:", dict(collections.Counter(r["passes"] for r in rows if r["nontrivial"])))
    print("  obligations (nontrivial pairs):", dict(collections.Counter(r["obligation"] for r in rows if r["nontrivial"])))
    unsup = collections.Counter(i for r in rows for i in r["unsupported"])
    if unsup:
        print("  unsupported items:", dict(unsup.most_common()))
    ev = collections.Counter(e["status"] for e in evals)
    print("evaluator cross-check (trials):", dict(ev))
    for e in evals:
        if e["status"] in ("MISMATCH", "strict-UB-only"):
            print(" ", e["status"], e["kernel"], e["inputs"], e["results"])
    print("evaluator-unsupported kernels:", sorted({e["kernel"] for e in evals if e["status"] == "evaluator-unsupported"}))
    real = [r for r in rows if r["group"] == "realistic"]
    if real:
        print(f"realistic (cuTile samples): pairs {len(real)}, nontrivial {sum(r['nontrivial'] for r in real)}, "
              f"in-fragment {sum(r['in_fragment'] for r in real)}")
        print("  obligations (nontrivial realistic):",
              dict(collections.Counter(r["obligation"] for r in real if r["nontrivial"])))
        need = collections.Counter(frozenset(needed_extensions(r["unsupported"])) for r in real if r["nontrivial"])
        print("  extension sets needed to admit nontrivial realistic pairs:")
        for k, v in need.most_common():
            print(f"    {v:3d}  {sorted(k) or ['none']}")
        for ext in EXTENSIONS:
            sub = [r for r in real if r["nontrivial"] and needed_extensions(r["unsupported"]) <= {ext}]
        cum = []
        order = ["floats-as-UF", "mma-as-UF", "dynamic-views", "size/rank-limits", "reduce/scan"]
        for n in range(1, len(order) + 1):
            allowed = set(order[:n])
            ok = sum(1 for r in real if r["nontrivial"] and needed_extensions(r["unsupported"]) <= allowed)
            cum.append(f"+{order[n-1]}: {ok}")
        print("  cumulative nontrivial realistic pairs admitted:", "; ".join(cum))
    if "--json" in sys.argv:
        out = pathlib.Path(sys.argv[sys.argv.index("--json") + 1])
        out.write_text(json.dumps(dict(pairs=rows, evals=evals), indent=1))
        print("wrote", out)


if __name__ == "__main__":
    main()
