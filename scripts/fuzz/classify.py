"""Classify minimized loop-split failures into known families (triage).

For each experiments/fuzz/<campaign>/min/*.min.mlir, gets the IR that loop-split receives (pipeline
step S3) from Modal, replays it in the reference semantics on the recorded launch, and records every
`for` whose body compares the induction variable with a value (lb, ub, step, c, predicate,
signedness). The split point is then recomputed exactly as LoopSplit.cpp does, in exact integers and in
wrapping arithmetic, to decide which known family applies.

  F1  c + 1 overflows (c is the type maximum, predicate > or <=)
  F2  sp - lb wraps (unsigned loop, sp < lb) with a step that does not divide 2^w
  F3  the alignment lb + ceildiv(sp - lb, step) * step leaves the type range (or sp - lb overflows signed)
  IV  the comparison operand is a loop-carried iter_value (crash or dominance error)
A failure matching none of these is reported as NEW.
Usage:  .venv/bin/python -I scripts/fuzz/classify.py c1
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from tilesem import interp                                  # noqa: E402
from tilesem.interp import Machine, run_kernel, Launch, int_scalar   # noqa: E402

RECORDS = []


def wrap_families(pred, signed, w, lb, ub, step, c):
    lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)
    fam = set()
    sp = c
    if pred in ("greater_than", "less_than_or_equal"):
        sp = c + 1
        if sp > hi:
            fam.add("F1")
    if step != 1:
        d = sp - lb
        if d < lo or d > hi:
            fam.add("F2" if (not signed and d < 0) else "F3")
        k = -((-d) // step)
        a = lb + k * step
        if a < lo or a > hi or k * step < lo or k * step > hi:
            fam.add("F3")
    return fam


class Rec(Machine):
    def op_for(self, op, vals, env):
        lb, ub, st, *init = vals
        uns = interp.attr(op, "unsignedCmp") is True
        blk = op.regions[0].blocks[0]
        ivname = blk.args[0][0]
        iter_names = {a[0] for a in blk.args[1:]}
        w = lb.w
        info = dict(w=w, signed=not uns, lb=int_scalar(lb, not uns), ub=int_scalar(ub, not uns), step=int_scalar(st, True))
        def walk(ops):
            for o in ops:
                yield o
                if o.short == "if":
                    for r in o.regions:
                        yield from walk(r.blocks[0].ops)
        for o in walk(blk.ops):
            if o.short == "cmpi" and ivname in o.operands:
                pred = interp.enum_attr(o, "comparison_predicate")
                other = o.operands[1] if o.operands[0] == ivname else o.operands[0]
                if o.operands[1] == ivname:
                    pred = {"less_than": "greater_than", "greater_than": "less_than",
                            "less_than_or_equal": "greater_than_or_equal", "greater_than_or_equal": "less_than_or_equal"}.get(pred, pred)
                cmp_signed = (interp.enum_attr(o, "signedness") or "signed") == "signed"
                rec = dict(info, pred=pred, cmp_signed=cmp_signed, other=other)
                if other in iter_names:
                    rec["family"] = ["IV"]
                elif other in env:
                    c = int_scalar(env[other], not uns)
                    rec["c"] = c
                    rec["family"] = sorted(wrap_families(pred, not uns, w, info["lb"], info["ub"], info["step"], c))
                else:
                    rec["family"] = ["(defined inside loop)"]
                RECORDS.append(rec)
        return super().op_for(op, vals, env)


def main():
    import modal
    from infra.modal_fuzz import app, optimize_batch
    camp = sys.argv[1]
    mdir = ROOT / "experiments" / "fuzz" / camp / "min"
    files = sorted(mdir.glob("*.min.mlir"))
    with app.run():
        opts = optimize_batch.remote([(f.name, f.read_text()) for f in files])
    rows = []
    for f, o in zip(files, opts):
        meta = json.loads(f.with_name(f.name.replace(".min.mlir", ".launch.json")).read_text())
        sig = meta["signature"]
        RECORDS.clear()
        text = o.get("S3")
        if text is None:
            rows.append(dict(kernel=f.name, signature=sig, family="?", note="S3 unavailable"))
            continue
        L = meta
        la = Launch([("ptr", 0, 0), ("ptr", 1, 0)] + [("int", s) for s in L["scalars"]],
                    [("i32", L["A"], False), ("i32", L["B"], True)], (L["grid"], 1, 1))
        orig = interp.Machine
        interp.Machine = Rec
        try:
            run_kernel(text, la)
        finally:
            interp.Machine = orig
        fams = sorted({x for r in RECORDS for x in r["family"] if x.startswith(("F", "IV"))})
        rows.append(dict(kernel=f.name, signature=sig, family=",".join(fams) or "NEW", candidates=RECORDS[:6]))
    out = mdir / "classification.json"
    out.write_text(json.dumps(rows, indent=1))
    for r in rows:
        print(r["kernel"], r["signature"][:2], "->", r["family"])
        for c in r.get("candidates", [])[:3]:
            print("    ", {k: c[k] for k in c if k in ("pred", "signed", "w", "lb", "ub", "step", "c", "family")})


if __name__ == "__main__":
    main()
