"""Preparation (Modal). Produces the inputs that scripts/test_semantics.py checks locally.

1. Generic form (pipeline step S0, and the -O3 output) for every litmus kernel and for fuzz
   programs regenerated from seeds 0..149 (scripts/fuzz/gen.py is deterministic per seed).
2. GPU runs on an L4 through tileiras -O0 for every litmus test expected to be "ok", and for fuzz
   seeds 0..59 at (ir0, tileiras -O0) and (ir3, tileiras -O3), each with fuzz launch k = 0.
Writes experiments/memory_model/litmus/generic/, experiments/fuzz/p2/, and experiments/out/semantics_gpu.json.
Usage:  .venv/bin/python -I scripts/semantics_prepare.py
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from fuzz.gen import Gen, launch_for            # noqa: E402

LIT = ROOT / "experiments" / "memory_model" / "litmus"
FZ = ROOT / "experiments" / "fuzz" / "p2"


def litmus_spec(grid):
    return (f"grid {grid}\nbuf i32 16 " + " ".join(str(10 + i) for i in range(16)) +
            "\nbuf i32 16 " + " ".join(["99"] * 16) + "\nint i32 7\n")


def fuzz_spec(L):
    return ("grid %d\nbuf i32 %d %s\nbuf i32 %d %s\n" % (L["grid"], len(L["A"]), " ".join(map(str, L["A"])), len(L["B"]), " ".join(map(str, L["B"])))
            + "".join(f"int i32 {s}\n" for s in L["scalars"]))


def main():
    import modal
    from infra.modal_fuzz import app, optimize_batch, gpu_batch
    exp = json.loads((LIT / "expected.json").read_text())
    items = [(f"lit:{n}", (LIT / f"{n}.mlir").read_text()) for n in exp]
    progs = {}
    for s in range(150):
        p = Gen(s).program()
        progs[s] = p
        items.append((f"fz:{s}", p.render(f"fuzz{s}")))
    (LIT / "generic").mkdir(parents=True, exist_ok=True)
    FZ.mkdir(parents=True, exist_ok=True)
    with modal.enable_output(), app.run():
        res = optimize_batch.remote(items)
        by = {r["name"]: r for r in res}
        for n in exp:
            r = by[f"lit:{n}"]
            if r.get("S0") is None:
                print("litmus does not parse:", n, r.get("S0_err", "")[:400])
                continue
            (LIT / "generic" / f"{n}.generic.mlir").write_text(r["S0"])
        for s in progs:
            r = by[f"fz:{s}"]
            (FZ / f"fuzz{s}.S0.generic.mlir").write_text(r["S0"] or "")
            (FZ / f"fuzz{s}.O3.generic.mlir").write_text(r.get("O3_generic") or "")
        gitems = []
        for n, e in exp.items():
            if e["status"] == "ok" and (LIT / "generic" / f"{n}.generic.mlir").exists():
                t = (LIT / "generic" / f"{n}.generic.mlir").read_text()
                gitems.append({"name": n, "O0": t, "O3": t, "spec": litmus_spec(e["grid"]), "configs": [(0, 0)]})
        for s in range(60):
            o = by[f"fz:{s}"]
            if o.get("S0") and o.get("O3_generic"):
                L = launch_for(s * 10 + 0, progs[s].grid)
                gitems.append({"name": f"fuzz{s}", "O0": o["S0"], "O3": o["O3_generic"], "spec": fuzz_spec(L), "configs": [(0, 0), (3, 3)]})
        g = gpu_batch.remote(gitems)
    (ROOT / "experiments" / "out" / "semantics_gpu.json").write_text(json.dumps(g, indent=1))
    print("gpu:", g.get("meta", "").strip(), "rows:", len(g.get("results", [])))


if __name__ == "__main__":
    main()
