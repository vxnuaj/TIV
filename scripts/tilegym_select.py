"""Choose the specializations to verify, one per TileGym kernel definition.

cuTile compiles one Tile IR kernel per specialization (argument types, constant arguments, autotuned
tile sizes), so a test run yields many kernels per `@ct.kernel` function. The optimizer step
(scripts/modal/modal_tilegym_opt.py) covers every harvested specialization; the Lean verification covers one
per function. Candidates are ordered by -O0 operation count (small witnesses first); the verifier takes
the first of up to three on which the source has a non-vacuity launch, since some test configurations
are degenerate (for example zero strides, so that every lane of a scatter writes one address). The
choice depends only on the source kernel, never on the optimizer output or the verdict. Writes experiments/tilegym/selected.json.

    .venv/bin/python -I scripts/tilegym_select.py
"""
import collections
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS = __import__("os").environ.get("CORPUS", "tilegym")   # or "flashinfer"
KER = ROOT / "experiments" / CORPUS / "kernels"
OUT = ROOT / "experiments" / "out" / CORPUS


def func(name):
    m = re.match(r"(.+?)_K", name)
    return m.group(1) if m else name


def main():
    # kernels from pass 1 (first configuration of every test file, L4) are preferred; later passes
    # (all configurations, B200, RTX PRO 6000) supply only functions that pass 1 did not reach
    first = set()
    for line in (ROOT / "experiments" / CORPUS / "harvest.jsonl").read_text().splitlines():
        r = json.loads(line)
        if "kernel_files" in r and not r.get("full") and "L4" in r.get("gpu", "") and CORPUS == "tilegym":
            first.update(f[: -len(".mlir")] for f in r["kernel_files"])
    groups = collections.defaultdict(list)
    for p in sorted(KER.glob("*.mlir")):
        g = OUT / f"{p.stem}.O0.generic.mlir"
        ops = g.read_text().count('"cuda_tile.') if g.exists() else 10 ** 9
        groups[func(p.stem)].append((ops, len(p.read_text()), p.stem))
    def cands(v):
        pref = [x for x in v if x[2] in first] or v
        return [x[2] for x in sorted(pref)[:3]]
    sel = {f: cands(v) for f, v in sorted(groups.items())}
    (ROOT / "experiments" / CORPUS / "selected.json").write_text(json.dumps(
        {"rule": "per kernel function, up to three candidates (from the first-configuration L4 pass when it reached the function) by fewest cuda_tile operations at -O0; the first with a non-vacuity launch is verified",
         "functions": len(sel), "specializations_harvested": sum(len(v) for v in groups.values()),
         "selected": sel}, indent=1))
    print(len(sel), "functions,", sum(len(v) for v in groups.values()), "specializations")


if __name__ == "__main__":
    main()
