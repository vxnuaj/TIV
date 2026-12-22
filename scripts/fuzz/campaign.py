"""Differential fuzzing campaign.

  .venv/bin/python -I scripts/fuzz/campaign.py run --name c1 --seeds 0:200 [--gpu 60]
  .venv/bin/python -I scripts/fuzz/campaign.py minimize --name c1 --seed 17

`run` generates UB-free kernels (scripts/fuzz/gen.py), runs them through the pinned v13.5.0 optimizer
pass by pass on Modal (scripts/modal/modal_fuzz.py), evaluates every step with the reference semantics
(scripts/tilesem) on several launches, and records any divergence with the first pass that introduces
it. With --gpu N it also runs N programs on an L4 through tileiras, in three configurations:
ir0_t0 (unoptimized IR, tileiras -O0), ir0_t3 (unoptimized IR, tileiras -O3) and ir3_t3 (optimizer -O3
IR, tileiras -O3), and compares each with the semantics.
Results go to experiments/fuzz/<name>/ (programs, results.json, summary.md).
"""
import argparse
import json
import pathlib
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from fuzz.gen import Gen, launch_for, SLOTS            # noqa: E402
from tilesem.interp import run_kernel, Launch           # noqa: E402

STEPS = ["S0", "S1", "S2", "S3", "S4", "S5"]
PASS_OF = {"S1": "canonicalize", "S2": "cse", "S3": "cuda-tile-licm", "S4": "loop-split", "S5": "canonicalize (second)"}
LAUNCHES = 3


def make_launch(seed, k, grid):
    L = launch_for(seed * 10 + k, grid)
    return L


def eval_text(text, L):
    la = Launch([("ptr", 0, 0), ("ptr", 1, 0)] + [("int", s) for s in L["scalars"]],
                [("i32", L["A"], False), ("i32", L["B"], True)], (L["grid"], 1, 1))
    try:
        st, mem = run_kernel(text, la)
    except Exception as e:  # evaluator crash is a tool bug, recorded separately
        return f"evaluator-error: {type(e).__name__}: {e}", None
    return st, (mem[1] if st == "ok" else None)


def spec_for(L):
    lines = [f"grid {L['grid']}", "buf i32 %d %s" % (len(L["A"]), " ".join(map(str, L["A"]))),
             "buf i32 %d %s" % (len(L["B"]), " ".join(map(str, L["B"])))]
    lines += [f"int i32 {s}" for s in L["scalars"]]
    return "\n".join(lines) + "\n"


def analyse(seed, prog_text, opt, grid):
    rec = {"seed": seed, "grid": grid}
    if opt.get("S0") is None:
        rec["status"] = "invalid-program"
        rec["error"] = opt.get("S0_err", "")[:800]
        return rec
    missing = [s for s in STEPS if opt.get(s) is None]
    if missing:
        rec["status"] = "optimizer-error"
        rec["error"] = {s: opt.get(s + "_err", "")[:800] for s in missing}
        return rec
    rec["launches"] = []
    for k in range(LAUNCHES):
        L = make_launch(seed, k, grid)
        outs = {s: eval_text(opt[s], L) for s in STEPS}
        base_st, base = outs["S0"]
        entry = {"k": k, "S0": base_st}
        if base_st != "ok":
            entry["kind"] = "source-not-ok"
        else:
            diverge = None
            for s in STEPS[1:]:
                st, m = outs[s]
                if st != "ok" or m != base:
                    diverge = s
                    entry["first_divergent_step"] = s
                    entry["pass"] = PASS_OF[s]
                    entry["target_status"] = st
                    if m is not None:
                        diffs = [i for i, (a, b) in enumerate(zip(base, m)) if a != b]
                        entry["diff_slots"] = diffs[:16]
                        entry["expected"] = [base[i] for i in diffs[:8]]
                        entry["got"] = [m[i] for i in diffs[:8]]
                    break
            entry["kind"] = "mismatch" if diverge else "agree"
        rec["launches"].append(entry)
    kinds = {e["kind"] for e in rec["launches"]}
    rec["status"] = "mismatch" if "mismatch" in kinds else ("source-not-ok" if kinds == {"source-not-ok"} else "agree")
    return rec


def run(args):
    import modal
    from infra.modal_fuzz import app, optimize_batch, gpu_batch
    out = ROOT / "experiments" / "fuzz" / args.name
    (out / "progs").mkdir(parents=True, exist_ok=True)
    lo, hi = (int(x) for x in args.seeds.split(":"))
    progs = {}
    for seed in range(lo, hi):
        g = Gen(seed, size=args.size)
        p = g.program()
        text = p.render(f"fuzz{seed}")
        (out / "progs" / f"fuzz{seed}.mlir").write_text(text)
        progs[seed] = (text, p.grid)
    t0 = time.time()
    with modal.enable_output(), app.run():
        opts = optimize_batch.remote([(f"fuzz{s}", progs[s][0]) for s in progs])
        print(f"optimized {len(opts)} programs in {time.time() - t0:.0f}s")
        by = {int(o["name"][4:]): o for o in opts}
        records = [analyse(s, progs[s][0], by[s], progs[s][1]) for s in sorted(progs)]
        gpu_rows = []
        if args.gpu:
            pick = [r for r in records if r["status"] in ("agree", "mismatch")][: args.gpu]
            items = []
            for r in pick:
                s = r["seed"]
                o = by[s]
                if not o.get("O0") or not o.get("O3"):
                    continue
                L = make_launch(s, 0, r["grid"])
                items.append({"name": f"fuzz{s}", "O0": o["O0"], "O3": o["O3"], "spec": spec_for(L),
                              "configs": [(0, 0), (0, 3), (3, 3)]})
            g = gpu_batch.remote(items)
            print("gpu:", g.get("meta", "").strip(), g.get("error", ""))
            gpu_rows = g.get("results", [])
    # GPU comparison against the semantics
    gpu_summary = []
    for row in gpu_rows:
        s = int(row["name"][4:])
        L = make_launch(s, 0, progs[s][1])
        st, ref = eval_text(by[s]["S0"], L)
        res = {"seed": s, "semantics": st}
        for cfg in ("ir0_t0", "ir0_t3", "ir3_t3"):
            v = row.get(cfg, "MISSING")
            if v.startswith(("COMPILE_ERROR", "RUN_ERROR", "MISSING")):
                res[cfg] = v[:300]
                continue
            lines = v.splitlines()
            got = [int(x) for x in lines[1].split()] if len(lines) > 1 else None
            if st == "ok" and got is not None:
                res[cfg] = "agree" if got == ref else "MISMATCH"
                if got != ref:
                    diffs = [i for i, (a, b) in enumerate(zip(ref, got)) if a != b]
                    res[cfg + "_diff"] = {"slots": diffs[:16], "expected": [ref[i] for i in diffs[:8]], "got": [got[i] for i in diffs[:8]]}
            else:
                res[cfg] = "n/a"
        gpu_summary.append(res)
    (out / "results.json").write_text(json.dumps({"records": records, "gpu": gpu_summary}, indent=1))
    summarize(out, records, gpu_summary)


def summarize(out, records, gpu):
    import collections
    st = collections.Counter(r["status"] for r in records)
    label = {"agree": "Every pass preserves the result", "mismatch": "A pass changes the result",
             "optimizer-error": "The optimizer fails", "invalid-program": "Invalid generated program"}
    lines = [f"# Fuzzing campaign {out.name}", "",
             f"{len(records)} random programs, each optimized one pass at a time (canonicalize, CSE, LICM, loop "
             "splitting, canonicalize) and evaluated by the reference semantics after every pass.", "",
             "| Outcome | Programs |", "|---|---|"]
    lines += [f"| {label.get(k, k)} | {v} |" for k, v in sorted(st.items(), key=lambda x: -x[1])]
    mism = [r for r in records if r["status"] == "mismatch"]
    if mism:
        by_pass = collections.Counter(e["pass"] for r in mism for e in r["launches"] if e["kind"] == "mismatch")
        lines += ["", "## Programs whose result changes", "",
                  "Differing launches by the first pass after which they differ: "
                  + ", ".join(f"{k} {v}" for k, v in by_pass.most_common()) + ".", "",
                  ", ".join(f"fuzz{r['seed']}" for r in mism) + "."]
    if gpu:
        names = {"ir0_t0": "-O0, tileiras -O0", "ir0_t3": "-O0, tileiras -O3", "ir3_t3": "-O3, tileiras -O3"}
        lines += ["", "## GPU runs", "",
                  f"For {len(gpu)} programs, the optimizer's -O0 and -O3 outputs were compiled with `tileiras` and run "
                  "on an NVIDIA L4, and the stored memory was compared with the semantics.", "",
                  "| Optimizer, tileiras | Agree | Differ |", "|---|---|---|"]
        for cfg in ("ir0_t0", "ir0_t3", "ir3_t3"):
            c = collections.Counter(g.get(cfg, "missing") for g in gpu)
            lines.append(f"| {names[cfg]} | {c.get('agree', 0)} | {c.get('MISMATCH', 0)} |")
        for g in gpu:
            for cfg in ("ir0_t0", "ir0_t3", "ir3_t3"):
                if g.get(cfg) == "MISMATCH":
                    d = g[cfg + "_diff"]
                    slots = "; ".join(f"slot {a}: {b} instead of {e}" for a, e, b in zip(d["slots"], d["expected"], d["got"]))
                    lines.append(f"\nfuzz{g['seed']} ({names[cfg]}) differs from the source: {slots}.")
    bad = [r for r in records if r["status"] in ("invalid-program", "optimizer-error")]
    if bad:
        lines += ["", "## Optimizer failures", ""]
        for r in bad:
            err = str(r.get("error"))
            if "Stack dump" in err or "PLEASE submit a bug report" in err:
                what = "the optimizer crashes in loop splitting (NVIDIA/cuda-tile#29)"
            elif "does not dominate" in err:
                what = "loop splitting produces invalid IR (an operand does not dominate its use)"
            else:
                what = (err.strip().splitlines() or ["unknown error"])[0][:160]
            lines.append(f"- fuzz{r['seed']}: {what}.")
    srcbad = [(r["seed"], e["S0"]) for r in records for e in r.get("launches", []) if e["kind"] == "source-not-ok"]
    if srcbad:
        lines += ["", f"{len(srcbad)} launches were skipped because the source itself is undefined on them or exceeds "
                  "the evaluator's limits."]
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:60]))


def failure_signature(seed, grid, opt, k=None):
    """('crash', step) | ('mismatch', pass, k) | None"""
    if opt.get("S0") is None:
        return None
    for s in STEPS[1:]:
        if opt.get(s) is None:
            return ("crash", s)
    rec = analyse(seed, None, opt, grid)
    for e in rec.get("launches", []):
        if e["kind"] == "mismatch" and (k is None or e["k"] == k):
            return ("mismatch", e["pass"], e["k"])
    return None


def minimize(args):
    import modal
    from infra.modal_fuzz import app, optimize_batch
    out = ROOT / "experiments" / "fuzz" / args.name
    prog = Gen(args.seed, size=args.size).program()
    grid = prog.grid
    with modal.enable_output(), app.run():
        opt = optimize_batch.remote([("orig", prog.render(f"fuzz{args.seed}"))])[0]
        target = failure_signature(args.seed, grid, opt)
        print("target signature:", target, "lines:", prog.line_count())
        if target is None:
            print("not reproducible")
            return
        k = target[2] if target[0] == "mismatch" else None
        rounds = 0
        while rounds < args.rounds:
            rounds += 1
            cands = []
            for path in prog.paths():
                for c in (prog.drop(path), prog.neutralize(path)):
                    if c is not None and c.line_count() < prog.line_count():
                        cands.append(c)
            if not cands:
                break
            cands.sort(key=lambda c: c.line_count())
            cands = cands[:120]
            res = optimize_batch.remote([(f"c{i}", c.render(f"fuzz{args.seed}")) for i, c in enumerate(cands)])
            best = None
            for c, o in zip(cands, res):
                sig = failure_signature(args.seed, grid, o, k)
                if sig is not None and sig[:2] == target[:2]:
                    best = c
                    break
            print(f"round {rounds}: {len(cands)} candidates, best lines {best.line_count() if best else None}")
            if best is None:
                break
            prog = best
    text = prog.render(f"fuzz{args.seed}")
    mdir = out / "min"
    mdir.mkdir(parents=True, exist_ok=True)
    (mdir / f"fuzz{args.seed}.min.mlir").write_text(text)
    L = make_launch(args.seed, k or 0, grid)
    (mdir / f"fuzz{args.seed}.launch.json").write_text(json.dumps({"signature": list(target), "launch_k": k, **L}, indent=1))
    print(text)
    print("signature", target, "launch", {kk: L[kk] for kk in ("scalars", "grid")})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "minimize"])
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--name", required=True)
    ap.add_argument("--seeds", default="0:50")
    ap.add_argument("--size", type=int, default=24)
    ap.add_argument("--gpu", type=int, default=0)
    ap.add_argument("--rounds", type=int, default=10 ** 9, help="minimize: shrinking rounds (0 records the program as is)")
    args = ap.parse_args()
    run(args) if args.cmd == "run" else minimize(args)


if __name__ == "__main__":
    main()
