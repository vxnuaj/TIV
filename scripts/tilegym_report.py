"""Triage and coverage table for the TileGym audit.

Reads experiments/tilegym/{inventory,selected}.json and verdicts.jsonl, classifies every kernel
function by outcome and cause, and writes experiments/tilegym/summary.json and summary.md.

A function's outcome is its best level: VERIFIED if every level -O1 to -O3 is VERIFIED, else the
first non-verified level's status. Causes are assigned by fixed rules on the recorded reasons (and,
for missing witnesses, on `tiv explain` of the first square launch), not by hand.

    .venv/bin/python -I scripts/tilegym_report.py [--explain]
"""
import collections
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS = __import__("os").environ.get("CORPUS", "tilegym")   # or "flashinfer"
TG = ROOT / "experiments" / CORPUS
OUT = ROOT / "experiments" / "out" / CORPUS
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
sys.path.insert(0, str(ROOT / "scripts"))


def suite_of(path):
    p = path.replace("src/tilegym/", "")
    if p.startswith("suites/"):
        return p.split("/")[1]
    if p.startswith("transformers/"):
        return "transformers"
    return "ops"


def cause(rec):
    st, r = rec["status"], (rec.get("reason") or "") + " " + (rec.get("checker_reason") or "")
    if st == "VERIFIED":
        return "verified"
    if st in ("UNSUPPORTED", "INVALID_INPUT"):
        m = re.search(r"tile rank \d+ exceeds 4", r)   # before 9 Dec 2026 (rank limit lifted)
        if m:
            return "unsupported: tile rank above 4"
        m = re.search(r"operation (?:`|')?([\w.]+)", r) or re.search(r"cuda_tile\.(\w+)", r)
        return f"unsupported: {m.group(1) if m else r.strip()[:60]}"
    if "undefined on every launch" in r:
        return "source undefined: cuTile Python 1.8.1's false divisibility assumption (bugs/, bug 4)"
    if "no launch found" in r:
        return "no witness launch: " + rec.get("explain", "not explained")
    if "exceeded" in r and "candidate launches" in r:
        return "evaluation time limit"
    m = re.search(r"checker: (.*?)(;|$)", r)
    if m:
        msg = re.sub(r"cuda_tile\.", "", m.group(1))
        msg = re.sub(r"\(P at .*?\)", "", msg).strip()
        msg = re.sub(r"^(in loop body: )+", "in a loop body: ", msg)
        return "checker rejects: " + msg
    if "certificate did not pass" in r:
        return "certificate limit"
    return st.lower() + ": " + r.strip()[:80]


CACHE = TG / "explain_cache.json"   # kernel -> cause, so regenerating the summary does not rerun the diagnostics


def explain(kernel, out=None):
    """Why no witness: the taint check (`tiv taint`) and the canonical run on the first generated
    launch (`tiv canon-run`). Results are cached in experiments/<corpus>/explain_cache.json."""
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    if kernel not in cache:
        cache[kernel] = explain_run(kernel, out)
        CACHE.write_text(json.dumps(cache, indent=1, sort_keys=True))
    return cache[kernel]


def explain_run(kernel, out=None):
    import tilegym_verify as tv
    p = (out or OUT) / f"{kernel}.O0.generic.mlir"
    ps = tv.pc.params(p.read_text())
    Ls = list(tv.shaped_launches(p, ps))[:1] or list(tv.pc.tensor_launches(ps))[:1]
    f = ROOT / "experiments" / "out" / "explain_launch.json"
    f.write_text(json.dumps(Ls[0][0]) if Ls else "{}")
    try:
        t = json.loads(subprocess.run([str(EXE), "taint", str(p)], capture_output=True, text=True, timeout=120).stdout.strip())["taint"]
        c = json.loads(subprocess.run([str(EXE), "canon-run", str(p), "--launch", str(f)], capture_output=True, text=True,
                                      timeout=300).stdout.strip())["canon"] if Ls else "no launch"
    except Exception:
        return "evaluation time limit"
    if "atomic" in t or "MD-22" in c:
        return "atomics with more than one active lane (not modeled)"
    if c.startswith("ub: partition view index") or c.startswith("ub: out-of-bounds") or "strictly positive" in c:
        return "no defined launch among the generated shapes"
    if t != "ok":
        return "values from memory or reductions reach control or addresses (taint check)"
    return "no defined launch among the generated shapes"


def main():
    inv = json.loads((TG / "inventory.json").read_text())["kernels"]
    sel = json.loads((TG / "selected.json").read_text())["selected"]
    recs = [json.loads(l) for l in (TG / "verdicts.jsonl").read_text().splitlines() if l.strip()]
    # the functions whose source was undefined under cuTile 1.8.1 (a false assume, bugs/ bug 4) were re-harvested
    # with cuTile 1.9.0, which fixes it (experiments/tilegym/rerun_cutile_1_9_0): their verdicts replace the 1.8.1 ones
    v190 = TG / "rerun_cutile_1_9_0" / "verdicts.jsonl"
    if CORPUS == "tilegym" and v190.exists():
        new = [dict(json.loads(l), cutile="1.9.0") for l in v190.read_text().splitlines() if l.strip()]
        redo = {r["function"] for r in new}
        recs = [r for r in recs if r["function"] not in redo] + new
    by_fn = collections.defaultdict(list)
    for r in recs:
        by_fn[r["function"]].append(r)
    if "--explain" in sys.argv:
        for fn, rs in by_fn.items():
            for r in rs:
                if "no launch found" in (r.get("reason") or "") and "explain" not in r:
                    r["explain"] = explain(r["kernel"], OUT / "rerun_cutile_1_9_0" if r.get("cutile") == "1.9.0" else None)
    funcs = {}
    # FlashInfer's verdicts name one specialization per function, not the inventory's function names
    entries = inv if CORPUS != "flashinfer" else [{"kernel": f, "file": "flashinfer"} for f in sel]
    for k in entries:
        fn = k["kernel"]
        if fn in funcs:
            continue
        rs = sorted(by_fn.get(fn, []), key=lambda r: (r.get("level") or 0))
        if fn not in sel:
            outcome, why = "NOT_HARVESTED", "not reached by the tests"
        elif not rs:
            outcome, why = "PENDING", "not run yet"
        else:
            bad = [r for r in rs if r["status"] != "VERIFIED"]
            outcome = "VERIFIED" if not bad and len(rs) == 3 else (bad[0]["status"] if bad else "PENDING")
            why = cause(bad[0]) if bad else "verified"
        funcs[fn] = {"suite": suite_of(k["file"]), "file": k["file"], "outcome": outcome, "cause": why,
                     "levels": {r.get("level"): r["status"] for r in rs},
                     "identical": all(r.get("identical") for r in rs if r.get("level")),
                     "cutile": rs[0].get("cutile", "1.8.1") if rs else None}
    pairs = collections.Counter(r["status"] for r in recs if r.get("level"))
    table = collections.defaultdict(collections.Counter)
    for f in funcs.values():
        table[f["suite"]][f["outcome"]] += 1
    causes = collections.Counter(f["cause"] for f in funcs.values() if f["outcome"] not in ("VERIFIED",))
    summary = {"functions": len(funcs), "outcomes": dict(collections.Counter(f["outcome"] for f in funcs.values())),
               "cutile_1_9_0": {"functions": sum(f["cutile"] == "1.9.0" for f in funcs.values()),
                                "verified": sum(f["cutile"] == "1.9.0" and f["outcome"] == "VERIFIED" for f in funcs.values())},
               "pairs": dict(pairs), "by_suite": {s: dict(c) for s, c in sorted(table.items())},
               "causes": dict(causes.most_common()), "functions_detail": funcs}
    (TG / "summary.json").write_text(json.dumps(summary, indent=1))
    NAMES = {"ops": "TileGym operators", "liger": "Liger Kernel", "fla": "flash-linear-attention", "unsloth": "Unsloth",
             "flashinfer": "FlashInfer", "transformers": "Model kernels"}
    oc = summary["outcomes"]
    title = "FlashInfer cuTile kernels" if CORPUS == "flashinfer" else "TileGym"
    lines = [f"# {title}: verification summary", "",
             f"Kernel functions: {len(funcs) if CORPUS != 'flashinfer' else len(inv)}. Verified at every optimization level: {oc.get('VERIFIED', 0)}. "
             f"Unknown: {oc.get('UNKNOWN', 0)}. Counterexamples: {oc.get('COUNTEREXAMPLE', 0)}. "
             f"Not reached by the tests: {oc.get('NOT_HARVESTED', 0) if CORPUS != 'flashinfer' else len(inv) - len(sel)}.", "",
             f"Pairs checked (-O1, -O2 and -O3 of one specialization per function): {sum(pairs.values())}, "
             f"of which {pairs.get('VERIFIED', 0)} verified.", ""]
    if CORPUS == "tilegym":
        lines += ["| Origin | Verified | Unknown | Not reached |", "|---|---|---|---|"]
        for s, c in sorted(table.items(), key=lambda x: -sum(x[1].values())):
            lines.append(f"| {NAMES.get(s, s)} | {c.get('VERIFIED', 0)} | {c.get('UNKNOWN', 0)} | {c.get('NOT_HARVESTED', 0)} |")
        lines.append("")
    lines += ["## Why the other functions are not verified", "", "| Cause | Functions |", "|---|---|"] + \
        [f"| {c[0].upper() + c[1:]} | {n} |" for c, n in causes.most_common()]
    (TG / "summary.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
