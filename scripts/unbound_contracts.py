"""Gate 10(a): leave each acceptance contract's integer arguments unbounded wherever `source_safe`
still holds, and justify every argument that stays bounded.

For each kernel of the §8.2 acceptance set, integer arguments are unbounded greedily (all at once,
else one at a time) and kept unbounded while `tiv safe` (`Meta.safe_of_safeTC`) accepts the
contract. For an argument that stays bounded, a counterexample value is searched for: the original
contract with that argument pinned to the value, checked by enumeration (`Meta.safe_of_safeB` is
exact on bounded contracts), is not safe. An argument with no counterexample among the candidates
is a limit of the method, reported as such.

    .venv/bin/python -I scripts/unbound_contracts.py [kernel ...]

Writes experiments/contracts/unbounded/<kernel>.json and experiments/tier_k/pairs/unbounded/summary.json.
"""
import copy, json, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parent.parent
TP = ROOT / "lean/.lake/build/bin/tiv"
OUTC = ROOT / "experiments/contracts/unbounded"
OUTS = ROOT / "experiments/tier_k/pairs/unbounded"
OUTC.mkdir(parents=True, exist_ok=True)
OUTS.mkdir(parents=True, exist_ok=True)


def sources(k):
    if k.startswith("cutile_"):
        n = k[len("cutile_"):]
        return ROOT / f"experiments/contracts/realistic/{n}.json", ROOT / f"experiments/out/realistic/{k}.O0.generic.mlir"
    return ROOT / f"experiments/contracts/corpus/{k}.json", ROOT / f"experiments/out/corpus/{k}.O0.generic.mlir"


def safe(c, mlir):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(c, f)
    try:
        r = subprocess.run([str(TP), "safe", f.name, str(mlir)], capture_output=True, text=True, timeout=3600)
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception as e:
        return {"safe": False, "error": str(e)[:200]}
    finally:
        pathlib.Path(f.name).unlink()


def with_args(c, free, pin=None):
    c = copy.deepcopy(c)
    for a in c["arguments"]:
        if a["kind"] != "integer":
            continue
        if a["index"] in free:
            a.pop("signed_min", None); a.pop("signed_max", None)
        if pin and a["index"] == pin[0]:
            a["signed_min"] = a["signed_max"] = pin[1]
    return c


def candidates(a):
    w = int(a["type"][1:])
    lo, hi = -(2 ** (w - 1)), 2 ** (w - 1) - 1
    vs = [0, 1, -1, 2, -2, hi, lo, hi // 2, lo // 2, 1000, -1000, 65536, a.get("signed_min", 0) - 1, a.get("signed_max", 0) + 1]
    out = []
    for v in vs:
        if lo <= v <= hi and v not in out:
            out.append(v)
    return out


def run(k):
    cp, mlir = sources(k)
    c = json.load(open(cp))
    ints = [a["index"] for a in c["arguments"] if a["kind"] == "integer"]
    rec = {"kernel": k, "integers": ints, "free": [], "bounded": {}}
    free = set()
    if ints and safe(with_args(c, set(ints)), mlir).get("safe"):
        free = set(ints)
    else:
        for i in ints:
            if safe(with_args(c, free | {i}), mlir).get("safe"):
                free.add(i)
    rec["free"] = sorted(free)
    for i in ints:
        if i in free:
            continue
        a = next(x for x in c["arguments"] if x["index"] == i)
        why = None
        for v in candidates(a):
            r = safe(with_args(c, set(), pin=(i, v)), mlir)
            if r.get("safe") is False:
                why = {"counterexample": v}
                break
        rec["bounded"][str(i)] = why or {"method_limit": "safe at every candidate value; the taint check rejects it unbounded"}
    final = with_args(c, free)
    json.dump(final, open(OUTC / f"{k}.json", "w"), indent=1)
    rec["safe"] = safe(final, mlir).get("safe")
    return rec


def kernels():
    rs = ROOT / "experiments/optimizer/evaluation/acceptance/results.jsonl"
    return sorted({json.loads(l)["pair"].rsplit("_O", 1)[0] for l in rs.read_text().splitlines() if l.strip()})


summ = OUTS / "summary.json"
recs = json.load(open(summ)) if summ.exists() else {}
for k in sys.argv[1:] or kernels():
    r = run(k)
    recs[k] = r
    json.dump(recs, open(summ, "w"), indent=1)
    print(k, "free", r["free"], "bounded", r["bounded"], "safe", r["safe"], flush=True)
