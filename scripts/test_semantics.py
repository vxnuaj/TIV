"""Test suite. Run after `lake -d lean build` and scripts/semantics_prepare.py:
    .venv/bin/python -I scripts/test_semantics.py

Checks the Lean semantics (`tiv run`, canonical oracle) against
 1. the reference semantics scripts/tilesem on every corpus kernel at O0..O3 (4 launches each),
 2. scripts/tilesem on fuzz programs (S0 and -O3, 3 launches each),
 3. scripts/tilesem on the realistic cuTile kernels with a synthetic launch (smoke; status and memory),
 4. the hand-derived litmus expectations (experiments/memory_model/litmus/expected.json),
 5. GPU results (experiments/out/semantics_gpu.json) for defined litmus tests and fuzz programs,
 6. the modeling-decision list (18 entries, MD-1..MD-18).
A Lean run that completes but whose trace has a race is classified "ub" (MD-17).
"""
import json
import pathlib
import random
import re
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from tilesem.interp import run_kernel, Launch                 # noqa: E402
from fuzz.gen import Gen, launch_for                            # noqa: E402

EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
OUT = ROOT / "experiments" / "out"
WIDTH = {"i1": 1, "i8": 8, "i16": 16, "i32": 32, "i64": 64, "f16": 16, "bf16": 16, "f32": 32, "tf32": 32, "f64": 64}
fails, report = [], {}


def lean_run(path, launch):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(launch, f)
    p = subprocess.run([str(EXE), "run", str(path), "--launch", f.name], capture_output=True, text=True)
    r = json.loads(p.stdout.strip().splitlines()[-1])
    cls = "ub" if r["status"] == "ok" and r["race"] is not None else r["status"]
    return cls, r


def to_bits(elem, v):
    if elem.startswith("i"):
        return int(v) % (1 << WIDTH[elem])
    if elem in ("f32", "tf32"):
        return struct.unpack("<I", struct.pack("<f", v))[0]
    if elem == "f64":
        return struct.unpack("<Q", struct.pack("<d", v))[0]
    if elem == "f16":
        return struct.unpack("<H", struct.pack("<e", v))[0]
    # bf16: round to nearest even exactly as scripts/tilesem and the Lean execModel do
    from tilesem.interp import round_float
    import numpy as np
    return int(round_float(np.array([v], dtype=np.float64), "bf16").view(np.uint32)[0]) >> 16


def tilesem_run(text, launch):
    la = Launch([("ptr", a["ptr"][0], a["ptr"][1]) if "ptr" in a else ("int", a["int"]) for a in launch["args"]],
                [(a["elem"], a["values_tilesem"], a["writable"]) for a in launch["allocations"]], (launch["grid"], 1, 1))
    try:
        st, mem = run_kernel(text, la)
    except Exception as e:
        return "error", f"{type(e).__name__}: {e}", None
    cls = st.split(":")[0]
    if cls != "ok":
        return cls, st, None
    return "ok", st, [[to_bits(a["elem"], v) for v in m] for a, m in zip(launch["allocations"], mem)]


def params_of(text):
    head = re.search(r'"cuda_tile\.entry"\(\) <\{function_type = \((.*?)\) -> \(\)', text).group(1)
    return re.findall(r"!cuda_tile\.tile<(ptr<(\w+)>|(\w+))>", head)


def synth_launch(text, rng, nelem=64, int_value=None):
    allocs, args = [], []
    for full, pointee, scal in params_of(text):
        if pointee:
            w = WIDTH[pointee]
            if pointee.startswith("i"):
                vals = [rng.choice([0, 1, -1, 2, 7, 100, (1 << (w - 1)) - 1, -(1 << (w - 1))]) for _ in range(nelem)]
                allocs.append({"elem": pointee, "values": [v % (1 << w) for v in vals], "values_tilesem": vals, "writable": True})
            else:
                vals = [round(rng.uniform(-2, 2), 3) for _ in range(nelem)]
                allocs.append({"elem": pointee, "values": [to_bits(pointee, v) for v in vals], "values_tilesem": vals, "writable": True})
            args.append({"ptr": [len(allocs) - 1, 0]})
        elif not scal.startswith("i"):
            v = 0.5
            args.append({"int": to_bits(scal, v), "int_signed": v})
        else:
            w = WIDTH[scal]
            v = int_value if int_value is not None else rng.choice([0, 1, 2, 3, 7, -1, 100, (1 << (w - 1)) - 1, -(1 << (w - 1))])
            args.append({"int": v % (1 << w), "int_signed": v})
    for a in args:
        if "int" in a:
            a_t = a.pop("int_signed")
            a["int_tilesem"] = a_t
    return {"grid": 1, "allocations": allocs, "args": args}


def for_lean(launch):
    return {"grid": launch["grid"], "allocations": [{k: v for k, v in a.items() if k != "values_tilesem"} for a in launch["allocations"]],
            "args": [{"ptr": a["ptr"]} if "ptr" in a else {"int": a["int"]} for a in launch["args"]]}


def for_tilesem(launch):
    out = dict(launch)
    out["args"] = [{"ptr": a["ptr"]} if "ptr" in a else {"int": a.get("int_tilesem", a["int"])} for a in launch["args"]]
    return out


def compare(name, path, launch, counts, tolerate_unsupported=False):
    text = pathlib.Path(path).read_text()
    lc, lr = lean_run(path, for_lean(launch))
    tc, tdetail, tmem = tilesem_run(text, for_tilesem(launch))
    if tolerate_unsupported and ("unsupported" in (lc, tc)):
        counts["unsupported"] = counts.get("unsupported", 0) + 1
        return
    if lc != tc:
        fails.append(f"{name}: status lean={lc} ({lr.get('reason') or lr.get('race')}) tilesem={tc} ({tdetail})")
        counts["mismatch"] = counts.get("mismatch", 0) + 1
        return
    if lc == "ok" and lr["memory"] != tmem:
        fails.append(f"{name}: memory differs")
        counts["mismatch"] = counts.get("mismatch", 0) + 1
        return
    counts[lc] = counts.get(lc, 0) + 1


rng = random.Random(7)

# 1. corpus
c = {}
for f in sorted((OUT / "loopsplit").glob("*.generic.mlir")) + sorted((OUT / "corpus").glob("*.generic.mlir")):
    for k in range(4):
        compare(f"corpus {f.name} k{k}", f, synth_launch(f.read_text(), rng), c)
report["corpus"] = c
print("1 corpus vs tilesem:", c)

# 2. fuzz
c = {}
FZ = ROOT / "experiments" / "fuzz" / "p2"
for s in range(150):
    for stage in ("S0", "O3"):
        f = FZ / f"fuzz{s}.{stage}.generic.mlir"
        if not f.exists() or not f.read_text().strip():
            continue
        for k in range(3):
            L = launch_for(s * 10 + k, Gen(s).program().grid)
            launch = {"grid": L["grid"],
                      "allocations": [{"elem": "i32", "values": [v % 2**32 for v in L["A"]], "values_tilesem": L["A"], "writable": False},
                                      {"elem": "i32", "values": [v % 2**32 for v in L["B"]], "values_tilesem": L["B"], "writable": True}],
                      "args": [{"ptr": [0, 0]}, {"ptr": [1, 0]}] + [{"int": v % 2**32, "int_tilesem": v} for v in L["scalars"]]}
            compare(f"fuzz{s} {stage} k{k}", f, launch, c)
report["fuzz"] = c
print("2 fuzz vs tilesem:", c)

# 3. realistic smoke
c = {}
for f in sorted((OUT / "realistic").glob("*.O0.generic.mlir")) + sorted((OUT / "realistic").glob("*.O3.generic.mlir")):
    compare(f"realistic {f.name}", f, synth_launch(f.read_text(), random.Random(1), nelem=4096, int_value=16), c, tolerate_unsupported=True)
report["realistic"] = c
print("3 realistic vs tilesem (smoke):", c)

# 4. litmus
c = {"pass": 0}
LIT = ROOT / "experiments" / "memory_model" / "litmus"
exp = json.loads((LIT / "expected.json").read_text())
lean_lit = {}
for n, e in exp.items():
    f = LIT / "generic" / f"{n}.generic.mlir"
    launch = {"grid": e["grid"],
              "allocations": [{"elem": "i32", "values": [10 + i for i in range(16)], "writable": False},
                              {"elem": "i32", "values": [99] * 16, "writable": True}],
              "args": [{"ptr": [0, 0]}, {"ptr": [1, 0]}, {"int": 7}]}
    lc, lr = lean_run(f, launch)
    lean_lit[n] = lr
    ok = lc == e["status"] and (e["B"] is None or lr["memory"][1] == e["B"])
    if ok:
        c["pass"] += 1
    else:
        fails.append(f"litmus {n}: expected {e['status']} {e['B']}, got {lc} {lr.get('memory', [None, None])[1]} race={lr.get('race')} reason={lr.get('reason')}")
report["litmus"] = c
print(f"4 litmus: {c['pass']}/{len(exp)} match the hand-derived expectations")

# 5. GPU
c = {"litmus_agree": 0, "fuzz_ir0_agree": 0, "fuzz_ir3_agree": 0}
g = json.loads((OUT / "semantics_gpu.json").read_text())
for row in g.get("results", []):
    name = row["name"]
    if name in exp:
        gpu_b = [int(x) % 2**32 for x in row["ir0_t0"].splitlines()[1].split()]
        lean_b = lean_lit[name]["memory"][1]
        if gpu_b == lean_b == exp[name]["B"]:
            c["litmus_agree"] += 1
        else:
            fails.append(f"gpu litmus {name}: gpu={gpu_b} lean={lean_b}")
    else:
        s = int(name[4:])
        L = launch_for(s * 10 + 0, Gen(s).program().grid)
        launch = {"grid": L["grid"], "allocations": [{"elem": "i32", "values": [v % 2**32 for v in L["A"]], "writable": False},
                                                    {"elem": "i32", "values": [v % 2**32 for v in L["B"]], "writable": True}],
                  "args": [{"ptr": [0, 0]}, {"ptr": [1, 0]}] + [{"int": v % 2**32} for v in L["scalars"]]}
        for stage, cfg, key in (("S0", "ir0_t0", "fuzz_ir0_agree"), ("O3", "ir3_t3", "fuzz_ir3_agree")):
            lc, lr = lean_run(FZ / f"fuzz{s}.{stage}.generic.mlir", launch)
            v = row.get(cfg, "")
            if v.startswith(("COMPILE", "RUN")) or lc != "ok":
                fails.append(f"gpu fuzz{s} {cfg}: lean={lc} gpu={v[:120]}")
                continue
            gpu_b = [int(x) % 2**32 for x in v.splitlines()[1].split()]
            if gpu_b == lr["memory"][1]:
                c[key] += 1
            else:
                fails.append(f"gpu fuzz{s} {cfg}: lean and GPU differ")
report["gpu"] = c
print("5 GPU:", c, "| rows:", len(g.get("results", [])))

# 6. decisions
d = json.loads(subprocess.run([str(EXE), "decisions"], capture_output=True, text=True).stdout)
ids = [x["id"] for x in d]
# contiguous MD-1 .. MD-N, with N as stated in lean/TIV/Decisions.lean ("MD-1 to MD-N")
import re as _re
_n = int(_re.search(r"MD-1 to MD-(\d+)", (ROOT / "TIV" / "Decisions.lean").read_text()).group(1))
if ids != [f"MD-{i}" for i in range(1, _n + 1)]:
    fails.append(f"decisions list: {ids}")
print("6 decisions:", len(ids))

(OUT / "semantics_report.json").write_text(json.dumps({"report": report, "failures": fails}, indent=1))
if fails:
    print(f"\n{len(fails)} FAILURES")
    for f in fails[:40]:
        print(" ", f[:300])
    sys.exit(1)
print("\nALL SEMANTICS TESTS PASSED")
