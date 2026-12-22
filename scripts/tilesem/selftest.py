"""Self-test: the new semantics must reproduce every result already established.

1. Loop-split witnesses: evaluator values must equal the values recorded on an NVIDIA L4.
2. Scalar corpus kernels: must agree with scripts/mini_eval.py on the same inputs.
Usage:  .venv/bin/python -I scripts/tilesem/selftest.py
"""
import pathlib, random, re, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from tilesem.interp import run_kernel, Launch

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = ROOT / "experiments" / "out"
fails = 0

GPU = [  # (file stem, ints, O0 value, O3 value) from the L4 GPU runs
    ("loopsplit/family1_signed_max_dynamic", [0, 4, 2147483647], 6, 4006),
    ("loopsplit/family1_signed_max_dynamic", [0, 4, 1], 2006, 2006),
    ("loopsplit/family2_unsigned_dynamic", [3, 27, 2], 48, 1056),
    ("loopsplit/family2_unsigned_dynamic", [3, 27, 15], 2036, 2036),
    ("corpus/split_le_step3", [2147483647], 10155, 155),
    ("corpus/split_le_step3", [10], 3155, 3155),
    ("corpus/split_unsigned_step2", [-1], 16240, 240),
    ("corpus/split_unsigned_step2", [10], 5240, 5240),
]
for stem, ints, v0, v3 in GPU:
    for lvl, want in ((0, v0), (3, v3)):
        text = (OUT / f"{stem}.O{lvl}.generic.mlir").read_text()
        st, mem = run_kernel(text, Launch([("ptr", 0, 0)] + [("int", i) for i in ints], [("i32", [0], True)]))
        ok = st == "ok" and mem[0][0] == want
        fails += not ok
        print(("PASS" if ok else "FAIL"), stem, ints, f"O{lvl}", st, mem[0][0], "gpu", want)

rng = random.Random(1)
checked = 0
for f in sorted((OUT / "corpus").glob("*.O0.mlir")):
    stem = f.name[:-len(".O0.mlir")]
    head = re.search(r"entry @\w+\(([^)]*)\)", f.read_text()).group(1)
    params = re.findall(r"%\w+: (?:!cuda_tile\.)?tile<([^,)]*?)>?(?=,|$)", head)
    if not params or "ptr" not in params[0] or any("ptr" in p for p in params[1:]):
        continue
    ints = [rng.choice([0, 1, 2, 3, 7, -1, 100]) for _ in params[1:]]
    for lvl in range(4):
        custom = OUT / "corpus" / f"{stem}.O{lvl}.mlir"
        p = subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "mini_eval.py"), str(custom)] + [str(i) for i in ints],
                           capture_output=True, text=True)
        if p.returncode:
            continue
        mm = re.search(r"stored: \[(-?\d+)", p.stdout)
        if not mm:
            continue
        ref = int(mm.group(1))
        text = (OUT / "corpus" / f"{stem}.O{lvl}.generic.mlir").read_text()
        st, mem = run_kernel(text, Launch([("ptr", 0, 0)] + [("int", i) for i in ints], [("i32" if "i8" not in params[0] else "i8", [0], True)]))
        ok = st == "ok" and mem[0][0] == ref
        checked += 1
        fails += not ok
        if not ok:
            print("FAIL", stem, f"O{lvl}", ints, st, mem[0][0], "mini_eval", ref)
print(f"corpus cross-checks: {checked}, failures total: {fails}")
sys.exit(1 if fails else 0)
