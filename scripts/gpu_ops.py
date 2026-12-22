"""GPU validation of the operations added before the acceptance run (shli, shri, extract, insert,
cat). Kernels: experiments/optimizer/evaluation/gpu_ops/*.mlir.

    .venv/bin/python -I scripts/gpu_ops.py convert   # Modal CPU: generic forms, then Lean runs
    .venv/bin/python -I scripts/gpu_ops.py gpu       # Modal L4: tileiras execution (ask first)

`convert` writes <name>.generic.mlir and the Lean semantics' final memory to lean.json. `gpu` runs the
kernels on an L4 through tileiras -O0 and compares B with the Lean result. For shifts_oversized the
Lean model gives poison (a store of poison is UB), so the GPU values are recorded as evidence for
MD-4 rather than compared.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIR = ROOT / "experiments" / "optimizer" / "evaluation" / "gpu_ops"
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
A_VALS = [7, -9, 123456, -1, 2147483647, -2147483648, 0x0F0F0F0F, 3]
B_LEN = 24


def launch_json():
    return {"grid": 1, "allocations": [
        {"elem": "i32", "values": [v % 2**32 for v in A_VALS], "writable": False},
        {"elem": "i32", "values": [0] * B_LEN, "writable": True}],
        "args": [{"ptr": [0, 0]}, {"ptr": [1, 0]}, {"int": 0}]}


def spec():
    return ("grid 1\nbuf i32 8 " + " ".join(str(v) for v in A_VALS) +
            f"\nbuf i32 {B_LEN} " + " ".join(["0"] * B_LEN) + "\nint i32 0\n")


def convert():
    import modal
    sys.path.insert(0, str(ROOT))
    from infra.modal_fuzz import app, optimize_batch
    items = [(p.stem, p.read_text()) for p in sorted(DIR.glob("*.mlir")) if not p.name.endswith(".generic.mlir")]
    with app.run():
        res = optimize_batch.remote(items)
    lean = {}
    lj = DIR / "launch.json"
    lj.write_text(json.dumps(launch_json()))
    for r in res:
        if r.get("S0") is None:
            print("does not parse:", r["name"], (r.get("S0_err") or "")[:600]); continue
        g = DIR / f"{r['name']}.generic.mlir"
        g.write_text(r["S0"])
        out = subprocess.run([str(EXE), "run", str(g), "--launch", str(lj)], capture_output=True, text=True).stdout
        j = json.loads(out.strip().splitlines()[-1])
        lean[r["name"]] = {"status": j["status"], "reason": j["reason"],
                           "B": [v - 2**32 if v >= 2**31 else v for v in j["memory"][1]] if j["memory"] else None}
        print(r["name"], lean[r["name"]])
    (DIR / "lean.json").write_text(json.dumps(lean, indent=1))


def gpu():
    import modal
    sys.path.insert(0, str(ROOT))
    from infra.modal_fuzz import app, gpu_batch
    lean = json.loads((DIR / "lean.json").read_text())
    items = []
    for p in sorted(DIR.glob("*.mlir")):
        if p.name.endswith(".generic.mlir"):
            continue
        items.append({"name": p.stem, "O0": p.read_text(), "O3": p.read_text(), "spec": spec(), "configs": [(0, 0)]})
    with app.run():
        g = gpu_batch.remote(items)
    out = {"meta": g.get("meta"), "results": {}}
    for row in g.get("results", []):
        v = row.get("ir0_t0", "")
        gpu_b = [int(x) for x in v.splitlines()[1].split()] if not v.startswith(("COMPILE", "RUN")) else v[:300]
        gpu_b = [x - 2**32 if isinstance(x, int) and x >= 2**31 else x for x in gpu_b] if isinstance(gpu_b, list) else gpu_b
        name = row["name"]
        l = lean.get(name, {})
        agree = None if name == "shifts_oversized" else (l.get("status") == "ok" and l.get("B") == gpu_b)
        out["results"][name] = {"gpu": gpu_b, "lean": l, "agree": agree}
        print(name, "agree" if agree else ("evidence" if agree is None else "DIFFER"), "| gpu:", gpu_b, "| lean:", l.get("B"), l.get("reason"))
    (DIR / "gpu.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    {"convert": convert, "gpu": gpu}[sys.argv[1]]()
