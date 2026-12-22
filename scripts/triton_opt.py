"""B.1: TIV on Triton kernels compiled through NVIDIA's Triton-to-Tile IR backend.

For each kernel harvested by scripts/modal/modal_triton_tileir.py (experiments/out/triton_tileir/) and its
contract (experiments/contracts/triton/), validates cuda-tile-optimize's -O1, -O2 and -O3 output
against the -O0 output with `tiv verify` (one job at a time).

Usage:  .venv/bin/python -I scripts/triton_opt.py [--fresh]   (without --fresh, pairs with a verdict are kept)
Writes experiments/triton/optimizer/<kernel>_O<N>/ (reports) and experiments/triton/optimizer/summary.json.
"""
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "experiments" / "out" / "triton_tileir"
CON = ROOT / "experiments" / "contracts" / "triton"
OUT = ROOT / "experiments" / "triton" / "optimizer"


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = {}
    for c in sorted(CON.glob("*.json")):
        k = c.stem
        for lvl in (1, 2, 3):
            d = OUT / f"{k}_O{lvl}"
            t0 = time.time()
            if (d / "verdict.json").exists() and "--fresh" not in sys.argv:
                v = json.loads((d / "verdict.json").read_text())
                rows[f"{k}_O{lvl}"] = {"status": v.get("status"), "kind": v.get("kind"), "reason": (v.get("reason") or "")[:300],
                                       "tier": v.get("tier"), "strict_ub": v.get("strict_ub"), "reused": True}
                print(k, lvl, v.get("status"), "(already done)", flush=True)
                continue
            p = subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "tiv_cli.py"), "verify",
                                "--before", str(SRC / f"{k}.O0.generic.mlir"), "--after", str(SRC / f"{k}.O{lvl}.generic.mlir"),
                                "--contract", str(c), "--out", str(d)], capture_output=True, text=True, cwd=ROOT)
            v = json.loads((d / "verdict.json").read_text()) if (d / "verdict.json").exists() else {}
            rows[f"{k}_O{lvl}"] = {"status": v.get("status"), "kind": v.get("kind"), "reason": (v.get("reason") or "")[:300],
                                   "tier": v.get("tier"), "strict_ub": v.get("strict_ub"),
                                   "identical": (SRC / f"{k}.O0.generic.mlir").read_text() == (SRC / f"{k}.O{lvl}.generic.mlir").read_text(),
                                   "seconds": round(time.time() - t0), "rc": p.returncode}
            print(k, lvl, rows[f"{k}_O{lvl}"]["status"], rows[f"{k}_O{lvl}"]["reason"][:120], rows[f"{k}_O{lvl}"]["seconds"], "s", flush=True)
    (OUT / "summary.json").write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
