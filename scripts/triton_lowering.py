"""Validate NVIDIA's Triton-to-Tile IR lowering on real Triton kernels.

For each kernel harvested by scripts/modal/modal_triton_real.py (TTIR and NVIDIA's lowered Tile IR):
  1. scripts/ttir_ref.py lowers the TTIR independently (the reference: TIV's meaning of it);
  2. `optimization_hints` attributes are removed from both programs (the semantics never reads
     them; they only steer GPU code generation);
  3. `tiv verify --before REFERENCE --after NVIDIA` certifies that NVIDIA's lowering refines
     the reference on the kernel's contract, and the report's `source_safe` says whether the
     reference is race-free on every admitted launch (so Triton's program order cannot change it).

Usage:  .venv/bin/python -I scripts/triton_lowering.py [kernel ...]
Writes experiments/triton/lowering/lower/<kernel>/ and experiments/triton/lowering/summary.json.
"""
import json
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "experiments" / "out" / "triton_real"
CON = ROOT / "experiments" / "contracts" / "triton_lowering"
OUT = ROOT / "experiments" / "triton" / "lowering"

HINTS = re.compile(r",?\s*optimization_hints = #cuda_tile\.optimization_hints<(?:[^<>]|<[^<>]*>)*>")


def strip_hints(text):
    return HINTS.sub("", text).replace("<{}>", "")


def main():
    names = sys.argv[1:] or sorted(c.stem for c in CON.glob("*.json"))
    (OUT / "norm").mkdir(parents=True, exist_ok=True)
    summary_path = OUT / "summary.json"
    rows = json.loads(summary_path.read_text()) if summary_path.exists() else {}
    for k in names:
        t0 = time.time()
        ref = OUT / "ref" / f"{k}.ref.generic.mlir"
        p = subprocess.run([sys.executable, str(ROOT / "scripts" / "ttir_ref.py"), str(SRC / f"{k}.ttir"), str(ref)],
                           capture_output=True, text=True)
        if p.returncode != 0:
            rows[k] = {"status": "UNSUPPORTED", "reason": p.stdout.strip()[-300:]}
            print(k, rows[k], flush=True)
            continue
        before, after = OUT / "norm" / f"{k}.ref.mlir", OUT / "norm" / f"{k}.nvidia.mlir"
        before.write_text(strip_hints(ref.read_text()))
        after.write_text(strip_hints((SRC / f"{k}.O0.generic.mlir").read_text()))
        d = OUT / "lower" / k
        subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / "tiv_cli.py"), "verify", "--before", str(before),
                        "--after", str(after), "--contract", str(CON / f"{k}.json"), "--out", str(d)],
                       capture_output=True, text=True, cwd=ROOT)
        v = json.loads((d / "verdict.json").read_text()) if (d / "verdict.json").exists() else {}
        rows[k] = {"status": v.get("status"), "kind": v.get("kind"), "reason": (v.get("reason") or "")[:300],
                   "tier": v.get("tier"), "source_safe": v.get("source_safe"), "seconds": round(time.time() - t0)}
        print(k, rows[k], flush=True)
        summary_path.write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
