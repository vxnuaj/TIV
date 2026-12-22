"""Does tileiras run the same loop-split pass as cuda-tile-optimize?

cuda-tile-optimize splits loops by default (threshold 1); tileiras splits only when the input asks for it
through a `loop_split_threshold` attribute (lib/Dialect/CudaTile/Transforms/LoopSplit.cpp). This job takes
the unoptimized loop-split witness (experiments/out/loopsplit/family1_signed_max_dynamic.O0.generic.mlir),
adds `loop_split_threshold = 1` on the loop, on the if, or on the entry, compiles each variant with tileiras
alone (default -O3, no cuda-tile-optimize), checks that the attribute survives in the bytecode, and runs it
on an L4 with lb=0, ub=4, c=INT32_MAX. The loop computes 6; the miscompiled split stores 4006 (bugs/, bug 1).
Controls: the same kernels with c=1 (both store 2006) and the kernel without the attribute.

Usage:  .venv/bin/modal run scripts/modal/modal_tileiras_split.py
"""
import json
import pathlib

import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
SRC = ROOT / "experiments/out/loopsplit/family1_signed_max_dynamic.O0.generic.mlir"
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .add_local_file(ROOT / "scripts" / "modal" / "tile_runner.cpp", "/work/tile_runner.cpp")
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-tileiras-split", image=image)
BIN = "/vol/v13.5.0/bin"
HINT = "{loop_split_threshold = 1 : i32}"


def variants(text):
    lines = text.splitlines()
    out = {"none": text}
    # the loop op closes on the line `}) : (!cuda_tile.tile<i32>, ... 4 operands) -> !cuda_tile.tile<i32>`
    for name, marker in (("for", "}) : (!cuda_tile.tile<i32>, !cuda_tile.tile<i32>, !cuda_tile.tile<i32>, !cuda_tile.tile<i32>) -> !cuda_tile.tile<i32>"),
                         ("if", "}) : (!cuda_tile.tile<i1>) -> !cuda_tile.tile<i32>")):
        v = [l.replace("}) :", f"}}) {HINT} :", 1) if l.strip() == marker else l for l in lines]
        assert v != lines, name
        out[name] = "\n".join(v)
    entry_close = [i for i, l in enumerate(lines) if l.strip() == "}) : () -> ()"][0]   # the entry op's region end
    v = list(lines)
    v[entry_close] = v[entry_close].replace("}) :", f"}}) {HINT} :", 1)
    out["entry"] = "\n".join(v)
    return out


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=1200)
def run(sources: dict) -> dict:
    import subprocess

    log = []

    def sh(cmd):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True)
        log.append(f"$ {cmd}\nrc={p.returncode}\n{p.stdout}{p.stderr}")
        return p.returncode, p.stdout.strip(), p.stderr.strip()

    sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; tileiras --version | tail -2")
    sh("g++ -O2 /work/tile_runner.cpp -o /work/tile_runner -I/usr/local/cuda/include "
       "-L/usr/local/cuda/lib64 -L/usr/local/cuda/lib64/stubs -lcuda")
    rows = []
    for name, text in sources.items():
        src, bc, cubin = f"/work/{name}.mlir", f"/work/{name}.tilebc", f"/work/{name}.cubin"
        pathlib.Path(src).write_text(text)
        rc, _, err = sh(f"{BIN}/cuda-tile-translate {src} --mlir-to-cudatilebc --no-implicit-module -o {bc}")
        row = {"variant": name, "translate": "ok" if rc == 0 else err[-300:]}
        _, back, _ = sh(f"{BIN}/cuda-tile-translate {bc} --cudatilebc-to-mlir --no-implicit-module")
        row["hint_in_bytecode"] = "loop_split_threshold" in back
        rc, _, err = sh(f"tileiras --gpu-name sm_89 {bc} -o {cubin}")
        row["tileiras"] = "ok" if rc == 0 else err[-300:]
        for c in ("2147483647", "1"):
            rc, out, err = sh(f"/work/tile_runner {cubin} kernel 1 out i32:0 i32:4 i32:{c}")
            row[f"c={c}"] = out if rc == 0 else f"ERROR {err[-200:]}"
        rows.append(row)
    return {"rows": rows, "log": "\n".join(log)}


@app.local_entrypoint()
def main():
    r = run.remote(variants(SRC.read_text()))
    out = ROOT / "experiments" / "out" / "tileiras_split"
    out.mkdir(parents=True, exist_ok=True)
    (out / "log.txt").write_text(r["log"])
    (out / "results.json").write_text(json.dumps(r["rows"], indent=2))
    print(json.dumps(r["rows"], indent=2))
