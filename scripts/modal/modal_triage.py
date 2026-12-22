"""Triage helper: run cuda-tile-opt / cuda-tile-optimize on a file under gdb to get a symbolized backtrace.

Usage:  .venv/bin/modal run scripts/modal/modal_triage.py --path experiments/fuzz/triage/crash_fuzz20.mlir --passes "canonicalize,cse,cuda-tile-licm,loop-split{split-threshold=1}"
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
vol = modal.Volume.from_name("tiv-cuda-tile")
image = modal.Image.debian_slim(python_version="3.12").apt_install("gdb", "binutils")
app = modal.App("tiv-triage", image=image)
BIN = "/vol/v13.5.0/bin"


@app.function(volumes={"/vol": vol}, timeout=900)
def triage(text: str, passes: str) -> str:
    import subprocess
    open("/tmp/in.mlir", "w").write(text)
    pipe = f"--pass-pipeline='builtin.module(cuda_tile.module(cuda_tile.entry({passes})))'"
    pre = f"--pass-pipeline='builtin.module(cuda_tile.module(cuda_tile.entry(canonicalize,cse,cuda-tile-licm)))'"
    cmds = [
        f"{BIN}/cuda-tile-opt /tmp/in.mlir {pre} -o /tmp/s3.mlir; echo S3_rc=$?; cat /tmp/s3.mlir",
        f"{BIN}/cuda-tile-opt /tmp/s3.mlir --pass-pipeline='builtin.module(cuda_tile.module(cuda_tile.entry(loop-split{{split-threshold=1}})))' --verify-each=false --mlir-print-op-generic 2>&1 | head -120; echo split_noverify_rc=$?",
        f"{BIN}/cuda-tile-opt /tmp/in.mlir {pipe} > /dev/null; echo rc=$?",
        f"{BIN}/cuda-tile-optimize --opt-level=3 /tmp/in.mlir -o /tmp/o3.mlir; echo optimize_O3_rc=$?",
        f"gdb -batch -ex run -ex 'bt 30' --args {BIN}/cuda-tile-optimize --opt-level=3 /tmp/in.mlir -o /tmp/g.mlir 2>&1 | tail -45",
    ]
    out = []
    for c in cmds:
        p = subprocess.run(c, shell=True, capture_output=True, text=True)
        out.append(f"$ {c}\n{p.stdout[-6000:]}{p.stderr[-3000:]}")
    return "\n".join(out)


@app.local_entrypoint()
def main(path: str, passes: str):
    print(triage.remote(pathlib.Path(path).read_text(), passes))
