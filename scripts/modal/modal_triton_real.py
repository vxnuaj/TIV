"""Real Triton kernels (tutorials, Liger-Kernel) through NVIDIA's Triton-to-Tile IR backend.

Like scripts/modal/modal_triton_tileir.py, but runs experiments/triton/kernels/real_kernels.py under the PTX and
the Tile IR backends, and also collects each kernel's TTIR (`.ttir`), the input of NVIDIA's
TritonToCudaTile lowering.

Compiles experiments/triton/kernels/kernels.py with the triton_tileir 3.7.1 wheel (Tile IR 13.4) and
ENABLE_TILE=1 on an L4, collects every .tileir bytecode file from the Triton cache, converts each
to MLIR text with the pinned 13.5 cuda-tile-translate (3.7.1 caches text already), and runs cuda-tile-optimize at -O0..-O3 with
generic-form printing (as scripts/modal/modal_optimize.py does for the cuTile corpus).

Usage:  .venv/bin/modal run scripts/modal/modal_triton_real.py
Writes experiments/out/triton_real/<kernel>_<hash>.O<N>[.generic].mlir and log.txt.
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
WHEEL = ("https://github.com/triton-lang/Triton-to-tile-IR/releases/download/v3.7.1-tileir-13.4.0/"
         "triton_tileir-3.7.1%2Btileir13.4.0-cp312-cp312-linux_x86_64.whl")
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("wget")
    .pip_install("torch", "numpy", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install("packaging").pip_install("liger-kernel", extra_options="--no-deps")
    .run_commands(f"wget -q -O /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl '{WHEEL}'",
                  "pip install --no-cache-dir --no-deps --target /opt/triton_tileir /tmp/triton_tileir-3.7.1+tileir13.4.0-cp312-cp312-linux_x86_64.whl")
    .add_local_file(ROOT / "experiments" / "triton" / "kernels" / "real_kernels.py", "/work/real_kernels.py")
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-triton-real", image=image)
BIN = "/vol/v13.5.0/bin"


@app.function(gpu="L4", volumes={"/vol": vol}, timeout=3600)
def run() -> dict:
    import glob, os, subprocess
    log, files = [], {}

    def sh(cmd, timeout=900):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        log.append(f"$ {cmd}\nrc={p.returncode}\n{p.stdout[-1500:]}{p.stderr[-3000:]}")
        return p.returncode, p.stdout, p.stderr

    sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader")
    sh(f"{BIN}/cuda-tile-optimize --version")
    sh("cd /work && TRITON_CACHE_DIR=/tmp/tc_ptx python real_kernels.py /work/out_ptx", timeout=2400)
    sh("cd /work && PYTHONPATH=/opt/triton_tileir ENABLE_TILE=1 TRITON_CACHE_DIR=/tmp/tc python real_kernels.py /work/out_tileir",
       timeout=2400)
    for b in ("ptx", "tileir"):
        try:
            files[f"results_{b}.json"] = open(f"/work/out_{b}/results.json").read()
        except OSError:
            pass
    for tt in sorted(glob.glob("/tmp/tc/**/*.ttir", recursive=True)):
        files[f"{pathlib.Path(tt).stem}_{pathlib.Path(tt).parent.name[:8]}.ttir"] = open(tt).read()
    # TTIR in MLIR's generic form, for TIV's parser: through Triton's own MLIR bindings.
    probe = r"""
import glob, pathlib, sys
from triton._C.libtriton import ir
ctx = ir.context(); ir.load_dialects(ctx)
names = [n for n in dir(ir.module) if not n.startswith('__')]
print('module methods:', names)
for tt in sorted(glob.glob('/tmp/tc/**/*.ttir', recursive=True)):
    m = ir.parse_mlir_module(tt, ctx)
    out = None
    for meth in ('str_generic', 'generic_str'):
        if hasattr(m, meth):
            out = getattr(m, meth)(); break
    if out is None and hasattr(m, 'str'):
        try:
            out = m.str(generic=True)
        except TypeError:
            out = None
    name = f"{pathlib.Path(tt).stem}_{pathlib.Path(tt).parent.name[:8]}"
    if out:
        open(f'/tmp/{name}.ttir.generic.mlir', 'w').write(out)
    print(name, 'generic' if out else 'no generic printer')
"""
    open("/tmp/probe.py", "w").write(probe)
    rc, so, se = sh("PYTHONPATH=/opt/triton_tileir python /tmp/probe.py")
    files["ttir_probe.txt"] = so + se
    for g in glob.glob("/tmp/*.ttir.generic.mlir"):
        files[pathlib.Path(g).name] = open(g).read()
    files["cache_listing.txt"] = subprocess.run("find /tmp/tc -type f | sed 's|/tmp/tc/||'", shell=True,
                                                capture_output=True, text=True).stdout
    for bc in sorted(glob.glob("/tmp/tc/**/*.tileir", recursive=True)):
        name = f"{pathlib.Path(bc).stem}_{pathlib.Path(bc).parent.name[:8]}"
        # triton_tileir 3.7.1 caches MLIR text under the .tileir name; bytecode is converted.
        if open(bc, "rb").read(1) == b"\x7f":
            rc, _, err = sh(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir {bc} -o /tmp/{name}.mlir")
            if rc != 0:
                files[f"{name}.translate_error.txt"] = err
                continue
        else:
            sh(f"cp {bc} /tmp/{name}.mlir")
        files[f"{name}.mlir"] = open(f"/tmp/{name}.mlir").read()
        for lvl in range(4):
            rc, _, err = sh(f"{BIN}/cuda-tile-optimize --opt-level={lvl} /tmp/{name}.mlir -o /tmp/o.mlir")
            if rc != 0:
                files[f"{name}.O{lvl}.error.txt"] = err
                continue
            files[f"{name}.O{lvl}.mlir"] = open("/tmp/o.mlir").read()
            rc, gen, err = sh(f"{BIN}/cuda-tile-opt --mlir-print-op-generic /tmp/o.mlir")
            files[f"{name}.O{lvl}.generic.mlir"] = gen if rc == 0 else f"// rc={rc}\n// {err}"
    return {"log": "\n".join(log), "files": files}


@app.local_entrypoint()
def main():
    r = run.remote()
    d = ROOT / "experiments" / "out" / "triton_real"
    d.mkdir(parents=True, exist_ok=True)
    for k, v in r["files"].items():
        (d / k).write_text(v)
    (d / "log.txt").write_text(r["log"])
    print(r["log"][-4000:])
    print(sorted(r["files"]))
