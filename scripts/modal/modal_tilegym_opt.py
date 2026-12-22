"""Cuda-tile-optimize -O0..-O3 on every harvested TileGym kernel, from its bytecode.

cuTile hands bytecode to the toolchain, and cuda-tile-optimize reads bytecode, so the optimizer runs
on the harvested .tileirbc and emits bytecode (--emit-bytecode). Each result is printed in MLIR's
generic form by cuda-tile-translate (what TIV imports) and in the custom form (for reading).
The textual custom form is not used as an input: in v13.5.0 it does not round-trip for
`load_ptr_tko` with padding and no mask. Round trip here: the generic text is translated
back to bytecode and printed again, and the two generic texts must be identical.

Writes experiments/out/tilegym/<name>.O<N>.{mlir,generic.mlir,stderr.txt,roundtrip.txt}.

Usage:  .venv/bin/modal run scripts/modal/modal_tilegym_opt.py
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
image = modal.Image.debian_slim(python_version="3.12").apt_install("libstdc++6")
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-tilegym-opt", image=image)
BIN = "/vol/v13.5.0/bin"


@app.function(volumes={"/vol": vol}, cpu=1, timeout=900, max_containers=20)
def opt_one(item) -> dict:
    import os
    import subprocess
    import tempfile
    name, raw = item
    d = tempfile.mkdtemp()
    src = os.path.join(d, "k.tileirbc")
    open(src, "wb").write(raw)

    def run(cmd):
        try:
            p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=300)
            return p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired:
            return -9, "", "timeout after 300 s"

    res = {}
    for lvl in range(4):
        o, g, b2 = (os.path.join(d, x) for x in ("o.tileirbc", "g.mlir", "b2.tileirbc"))
        rc, out, err = run(f"{BIN}/cuda-tile-optimize --opt-level={lvl} --emit-bytecode {src} -o {o}")
        res[f"{name}.O{lvl}.stderr.txt"] = f"rc={rc}\n{out}{err}"
        if rc != 0:
            continue
        rc1, custom, e1 = run(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir {o}")
        res[f"{name}.O{lvl}.mlir"] = custom if rc1 == 0 else f"// rc={rc1}\n// {e1}"
        rc2, gen, e2 = run(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir --mlir-print-op-generic {o}")
        res[f"{name}.O{lvl}.generic.mlir"] = gen if rc2 == 0 else f"// rc={rc2}\n// {e2}"
        open(g, "w").write(gen)
        rc3, _, _ = run(f"{BIN}/cuda-tile-translate --mlir-to-cudatilebc {g} -o {b2}")
        rc4, gen2, _ = run(f"{BIN}/cuda-tile-translate --cudatilebc-to-mlir --mlir-print-op-generic {b2}")
        ok = rc2 == 0 and rc3 == 0 and rc4 == 0 and gen == gen2
        res[f"{name}.O{lvl}.roundtrip.txt"] = "OK\n" if ok else f"FAIL rc={rc2},{rc3},{rc4}\n"
    return res


@app.local_entrypoint()
def main(corpus: str = "tilegym"):
    # corpus: "tilegym" or "flashinfer"
    src = ROOT / "experiments" / corpus / "kernels"
    dst = ROOT / "experiments" / "out" / corpus
    dst.mkdir(parents=True, exist_ok=True)
    items = [(p.stem, p.read_bytes()) for p in sorted(src.glob("*.tileirbc"))
             if not (dst / f"{p.stem}.O0.stderr.txt").exists()]
    print(len(items), "kernels to optimize")
    for res in opt_one.map(items, return_exceptions=True):
        if isinstance(res, Exception):
            print("error", repr(res)[:300])
            continue
        for n, t in res.items():
            (dst / n).write_text(t)
    print("done")
