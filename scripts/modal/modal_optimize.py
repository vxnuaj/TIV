"""CPU jobs on Modal: run cuda-tile-optimize at -O0..-O3, generic-form printing, and round-trip checks.

For every experiments/**/*.mlir file, writes <name>.O<N>.mlir and <name>.O<N>.generic.mlir
(plus stderr) and returns them; the local entrypoint saves them under experiments/out/.
Requires scripts/modal/modal_build.py to have populated the volume.

Usage:  .venv/bin/modal run scripts/modal/modal_optimize.py
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("libstdc++6")
    .add_local_dir(ROOT / "experiments", "/experiments", ignore=["out/**"])
)
vol = modal.Volume.from_name("tiv-cuda-tile")
app = modal.App("tiv-optimize", image=image)
BIN = "/vol/v13.5.0/bin"


@app.function(volumes={"/vol": vol}, cpu=4, timeout=1800)
def run_all() -> dict:
    import subprocess

    def run(cmd):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True)
        return p.returncode, p.stdout, p.stderr

    results = {}
    rc, ver, _ = run(f"{BIN}/cuda-tile-optimize --version")
    results["VERSION.txt"] = ver
    for src in sorted(pathlib.Path("/experiments").rglob("*.mlir")):
        rel = src.relative_to("/experiments").with_suffix("")
        for lvl in range(4):
            rc, out, err = run(f"{BIN}/cuda-tile-optimize --opt-level={lvl} {src} -o /tmp/o.mlir")
            opt = pathlib.Path("/tmp/o.mlir").read_text() if rc == 0 else ""
            results[f"{rel}.O{lvl}.mlir"] = opt
            results[f"{rel}.O{lvl}.stderr.txt"] = f"rc={rc}\n{out}{err}"
            if rc == 0:
                rc2, gen, err2 = run(f"{BIN}/cuda-tile-opt --mlir-print-op-generic /tmp/o.mlir")
                results[f"{rel}.O{lvl}.generic.mlir"] = gen if rc2 == 0 else f"// rc={rc2}\n// {err2}"
                # Round trip: custom -> generic -> custom must print identically to custom -> custom.
                pathlib.Path("/tmp/g.mlir").write_text(gen)
                rc3, a, _ = run(f"{BIN}/cuda-tile-opt /tmp/o.mlir")
                rc4, b, _ = run(f"{BIN}/cuda-tile-opt /tmp/g.mlir")
                ok = rc2 == 0 and rc3 == 0 and rc4 == 0 and a == b
                results[f"{rel}.O{lvl}.roundtrip.txt"] = "OK\n" if ok else f"FAIL rc={rc2},{rc3},{rc4}\n"
    return results


@app.local_entrypoint()
def main():
    out = ROOT / "experiments" / "out"
    for name, text in run_all.remote().items():
        p = out / name.removeprefix("optimizer/")   # inputs under experiments/optimizer/ map to out/<folder>/
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        print("wrote", p.relative_to(ROOT))
