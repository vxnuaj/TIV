"""Test the cuTile loop-split fix on an L4 by building cuTile from source before and after.

BEFORE is upstream NVIDIA/cutile-python main, AFTER is the fix branch (main plus one commit).
Each tree is built from source with `pip install .` (C++ extension included) against CUDA 13.5,
and the same test files from the AFTER tree (which contain the new regression tests) are run
against both builds. Expected: BEFORE fails only the new INT32_MAX cases, AFTER passes everything.

Usage (TESTS defaults to the loop-split files; pass --tests for another fix):
  git -C FORK archive -o before.tar.gz upstream/main
  git -C FORK archive -o after.tar.gz HEAD
  .venv/bin/modal run scripts/modal/modal_cutile_fix_test.py --before before.tar.gz --after after.tar.gz
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
image = (
    modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
    .apt_install("build-essential", "cmake", "git", "llvm-18-tools")
    .run_commands("ln -sf /usr/lib/llvm-18/bin/FileCheck /usr/local/bin/FileCheck")
    .pip_install("torch", index_url="https://download.pytorch.org/whl/cu130")
    .pip_install("numpy", "setuptools==84.0.0", "wheel", "pytest==9.0.3", "pytest-benchmark==5.1.0", "pytest-env==1.2.0")
)
app = modal.App("tiv-cutile-fix-test", image=image)
TESTS = "test/test_loop_split.py test/test_control_flow.py test/test_range.py"


@app.function(gpu="L4", timeout=3600, cpu=8)
def run(before: bytes, after: bytes, tests: str = TESTS) -> dict:
    import io, subprocess, tarfile

    def sh(cmd):
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True)
        return p.returncode, (p.stdout + p.stderr)

    for name, blob in (("before", before), ("after", after)):
        tarfile.open(fileobj=io.BytesIO(blob)).extractall(f"/src/{name}")
    meta = sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; nvcc --version | tail -1; "
              "pip show torch | grep Version")[1]
    res = {"meta": meta}
    for name in ("before", "after"):
        rc, out = sh(f"pip uninstall -y cuda-tile >/dev/null 2>&1; cd /src/{name} && pip install --no-build-isolation . 2>&1 | tail -3")
        res[f"build_{name}"] = f"rc={rc}\n{out[-1500:]}"
        rc, out = sh(f"cd /src/after && python -c 'import cuda.tile,sys; print(cuda.tile.__file__)' && "
                     f"python -m pytest -q -p no:cacheprovider -m 'not benchmark and not use_mlir' {tests}")
        res[f"rc_{name}"], res[f"out_{name}"] = rc, out[-7000:]
    return res


@app.local_entrypoint()
def main(before: str, after: str, tests: str = TESTS):
    r = run.remote(pathlib.Path(before).read_bytes(), pathlib.Path(after).read_bytes(), tests)
    out = ROOT / "experiments" / "out" / "cutile_fix_test"
    out.mkdir(parents=True, exist_ok=True)
    text = (f"{r['meta']}\n===== BUILD before\n{r['build_before']}\n===== BUILD after\n{r['build_after']}\n"
            f"\n===== TESTS on BEFORE build rc={r['rc_before']}\n{r['out_before']}\n"
            f"\n===== TESTS on AFTER build rc={r['rc_after']}\n{r['out_after']}\n")
    (out / "log.txt").write_text(text)
    print(text[-6000:])
