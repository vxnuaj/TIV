"""Build NVIDIA cuda-tile v13.5.0 (cuda-tile-optimize, cuda-tile-opt, cuda-tile-translate) on Modal.

Builds on local container disk, runs NVIDIA's lit suite (check-cuda-tile), and saves bin/ plus
the test log to the persistent volume `tiv-cuda-tile` under /vol/v13.5.0/.

Usage:  .venv/bin/modal run --detach scripts/modal/modal_build.py
"""
import modal

CUDA_TILE_TAG = "v13.5.0"
CUDA_TILE_COMMIT = "25732e3308abd43c0aa9007a7b3b012598bbcf15"
LLVM_COMMIT = "d6a4b2ad0b90fad43565a25f1cbcbac6e6857dde"  # cmake/IncludeLLVM.cmake @ v13.5.0

image = modal.Image.debian_slim(python_version="3.12").apt_install(
    "build-essential", "clang", "lld", "cmake", "ninja-build", "git", "ca-certificates"
)
vol = modal.Volume.from_name("tiv-cuda-tile", create_if_missing=True)
app = modal.App("tiv-build", image=image)


def sh(cmd: str, cwd: str | None = None) -> str:
    import subprocess

    print(f"$ {cmd}", flush=True)
    p = subprocess.run(cmd, shell=True, cwd=cwd, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout[-20000:], flush=True)
    if p.returncode != 0:
        raise RuntimeError(f"command failed ({p.returncode}): {cmd}")
    return p.stdout


@app.function(volumes={"/vol": vol}, cpu=32, memory=65536, timeout=4 * 3600)
def build() -> str:
    import os, shutil

    out = f"/vol/{CUDA_TILE_TAG}"
    if os.path.exists(f"{out}/bin/cuda-tile-optimize"):
        return f"already built: {out}"

    src, bld = "/work/src", "/work/build"
    os.makedirs(src, exist_ok=True)
    sh(f"git clone --depth 1 --branch {CUDA_TILE_TAG} https://github.com/NVIDIA/cuda-tile.git", cwd=src)
    head = sh("git rev-parse HEAD", cwd=f"{src}/cuda-tile").strip()
    assert head == CUDA_TILE_COMMIT, head

    os.makedirs(f"{src}/llvm-project")
    sh("git init -q && git remote add origin https://github.com/llvm/llvm-project.git"
       f" && git fetch -q --depth 1 origin {LLVM_COMMIT} && git checkout -q FETCH_HEAD",
       cwd=f"{src}/llvm-project")

    sh(f"cmake -G Ninja -S {src}/cuda-tile -B {bld} -DCMAKE_BUILD_TYPE=Release"
       f" -DCUDA_TILE_USE_LLVM_SOURCE_DIR={src}/llvm-project -DCUDA_TILE_ENABLE_TESTING=ON"
       " -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++ -DLLVM_USE_LINKER=lld")
    sh(f"cmake --build {bld} -j 32")

    os.makedirs(out, exist_ok=True)
    try:
        log = sh(f"cmake --build {bld} --target check-cuda-tile -j 32")
        status = "PASS"
    except RuntimeError as e:
        log, status = str(e), "FAIL"
    with open(f"{out}/check-cuda-tile.log", "w") as f:
        f.write(f"{status}\n{log}")

    shutil.copytree(f"{bld}/bin", f"{out}/bin", dirs_exist_ok=True)
    with open(f"{out}/PROVENANCE", "w") as f:
        f.write(f"cuda-tile {CUDA_TILE_TAG} {head}\nllvm {LLVM_COMMIT}\n")
    vol.commit()
    return f"built to {out}; check-cuda-tile {status}; bin: {sorted(os.listdir(out + '/bin'))}"


@app.local_entrypoint()
def main():
    print(build.remote())
