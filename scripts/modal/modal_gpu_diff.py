"""Modal back end for the GPU differential check (scripts/gpu_diff.py drives it).

run_items (L4): for each item, translates each IR level to bytecode with cuda-tile-translate, compiles
it with tileiras at each requested back-end level for sm_89, and runs it with tile_runner3 on the
item's launch. Returns the final buffer contents per (IR level, tileiras level).
"""
import pathlib
import modal

_HERE = pathlib.Path(__file__).resolve()
ROOT = _HERE.parents[2] if len(_HERE.parents) > 2 else _HERE.parent   # inside a Modal container the script sits in /root
vol = modal.Volume.from_name("tiv-cuda-tile")
BIN = "/vol/v13.5.0/bin"
gpu_image = (modal.Image.from_registry("nvidia/cuda:13.5.0-devel-ubuntu24.04", add_python="3.12")
             .add_local_file(ROOT / "scripts" / "modal" / "tile_runner3.cpp", "/work/tile_runner3.cpp"))
app = modal.App("tiv-gpu-diff")


def _sh(cmd, timeout=300):
    import subprocess
    try:
        p = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"


@app.function(image=gpu_image, gpu="L4", volumes={"/vol": vol}, timeout=3600, cpu=8)
def run_items(items: list, ti_levels: list) -> dict:
    import os
    rc, _, err = _sh("g++ -O2 /work/tile_runner3.cpp -o /work/tile_runner3 -I/usr/local/cuda/include "
                     "-L/usr/local/cuda/lib64 -L/usr/local/cuda/lib64/stubs -lcuda")
    meta = _sh("nvidia-smi --query-gpu=name,driver_version --format=csv,noheader; tileiras --version | tail -1")[1]
    if rc:
        return {"meta": meta, "error": err, "results": []}
    results = []
    for it in items:
        d = f"/work/{it['name']}"
        os.makedirs(d, exist_ok=True)
        open(f"{d}/spec.txt", "w").write(it["spec"])
        row = {"name": it["name"]}
        for lvl, text in it["irs"].items():
            open(f"{d}/ir{lvl}.mlir", "w").write(text)
            rc, _, err = _sh(f"{BIN}/cuda-tile-translate {d}/ir{lvl}.mlir --mlir-to-cudatilebc --no-implicit-module -o {d}/ir{lvl}.tilebc")
            if rc:
                for ti in ti_levels:
                    row[f"ir{lvl}_t{ti}"] = f"TRANSLATE_ERROR {err[-400:]}"
                continue
            for ti in ti_levels:
                cub = f"{d}/ir{lvl}_t{ti}.cubin"
                rc, _, err = _sh(f"tileiras --gpu-name sm_89 --opt-level={ti} {d}/ir{lvl}.tilebc -o {cub}")
                if rc:
                    row[f"ir{lvl}_t{ti}"] = f"COMPILE_ERROR {err[-400:]}"
                    continue
                rc, so, err = _sh(f"/work/tile_runner3 {cub} {it['entry']} {d}/spec.txt", timeout=120)
                row[f"ir{lvl}_t{ti}"] = so.strip() if rc == 0 else f"RUN_ERROR rc={rc} {err[-300:]}"
        results.append(row)
    return {"meta": meta, "results": results}
