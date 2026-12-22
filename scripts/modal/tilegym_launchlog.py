"""Pytest plugin for the TileGym harvest: log the arguments of the launch that compiled
each kernel specialization.

Loaded with `-p tilegym_launchlog` (PYTHONPATH must contain this directory), so it patches
`cuda.tile.launch` before TileGym is imported. A launch that makes cuTile write a new bytecode dump
(CUDA_TILE_DUMP_BYTECODE) is the launch that compiled that specialization; one JSON line per new dump
goes to $TILEGYM_LAUNCH_LOG with the dump's SHA-256 (the harvest names kernels by its first ten hex
digits), the grid, and each argument: tensors by dtype, shape, strides, storage offset and storage
size, with the storage contents of integer tensors up to 65,536 elements; scalars by value.
"""
import glob
import hashlib
import json
import os

_D = os.environ.get("CUDA_TILE_DUMP_BYTECODE")
_LOG = os.environ.get("TILEGYM_LAUNCH_LOG")
_MAX_VALUES = 65536


def _describe(a):
    import torch
    if isinstance(a, torch.Tensor):
        d = {"kind": "tensor", "dtype": str(a.dtype).replace("torch.", ""), "shape": list(a.shape),
             "stride": list(a.stride()), "offset": a.storage_offset(),
             "storage": a.untyped_storage().nbytes() // max(a.element_size(), 1)}
        if not a.is_floating_point() and a.dtype != torch.bool and d["storage"] <= _MAX_VALUES:
            try:
                flat = torch.empty(0, dtype=a.dtype, device=a.device).set_(a.untyped_storage())
                d["values"] = flat.cpu().tolist()
            except Exception as e:  # keep the shape even if the contents cannot be read
                d["values_error"] = repr(e)[:200]
        return d
    if isinstance(a, bool):
        return {"kind": "bool", "value": a}
    if isinstance(a, int):
        return {"kind": "int", "value": a}
    if isinstance(a, float):
        return {"kind": "float", "value": a}
    if isinstance(a, (list, tuple)):
        return {"kind": "seq", "items": [_describe(x) for x in a]}
    return {"kind": type(a).__name__}


def _dumps():
    return set(glob.glob(f"{_D}/**/*.tileirbc", recursive=True)) if _D else set()


def pytest_configure(config):
    if not (_D and _LOG):
        return
    import cuda.tile as ct
    orig = ct.launch

    def launch(stream, grid, kernel, args, *rest, **kw):
        before = _dumps()
        result = orig(stream, grid, kernel, args, *rest, **kw)
        new = _dumps() - before
        if new:
            try:
                desc = [_describe(a) for a in args]
            except Exception as e:
                desc = [{"kind": "error", "error": repr(e)[:200]}]
            with open(_LOG, "a") as f:
                for path in sorted(new):
                    h = hashlib.sha256(open(path, "rb").read()).hexdigest()
                    f.write(json.dumps({"hash": h[:10], "bytecode": os.path.basename(path),
                                        "grid": list(grid), "args": desc}) + "\n")
        return result

    ct.launch = launch
