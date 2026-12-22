"""A fixed-shape contract for a real kernel: the allocations and integer arguments of the first
launch on which the kernel is defined (scripts/acceptance_certs.find_launch), integers pinned to their
values. Used for TIVSafe (`source_safe`) on real kernels.

    .venv/bin/python -I scripts/pin_contract.py <kernel.O0.generic.mlir> <contract.json> [--widen R]

With --widen R, each integer argument is then widened in turn to the largest range
[v - r, v + r] (r <= R, within the type) that `tiv safe` still accepts, keeping the total
number of admitted argument lists at or below 512.
"""
import sys, json, pathlib, re, subprocess
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import acceptance_certs as pc
p = pathlib.Path(sys.argv[1])
ps = pc.params(p.read_text())
L, _ = pc.find_launch(p)
allocs = [{"id": f"A{i}", "element_type": a["elem"], "element_count": len(a["values"]), "alignment_bytes": 16, "writable": a["writable"]}
          for i, a in enumerate(L["allocations"])]
args = []
for i, (a, (pointee, scal)) in enumerate(zip(L["args"], ps)):
    if "ptr" in a:
        args.append({"index": i, "kind": "pointer", "allocation": f"A{a['ptr'][0]}", "element_offset": a["ptr"][1]})
    else:
        w = int(scal[1:]); v = a["int"] % (2 ** w)
        sv = v - 2**w if v >= 2**(w-1) else v
        args.append({"index": i, "kind": "integer", "type": scal, "signed_min": sv, "signed_max": sv})
entry = re.findall(r'"cuda_tile.entry"\(\).*?sym_name = "([^"]+)"', p.read_text())[0]
c = {"schema_version": 1, "tile_ir_version": "13.5", "entry": entry, "grid": [L["grid"], 1, 1],
     "allocations": allocs, "arguments": args, "relations": []}
out = pathlib.Path(sys.argv[2])
json.dump(c, open(out, "w"), indent=1)
TP = pathlib.Path(__file__).resolve().parent.parent / "lean/.lake/build/bin/tiv"

def safe(contract):
    out.write_text(json.dumps(contract, indent=1))
    r = subprocess.run([str(TP), "safe", str(out), str(p)], capture_output=True, text=True, timeout=900)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1]).get("safe") is True
    except Exception:
        return False

def launches(contract):
    n = 1
    for a in contract["arguments"]:
        if a["kind"] == "integer":
            n *= a["signed_max"] - a["signed_min"] + 1
    return n

if "--widen" in sys.argv:
    R = int(sys.argv[sys.argv.index("--widen") + 1])
    for a in c["arguments"]:
        if a["kind"] != "integer":
            continue
        w = int(a["type"][1:]); lo_t, hi_t = -(2 ** (w - 1)), 2 ** (w - 1) - 1
        v = a["signed_min"]; best = (v, v)
        for r in range(1, R + 1):
            cand = (max(lo_t, v - r), min(hi_t, v + r))
            a["signed_min"], a["signed_max"] = cand
            if launches(c) > 512 or not safe(c):
                break
            best = cand
        a["signed_min"], a["signed_max"] = best
    out.write_text(json.dumps(c, indent=1))
    assert safe(c)
print(len(allocs), "allocations,", len(args), "arguments,", launches(c), "argument lists")
