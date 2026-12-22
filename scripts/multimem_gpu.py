"""GPU differential check of the multimem operations (MD-30) on two NVSwitch-connected B200s.

Each kernel takes a multicast pointer %M (one replica of 16 i32 per GPU, R = 2) and a device-0
buffer %B. Modal compiles with tileiras -O0 and -O3 for sm_100 and runs with scripts/modal/mc_runner.cpp,
which launches on GPU 0 and prints every replica and buffer. Locally, `scripts/tiv run` interprets
the generic form on the launch MD-30 describes (the replicas are allocations, the multicast
parameter points at replica 0, and hidden parameters carry R and the replica stride); the two must
agree on every replica and on B.

Usage:  .venv/bin/python -I scripts/multimem_gpu.py [names...]
Writes experiments/memory_model/multimem/ and experiments/out/multimem_gpu.json.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
OUT = ROOT / "experiments" / "memory_model" / "multimem"
R = 2
N = 16
MP = "tile<ptr<i32, #cuda_tile.ptr_attr<multicast>>>"
MTV = "tensor_view<16xi32, strides=[1], #cuda_tile.ptr_attr<multicast>>"
MPV = f"partition_view<tile=(16), {MTV}>"
MPV1 = f"partition_view<tile=(1), {MTV}>"
TVB = "tensor_view<16xi32, strides=[1]>"
PVB = f"partition_view<tile=(16), {TVB}>"
PRE = (f"    %mtv = make_tensor_view %M, shape=[16], strides=[1] : {MP} -> {MTV}\n"
       f"    %mv = make_partition_view %mtv : {MPV}\n"
       f"    %mv1 = make_partition_view %mtv : {MPV1}\n"
       f"    %tvb = make_tensor_view %B, shape=[16], strides=[1] : tensor_view<16xi32, strides=[1]>\n"
       f"    %pvb = make_partition_view %tvb : {PVB}\n"
       "    %c0 = constant <i32: 0> : tile<i32>\n"
       "    %c5 = constant <i32: 5> : tile<i32>\n")
R0 = list(range(N))
R1 = [1000 + i for i in range(N)]
B0 = [7] * N

T = {}
# store: 100..115 to every replica
T["mm_store"] = dict(body=(
    "    %i = iota : tile<16xi32>\n    %h = constant <i32: 100> : tile<16xi32>\n    %x = addi %i, %h : tile<16xi32>\n"
    f"    %t = multimem_store_view_tko relaxed device %mv, %x[%c0] : {MPV}, tile<16xi32>, tile<i32> -> token\n"))
T["mm_store_weak"] = dict(body=(
    "    %i = iota : tile<16xi32>\n"
    f"    %t = multimem_store_view_tko weak %mv, %i[%c0] : {MPV}, tile<16xi32>, tile<i32> -> token\n"))
# reduce: element 5 of every replica plus 7, twice (one active lane, MD-22)
T["mm_reduce"] = dict(body=(
    "    %v = constant <i32: 7> : tile<1xi32>\n"
    f"    %t1 = multimem_reduce_view_tko relaxed device %mv1, %v[%c5] : {MPV1}, tile<1xi32>, tile<i32> -> token\n"
    f"    %t2 = multimem_reduce_view_tko release device %mv1, %v[%c5] token = %t1 : {MPV1}, tile<1xi32>, tile<i32>, token -> token\n"))
# load-reduce: the elementwise sum of the replicas, to B
T["mm_load_reduce"] = dict(body=(
    f"    %x, %t = multimem_load_reduce_view_tko weak %mv[%c0] : {MPV}, tile<i32> -> tile<16xi32>, token\n"
    f"    %s = store_view_tko weak %x, %pvb[%c0] : tile<16xi32>, {PVB}, tile<i32> -> token\n"))
T["mm_load_reduce_acq"] = dict(body=(
    f"    %x, %t = multimem_load_reduce_view_tko acquire device %mv[%c0] : {MPV}, tile<i32> -> tile<16xi32>, token\n"
    f"    %s = store_view_tko weak %x, %pvb[%c0] : tile<16xi32>, {PVB}, tile<i32> -> token\n"))


CONTRACT = OUT / "contract.json"
INIT = {"M": R0, "M#1": R1, "B": B0}


def launch_for(generic):
    """The interpreter launch from the elaborated contract (`tiv emit-contract-json`): the
    replicas are consecutive allocations, and hidden arguments carry R and the replica stride."""
    p = subprocess.run([str(ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"), "emit-contract-json", str(CONTRACT), str(generic)],
                       capture_output=True, text=True)
    el = json.loads(p.stdout)
    ids = [a["id"] for a in el["allocations"]]
    args = []
    for a in sorted(el["arguments"], key=lambda a: a["index"]):
        args.append({"ptr": [ids.index(a["allocation"]), a["element_offset"]]} if a["kind"] == "pointer"
                    else {"int": a["signed_min"]})
    return {"grid": 1, "allocations": [{"elem": a["element_type"], "values": INIT[a["id"]], "writable": a["writable"]}
                                       for a in el["allocations"]], "args": args}

# other reduction kinds: the elementwise signed max of the replicas, and xor into element 5
T["mm_load_reduce_max"] = dict(body=(
    f"    %x, %t = multimem_load_reduce_view_tko weak %mv[%c0] attributes {{reduction = #cuda_tile.multimem_reduction_kind<max>}} : {MPV}, tile<i32> -> tile<16xi32>, token\n"
    f"    %s = store_view_tko weak %x, %pvb[%c0] : tile<16xi32>, {PVB}, tile<i32> -> token\n"))
T["mm_reduce_xor"] = dict(body=(
    "    %v = constant <i32: 6> : tile<1xi32>\n"
    f"    %t1 = multimem_reduce_view_tko relaxed device %mv1, %v[%c5] attributes {{reduction = #cuda_tile.multimem_reduction_kind<xor>}} : {MPV1}, tile<1xi32>, tile<i32> -> token\n"))


def kernel(name, body):
    return (f"cuda_tile.module @{name} {{\n  entry @kernel(%M: {MP}, %B: tile<ptr<i32>>) {{\n" + PRE + body
            + "    return\n  }\n}\n")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    only = sys.argv[1:]
    tests = []
    for n, t in T.items():
        if only and n not in only:
            continue
        text = kernel(n, t["body"])
        (OUT / f"{n}.mlir").write_text(text)
        spec = (f"grid 1\nmc 4 {N} {R} " + " ".join(map(str, R0 + R1)) + f"\nbuf 4 {N} " + " ".join(map(str, B0)) + "\n")
        tests.append({"name": n, "mlir": text, "spec": spec})
    import modal
    from infra.modal_litmus_full import app, run_tests_mc
    with modal.enable_output(), app.run():
        res = run_tests_mc.remote(tests, [0, 3])
    (OUT / "generic").mkdir(exist_ok=True)
    prev = ROOT / "experiments" / "out" / "multimem_gpu.json"
    report = json.loads(prev.read_text()) if (only and prev.exists()) else {"tests": {}}
    report["meta"] = res.get("meta")
    ok_all = not res.get("error")
    if res.get("error"):
        print("ERROR", res["error"][:600])
    for row in res["results"]:
        n = row["name"]
        entry = {}
        if row.get("error") or not row.get("generic"):
            entry["error"] = row.get("error", "no generic form")
            ok_all = False
            print(f"{n:18s} ERROR {entry['error'][:400]}")
            report["tests"][n] = entry
            continue
        g = OUT / "generic" / f"{n}.generic.mlir"
        g.write_text(row["generic"])
        lp = OUT / f"{n}.launch.json"
        lp.write_text(json.dumps(launch_for(g)))
        p = subprocess.run([str(ROOT / "scripts" / "tiv"), "run", str(g), "--launch", str(lp)], capture_output=True, text=True)
        interp = None
        if True:
            try:
                j = json.loads(p.stdout)
                # allocations: replica 0..R-1, then B
                interp = j["memory"][:R + 1] if j.get("status") == "ok" else f"{j.get('status')}: {j.get('reason')}"
            except Exception:
                interp = f"interpreter error {p.stdout[-300:]} {p.stderr[-300:]}"
        entry["interp"] = interp
        for lvl in ("t0", "t3"):
            out = row.get(lvl, "")
            reps = [list(map(int, ln.split()[2:])) for ln in out.splitlines() if ln.startswith("replica")]
            bufs = [list(map(int, ln.split()[1:])) for ln in out.splitlines() if ln.startswith("buf")]
            gpu = reps + bufs if reps else None
            entry[lvl] = gpu if gpu is not None else out[:600]
            agree = isinstance(interp, list) and gpu == interp
            ok_all &= agree
            print(f"{n:18s} {lvl} {'agree' if agree else 'DIFFER'}" + ("" if agree else f"  gpu={str(entry[lvl])[:300]} interp={str(interp)[:300]}"))
        report["tests"][n] = entry
    prev.write_text(json.dumps(report, indent=1) + "\n")
    print("meta:", (res.get("meta") or "").strip().replace("\n", " | "))
    print("ALL AGREE" if ok_all else "NOT ALL AGREE")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
