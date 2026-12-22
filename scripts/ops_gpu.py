"""GPU differential check of the ops added for the full semantics.

Each kernel loads a 16-element tile from A, applies one op, and stores the result to B. Modal (L4)
prints the generic form, compiles with tileiras -O0 and -O3, and runs each with tile_runner4
(repeat 1, so the histogram is B's final contents). Locally, `scripts/tiv run` interprets the
generic form on the same launch; the two must agree on B.

Pointer values differ between the GPU and TIV's layout, so the pointer casts are tested
through address differences (ptr_to_int) and round trips (int_to_ptr, ptr_to_ptr).

Usage:  .venv/bin/python -I scripts/ops_gpu.py [names...]   (default: every kernel)
Writes experiments/memory_model/ops_gpu/*.mlir, generic/, and experiments/out/ops_gpu.json.
"""
import json
import pathlib
import struct
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
OUT = ROOT / "experiments" / "memory_model" / "ops_gpu"

I32 = [0, 1, -1, 7, -7, 2**31 - 1, -2**31, 123456789, -987654321, 65535, 65536, 3, -3, 100, -100, 42]
U32 = [x & 0xFFFFFFFF for x in I32]
F32 = [1.5, -7.25, 10.0, 3.0, -3.0, 0.5, 100.0, -100.0, 6.0, 7.0, -0.0, 2.25, 9.5, -9.5, 1e6, 12.0]
F32B = [struct.unpack("<I", struct.pack("<f", f))[0] for f in F32]
BYTES = [b for x in U32 for b in x.to_bytes(4, "little")]


def vec(param, ty, n, name):
    return (f"    %r{name} = reshape %{param} : tile<ptr<{ty}>> -> tile<1xptr<{ty}>>\n"
            f"    %b{name} = broadcast %r{name} : tile<1xptr<{ty}>> -> tile<{n}xptr<{ty}>>\n"
            f"    %i{name} = iota : tile<{n}xi32>\n"
            f"    %p{name} = offset %b{name}, %i{name} : tile<{n}xptr<{ty}>>, tile<{n}xi32> -> tile<{n}xptr<{ty}>>\n")


def kernel(name, ta, tb, nb, body, na=16):
    return (f"cuda_tile.module @{name} {{\n" + GLOBALS.get(name, "") + f"  entry @kernel(%A: tile<ptr<{ta}>>, %B: tile<ptr<{tb}>>) {{\n"
            + vec("A", ta, na, "a") + vec("B", tb, nb, "b")
            + f"    %x, %tx = load_ptr_tko weak %pa : tile<{na}xptr<{ta}>> -> tile<{na}x{ta}>, token\n"
            + body + "    return\n  }\n}\n")


def st(v, tb, nb):
    return f"    %ts = store_ptr_tko weak %pb, %{v} : tile<{nb}xptr<{tb}>>, tile<{nb}x{tb}> -> token\n"


T = {}
T["negi"] = dict(ta="i32", tb="i32", nb=16, a=U32, body="    %y = negi %x : tile<16xi32>\n" + st("y", "i32", 16))
T["absi"] = dict(ta="i32", tb="i32", nb=16, a=U32, body="    %y = absi %x : tile<16xi32>\n" + st("y", "i32", 16))
T["mulhii"] = dict(ta="i32", tb="i32", nb=16, a=U32, body="    %y = mulhii %x, %x : tile<16xi32>\n" + st("y", "i32", 16))
T["bitcast"] = dict(ta="i32", tb="f32", nb=16, a=U32,
                    body="    %y = bitcast %x : tile<16xi32> -> tile<16xf32>\n" + st("y", "f32", 16))
T["ptr_to_int"] = dict(ta="i32", tb="i64", nb=16, a=U32, body=(
    "    %pi = ptr_to_int %pa : tile<16xptr<i32>> -> tile<16xi64>\n"
    "    %i0 = ptr_to_int %ba : tile<16xptr<i32>> -> tile<16xi64>\n"
    "    %y = subi %pi, %i0 : tile<16xi64>\n" + st("y", "i64", 16)))
T["int_to_ptr"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %pi = ptr_to_int %pa : tile<16xptr<i32>> -> tile<16xi64>\n"
    "    %q = int_to_ptr %pi : tile<16xi64> -> tile<16xptr<i32>>\n"
    "    %y, %ty = load_ptr_tko weak %q : tile<16xptr<i32>> -> tile<16xi32>, token\n" + st("y", "i32", 16)))
# A load of i32 memory through a ptr<f32> is UB in TIV (typed allocations), so the test
# casts there and back and loads through the restored pointer type.
T["ptr_to_ptr"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %q = ptr_to_ptr %pa : tile<16xptr<i32>> -> tile<16xptr<f32>>\n"
    "    %q2 = ptr_to_ptr %q : tile<16xptr<f32>> -> tile<16xptr<i32>>\n"
    "    %y, %ty = load_ptr_tko weak %q2 : tile<16xptr<i32>> -> tile<16xi32>, token\n" + st("y", "i32", 16)))
T["pack"] = dict(ta="i32", tb="i8", nb=64, a=U32, body="    %y = pack %x : tile<16xi32> -> tile<64xi8>\n" + st("y", "i8", 64))
T["unpack"] = dict(ta="i8", tb="i32", nb=16, a=BYTES, na=64,
                   body="    %y = unpack %x : tile<64xi8> -> tile<16xi32>\n" + st("y", "i32", 16))
T["remf"] = dict(ta="f32", tb="f32", nb=16, a=F32B, body=(
    "    %c = constant <f32: 3.0> : tile<16xf32>\n    %y = remf %x, %c : tile<16xf32>\n" + st("y", "f32", 16)))
T["assert_print"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %c = cmpi equal %x, %x, signed : tile<16xi32> -> tile<16xi1>\n"
    "    assert %c, \"never fails\" : tile<16xi1>\n"
    "    %tp = print_tko \"%d\\n\", %x : tile<16xi32> -> token\n" + st("x", "i32", 16)))

def scan_body(rev):
    return (f"    %y = scan %x dim=0 reverse={'true' if rev else 'false'} identities=[0 : i32] : tile<16xi32> -> tile<16xi32>\n"
            "      (%l: tile<i32>, %r: tile<i32>) {\n        %s = addi %l, %r : tile<i32>\n        yield %s : tile<i32>\n      }\n"
            + st("y", "i32", 16))


T["scan"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=scan_body(False))
T["scan_rev"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=scan_body(True))

# atomic_red_view_tko (MD-22: one active lane): two adds into B[5] and a max into B[3], through a
# partition view of B with 1-element tiles.
T["atomic_red_view"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %tv = make_tensor_view %B, shape=[16], strides=[1] : tensor_view<16xi32, strides=[1]>\n"
    "    %pv = make_partition_view %tv : partition_view<tile=(1), tensor_view<16xi32, strides=[1]>>\n"
    "    %c5 = constant <i32: 5> : tile<i32>\n"
    "    %c3 = constant <i32: 3> : tile<i32>\n"
    "    %v7 = constant <i32: 7> : tile<1xi32>\n"
    "    %v9 = constant <i32: 9> : tile<1xi32>\n"
    "    %t1 = atomic_red_view_tko relaxed device %pv[%c5], add, %v7\n"
    "      : tile<1xi32>, partition_view<tile=(1), tensor_view<16xi32, strides=[1]>>, tile<i32> -> token\n"
    "    %t2 = atomic_red_view_tko relaxed device %pv[%c5], add, %v7 token = %t1\n"
    "      : tile<1xi32>, partition_view<tile=(1), tensor_view<16xi32, strides=[1]>>, tile<i32> -> token\n"
    "    %t3 = atomic_red_view_tko relaxed device %pv[%c3], max, %v9 token = %t2\n"
    "      : tile<1xi32>, partition_view<tile=(1), tensor_view<16xi32, strides=[1]>>, tile<i32> -> token\n"))

# global / get_global: a module global with initial values, read through get_global, plus a constant
# global; the kernel adds the two to A's lanes and stores the result to B.
GLOBALS = {
    "global": "  global @g <i32: [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160]> : tile<16xi32>\n"
              "  global constant @h <i32: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]> : tile<16xi32>\n",
}
T["global"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %gp = get_global @g : tile<ptr<i32>>\n"
    "    %hp = get_global @h : tile<ptr<i32>>\n"
    + vec("gp", "i32", 16, "g") + vec("hp", "i32", 16, "h") +
    "    %gv, %tg = load_ptr_tko weak %pg : tile<16xptr<i32>> -> tile<16xi32>, token\n"
    "    %hv, %th = load_ptr_tko weak %ph : tile<16xptr<i32>> -> tile<16xi32>, token\n"
    "    %s1 = addi %x, %gv : tile<16xi32>\n"
    "    %y = addi %s1, %hv : tile<16xi32>\n" + st("y", "i32", 16)),
    globals=[("i32", [10 * (i + 1) for i in range(16)], True), ("i32", list(range(1, 17)), False)])

# Views beyond partition views. A is 16 i32 values; B receives 16 i32 values through a partition view
# of 4-element tiles.
TVA = "tensor_view<16xi32, strides=[1]>"
SV = f"strided_view<tile=(4), traversal_strides=[3], padding_value = zero, {TVA}>"
GV = f"gather_scatter_view<tile=(4), padding_value = zero, {TVA}, sparse_dim=0>"
PVB = f"partition_view<tile=(4), {TVA}>"


def views_prelude():
    return (f"    %tva = make_tensor_view %A, shape=[16], strides=[1] : {TVA}\n"
            f"    %tvb = make_tensor_view %B, shape=[16], strides=[1] : {TVA}\n"
            f"    %pvb = make_partition_view %tvb : {PVB}\n"
            + "".join(f"    %c{i} = constant <i32: {i}> : tile<i32>\n" for i in range(6)))


def store_b(v, i):
    return f"    %s{v}{i} = store_view_tko weak %{v}, %pvb[%c{i}] : tile<4xi32>, {PVB}, tile<i32> -> token\n"


# strided: tiles 0, 1, 3, 5 of the strided view (tile 5 starts at 15 and is padded with zeros)
T["strided_view"] = dict(ta="i32", tb="i32", nb=16, a=list(range(100, 116)), body=(
    views_prelude() + f"    %sv = make_strided_view %tva : {SV}\n"
    + "".join(f"    %l{j}, %tl{j} = load_view_tko weak %sv[%c{j}] : {SV}, tile<i32> -> tile<4xi32>, token\n" for j in (0, 1, 3, 5))
    + store_b("l0", 0) + store_b("l1", 1) + store_b("l3", 2) + store_b("l5", 3)))
# gather: rows [6, 1, 4, 3], then [15, 0, 20 (out of range: padded), 7]
T["gather_view"] = dict(ta="i32", tb="i32", nb=16, a=list(range(100, 116)), body=(
    views_prelude() + f"    %gv = make_gather_scatter_view %tva : {GV}\n"
    "    %g0 = constant <i32: [6, 1, 4, 3]> : tile<4xi32>\n"
    "    %g1 = constant <i32: [15, 0, 20, 7]> : tile<4xi32>\n"
    f"    %x0, %tx0 = load_view_tko weak %gv[%g0] : {GV}, tile<4xi32> -> tile<4xi32>, token\n"
    f"    %x1, %tx1 = load_view_tko weak %gv[%g1] : {GV}, tile<4xi32> -> tile<4xi32>, token\n"
    + store_b("x0", 0) + store_b("x1", 1)))
# scatter: A's first tile to B rows [9, 2, 15, 7]
T["scatter_view"] = dict(ta="i32", tb="i32", nb=16, a=list(range(100, 116)), body=(
    views_prelude() + f"    %gvb = make_gather_scatter_view %tvb : {GV}\n"
    f"    %pva = make_partition_view %tva : {PVB}\n"
    f"    %y, %ty = load_view_tko weak %pva[%c0] : {PVB}, tile<i32> -> tile<4xi32>, token\n"
    "    %g = constant <i32: [9, 2, 15, 7]> : tile<4xi32>\n"
    f"    %ts = store_view_tko weak %y, %gvb[%g] : tile<4xi32>, {GV}, tile<4xi32> -> token\n"))

# mmaf_scaled (Blackwell only): f8E4M3FN operands 16x32 and 32x16 from exact small f32 integers,
# f8E8M0FNU block scales (one per row of A: 1 or 2; one per column of B: 1), f32 accumulator 16x16.
def f32_tile(vals, cols):
    rows = [vals[i:i + cols] for i in range(0, len(vals), cols)]
    return "[" + ", ".join("[" + ", ".join(f"{float(v)}" for v in r) + "]" for r in rows) + "]", cols


LA = [(i + t) % 3 for i in range(16) for t in range(32)]
LB = [(t * j) % 2 for t in range(32) for j in range(16)]
SA = [float(2 ** (i % 2)) for i in range(16)]
SB = [1.0] * 16
T["mmaf_scaled"] = dict(ta="i32", tb="f32", nb=256, a=U32, gpu="b200", body=(
    f"    %laf = constant <f32: {f32_tile(LA, 32)[0]}> : tile<16x32xf32>\n"
    f"    %lbf = constant <f32: {f32_tile(LB, 16)[0]}> : tile<32x16xf32>\n"
    f"    %saf = constant <f32: {f32_tile(SA, 1)[0]}> : tile<16x1xf32>\n"
    f"    %sbf = constant <f32: {f32_tile(SB, 16)[0]}> : tile<1x16xf32>\n"
    "    %acc = constant <f32: 0.5> : tile<16x16xf32>\n"
    "    %la = ftof %laf : tile<16x32xf32> -> tile<16x32xf8E4M3FN>\n"
    "    %lb = ftof %lbf : tile<32x16xf32> -> tile<32x16xf8E4M3FN>\n"
    "    %sa = ftof %saf rounding<zero> : tile<16x1xf32> -> tile<16x1xf8E8M0FNU>\n"
    "    %sb = ftof %sbf rounding<zero> : tile<1x16xf32> -> tile<1x16xf8E8M0FNU>\n"
    "    %r = mmaf_scaled %la, %lb, %acc, %sa, %sb : tile<16x32xf8E4M3FN>, tile<32x16xf8E4M3FN>, tile<16x16xf32>,"
    " tile<16x1xf8E8M0FNU>, tile<1x16xf8E8M0FNU>\n"
    "    %y = reshape %r : tile<16x16xf32> -> tile<256xf32>\n" + st("y", "f32", 256)))

# alloca (MD-29): A's lanes through a 16-element block-local buffer, plus one, to B
T["alloca"] = dict(ta="i32", tb="i32", nb=16, a=U32, body=(
    "    %al = alloca num_elem = 16, alignment = 64 : tile<ptr<i32>>\n" + vec("al", "i32", 16, "l") +
    "    %t1 = store_ptr_tko weak %pl, %x : tile<16xptr<i32>>, tile<16xi32> -> token\n"
    "    %z, %tz = load_ptr_tko weak %pl token = %t1 : tile<16xptr<i32>> -> tile<16xi32>, token\n"
    "    %one = constant <i32: 1> : tile<16xi32>\n"
    "    %y = addi %z, %one : tile<16xi32>\n" + st("y", "i32", 16)),
    globals=[("i32", [0] * 16, True)])

BYTES_OF = {"i8": 1, "i32": 4, "f32": 4, "i64": 8}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    tests = []
    only = sys.argv[1:]
    for n, t in T.items():
        if only and n not in only:
            continue
        na = t.get("na", 16)
        text = kernel(n, t["ta"], t["tb"], t["nb"], t["body"], na)
        (OUT / f"{n}.mlir").write_text(text)
        spec = (f"grid 1\nrepeat 1\noutw {t['nb']}\nbuf {BYTES_OF[t['ta']]} {na} " + " ".join(map(str, t["a"]))
                + f"\nbuf {BYTES_OF[t['tb']]} {t['nb']} " + " ".join(["0"] * t["nb"]) + "\n")
        tests.append({"name": n, "mlir": text, "spec": spec})
    import modal
    from infra.modal_litmus_full import app, run_tests, run_tests_b200
    b200 = {n for n, t in T.items() if t.get("gpu") == "b200"}
    with modal.enable_output(), app.run():
        res = {"meta": None, "results": []}
        for group, fn in ((False, run_tests), (True, run_tests_b200)):
            ts = [x for x in tests if (x["name"] in b200) == group]
            if ts:
                r = fn.remote(ts, [0, 3])
                res["meta"] = ((res["meta"] or "") + " " + (r.get("meta") or "")).strip()
                res["results"] += r["results"]
    (OUT / "generic").mkdir(exist_ok=True)
    prev = ROOT / "experiments" / "out" / "ops_gpu.json"
    report = json.loads(prev.read_text()) if (only and prev.exists()) else {"tests": {}}
    report["meta"] = res.get("meta")
    ok_all = True
    for row in res["results"]:
        n, t = row["name"], T[row["name"]]
        entry = {}
        if row.get("error") or not row.get("generic"):
            entry["error"] = row.get("error", "no generic form")
            ok_all = False
            print(f"{n:13s} ERROR {entry['error'][:300]}")
            report["tests"][n] = entry
            continue
        g = OUT / "generic" / f"{n}.generic.mlir"
        g.write_text(row["generic"])
        # module globals are pointer parameters after the entry's own, on allocations holding their
        # initial contents (Sem.elabKernel, Contract.validate)
        gl = t.get("globals", [])
        launch = {"grid": 1, "allocations": [
            {"elem": t["ta"], "values": t["a"], "writable": True},
            {"elem": t["tb"], "values": [0] * t["nb"], "writable": True}]
            + [{"elem": e, "values": v, "writable": w} for (e, v, w) in gl],
            "args": [{"ptr": [0, 0]}, {"ptr": [1, 0]}] + [{"ptr": [2 + i, 0]} for i in range(len(gl))]}
        lp = OUT / f"{n}.launch.json"
        lp.write_text(json.dumps(launch))
        p = subprocess.run([str(ROOT / "scripts" / "tiv"), "run", str(g), "--launch", str(lp)], capture_output=True, text=True)
        try:
            j = json.loads(p.stdout)
            interp = j["memory"][1] if j.get("status") == "ok" else f"{j.get('status')}: {j.get('reason')}"
        except Exception:
            interp = f"interpreter error {p.stdout[-200:]} {p.stderr[-200:]}"
        entry["interp"] = interp
        for lvl in ("t0", "t3"):
            out = row.get(lvl, "")
            gpu = None
            for ln in out.splitlines():
                if ln.startswith("hist"):
                    gpu = list(map(int, ln.split()[1:-1]))
            entry[lvl] = gpu if gpu is not None else out[:400]
            agree = isinstance(interp, list) and gpu == interp
            ok_all &= agree
            print(f"{n:13s} {lvl} {'agree' if agree else 'DIFFER'}" + ("" if agree else f"  gpu={str(entry[lvl])[:150]} interp={str(interp)[:150]}"))
        report["tests"][n] = entry
    (ROOT / "experiments" / "out" / "ops_gpu.json").write_text(json.dumps(report, indent=1) + "\n")
    print("meta:", (res.get("meta") or "").strip().replace("\n", " | "))
    print("ALL AGREE" if ok_all else "NOT ALL AGREE")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
