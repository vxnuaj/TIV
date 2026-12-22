"""Verdicts for every TileGym pair (P = -O0, Q = -O1, -O2, -O3).

For each harvested kernel: import and type check of -O0 (`tiv check`); a fixed-shape contract
pinned to the first launch on which P is defined (`acceptance_certs.find_launch`, as scripts/pin_contract.py);
then `tiv verify` (scripts/tiv_cli.verify) on each level, with Tier N certificates only
(TILEPROOF_TIERS=N; Tier K is scripts/tilegym_tierk.py). Results append to experiments/tilegym/verdicts.jsonl,
which makes the run resumable. One Lean process at a time.

    .venv/bin/python -I scripts/tilegym_verify.py [--only KERNEL,...] [--functions FUNCTION,...]
"""
import json
import os
import pathlib
import re
import sys
import time

os.environ.setdefault("TILEPROOF_TIERS", "N")
os.environ.setdefault("TILEPROOF_REFUTE_TIMEOUT", "180")
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import acceptance_certs as pc       # noqa: E402
import tiv_cli as cli     # noqa: E402
pc.DEFINED_TIMEOUT = 30
# witness allocations up to 512 Ki elements: specializations with long fixed tiles (an FP8 GEMM's 7168-wide K, a KKT
# kernel's 16-head layout) have no defined launch below that (19 Dec 2026 witness analysis)
pc.MAX_WITNESS = int(os.environ.get("TILEGYM_MAX_WITNESS", "524288"))
WITNESS_BUDGET = int(os.environ.get("TILEGYM_WITNESS_BUDGET", "900"))   # seconds of witness search per kernel function, over its candidates

CORPUS = os.environ.get("CORPUS", "tilegym")   # or "flashinfer"
SRC = ROOT / "experiments" / "out" / CORPUS
DST = ROOT / "experiments" / CORPUS
LOG = DST / "verdicts.jsonl"
CONTRACTS = ROOT / "experiments" / "contracts" / CORPUS


def contract_from_launch(p, L):
    ps = pc.params(p.read_text())
    allocs = [{"id": f"A{i}", "element_type": a["elem"], "element_count": len(a["values"]), "alignment_bytes": 16,
               "writable": a["writable"]} for i, a in enumerate(L["allocations"])]
    args = []
    for i, (a, (pointee, scal)) in enumerate(zip(L["args"], ps)):
        if "ptr" in a:
            args.append({"index": i, "kind": "pointer", "allocation": f"A{a['ptr'][0]}", "element_offset": a["ptr"][1]})
        elif scal.startswith("i"):
            w = int(scal[1:]); v = a["int"] % (2 ** w)
            sv = v - 2 ** w if v >= 2 ** (w - 1) else v
            args.append({"index": i, "kind": "integer", "type": scal, "signed_min": sv, "signed_max": sv})
        else:
            args.append({"index": i, "kind": "float", "type": scal, "bits": 0})
    entry = re.findall(r'"cuda_tile.entry"\(\).*?sym_name = "([^"]+)"', p.read_text())[0]
    return {"schema_version": 1, "tile_ir_version": "13.5", "entry": entry, "grid": [L["grid"], 1, 1],
            "allocations": allocs, "arguments": args, "relations": []}


def shaped_launches(p, ps):
    """More candidate launches for TileGym kernels. First, batch-1 shapes [1]*(r-2) + [s, s] for s in
    16..128. Then, since cuTile specializations fix tile and block sizes as
    constants (`_I1024_` in the entry name), and kernels often load whole rows of that length, so a
    square S x S tensor is out of bounds. Tensors of rank r get shapes [s]*(r-1) + [c] and [c]*r for
    each such constant c, with row-major strides; scalars take s. Allocations stay within MAX_WITNESS."""
    # the constants come from the entry's own name: file names are cut at 150 characters
    name = entry_name(p)
    consts = sorted({int(x) for x in re.findall(r"_I(\d+)", name) if 16 <= int(x) <= 8192})
    groups, i = [], 0
    while i < len(ps):
        if ps[i][0]:
            j = i + 1
            while j < len(ps) and not ps[j][0]:
                j += 1
            groups.append((ps[i][0], [ps[k][1] for k in range(i + 1, j)]))
            i = j
        else:
            groups.append((None, [ps[i][1]]))
            i += 1
    plan = [(s, "lead1", None) for s in (16, 32, 64, 128)] + \
        [(s, mode, c) for c in consts for s, mode in ((1, "last"), (16, "last"), (c, "all"), (2, "last"))]
    if consts:   # batch-1 shapes at the largest constant, runtime scalars 1, integer index buffers monotone
        top = (max(consts) + 15) // 16 * 16
        plan += [(top, "lead1s", None), (top, "lead1m", None)]
    for s, mode, c in plan:
        if True:
            allocs, args, lallocs, largs, ok = [], [], [], [], True
            for pointee, ints in groups:
                k = len(ints)
                r = k // 2 if pointee and k % 2 == 0 and k > 0 else 0
                if mode in ("lead1", "lead1s", "lead1m"):   # batch-like leading dimensions of size 1 (as in the Tier K witness shrink)
                    shape = [1] * (r - 2) + [s] * min(r, 2)
                else:
                    shape = ([c] * r) if mode == "all" else ([s] * (r - 1) + [c] if r else [])
                strides = [1] * r
                for d in range(r - 2, -1, -1):
                    strides[d] = strides[d + 1] * shape[d + 1]
                vals = (shape + strides) if r else [1 if mode in ("lead1s", "lead1m") else s] * k
                if pointee:
                    n = 1
                    for x in shape or [c or s]:
                        n *= x
                    if n > pc.MAX_WITNESS:
                        ok = False
                        break
                    if mode == "lead1m" and r == 1 and pointee in ("i32", "i64"):   # offsets 0, 16, 32, ...
                        allocs.append({"elem": pointee, "values": [16 * i for i in range(n)], "writable": True})
                        lallocs.append(f"({pc.ELEM[pointee]}, (List.range {n}).map (· * 16), true)")
                    else:
                        allocs.append({"elem": pointee, "values": [0] * n, "writable": True})
                        lallocs.append(f"({pc.ELEM[pointee]}, List.replicate {n} 0, true)")
                    args.append({"ptr": [len(allocs) - 1, 0]}); largs.append(f".ptr {len(allocs) - 1} 0")
                for v, sc in zip(vals, ints):
                    v = v if sc.startswith("i") else 0
                    args.append({"int": v}); largs.append(f".int {v}")
            if ok:
                yield {"grid": 1, "allocations": allocs, "args": args}, \
                    "{ grid := 1, allocs := [" + ", ".join(lallocs) + "], args := [" + ", ".join(largs) + "] }"


def uniform_launches(ps):
    """The uniform candidates of acceptance_certs.find_launch: every buffer n zeros, every integer iv."""
    for nelem in (16, 64, 512, 4096, 32768):
        for iv in (1, 4, 16, 64, nelem):
            allocs, args, largs, lallocs = [], [], [], []
            for pointee, scal in ps:
                if pointee:
                    allocs.append({"elem": pointee, "values": [0] * nelem, "writable": True})
                    lallocs.append(f"({pc.ELEM[pointee]}, List.replicate {nelem} 0, true)")
                    args.append({"ptr": [len(allocs) - 1, 0]}); largs.append(f".ptr {len(allocs) - 1} 0")
                else:
                    v = iv if scal.startswith("i") else 0
                    args.append({"int": v}); largs.append(f".int {v}")
            yield {"grid": 1, "allocations": allocs, "args": args}, \
                "{ grid := 1, allocs := [" + ", ".join(lallocs) + "], args := [" + ", ".join(largs) + "] }"


def false_assume(k):
    """A top-level `assume div_by<n>` on an integer constant not divisible by n (bugs/, bug 4): every
    execution reaches it, and a false assume is undefined behavior, so no launch can be a witness."""
    t = (SRC / f"{k}.O0.mlir").read_text()
    consts = {m.group(1): int(m.group(2)) for m in re.finditer(r"(%\w+) = constant <i\d+: (-?\d+)> : tile<i\d+>", t)}
    for m in re.finditer(r"^    (%\w+) = assume div_by<(\d+)>, (%\w+)", t, re.M):
        if m.group(3) in consts and consts[m.group(3)] % int(m.group(2)) != 0:
            return f"assume div_by<{m.group(2)}> on the constant {consts[m.group(3)]}"
    return None


def entry_name(p):
    """The entry's symbol, which carries every specialization constant (`_I1024_`)."""
    m = re.findall(r'"cuda_tile.entry"\(\).*?sym_name = "([^"]+)"', p.read_text(), re.S)
    return m[0] if m else p.name


DT = {"float32": "f32", "bfloat16": "bf16", "float16": "f16", "int32": "i32", "int64": "i64",
      "float8_e4m3fn": "f8E4M3FN", "int8": "i8", "bool": "i1"}
PROBE = [ROOT / "experiments" / "probe13" / g / "launches.jsonl" for g in ("l4", "sm120")] + [DST / "launches.jsonl"]


def entry_kinds(p):
    """Argument kinds from the entry's name, in the order of the launch records: ("A", rank) for a tensor,
    ("S", type) for a runtime scalar, ("C",) for a constant (in the record, not a kernel parameter); None when
    the kernel takes a list argument."""
    kinds = []
    for t in re.sub(r"^.*?_Kt\d+_", "", entry_name(p)).split("_"):
        if t.startswith("A") and t[1:2].isdigit():
            kinds.append(("A", int(t[1])))
        elif t.startswith("S"):
            kinds.append(("S", t[1:]))
        elif t.startswith("Li"):
            return None
        elif t[:1] in "IFB":
            kinds.append(("C",))
    return kinds


def spec_launch(sp, ps):
    """A launch on one tile block from a list of [element type, shape] (a zero-filled contiguous tensor) and
    ["int", value] (a scalar); None when it does not match the parameters."""
    allocs, args, lallocs, largs = [], [], [], []
    for kind, v in sp:
        if kind == "int":
            args.append({"int": v}); largs.append(f".int {v}")
            continue
        n = 1
        for x in v:
            n *= x
        st = [1] * len(v)
        for d in range(len(v) - 2, -1, -1):
            st[d] = st[d + 1] * v[d + 1]
        allocs.append({"elem": kind, "values": [0] * n, "writable": True})
        lallocs.append(f"({pc.ELEM[kind]}, List.replicate {n} 0, true)")
        args.append({"ptr": [len(allocs) - 1, 0]}); largs.append(f".ptr {len(allocs) - 1} 0")
        for x in v + st:
            args.append({"int": x}); largs.append(f".int {x}")
    if len(args) != len(ps) or any(("ptr" in a) != bool(q[0]) for a, q in zip(args, ps)):
        return None
    return {"grid": 1, "allocations": allocs, "args": args}, \
        "{ grid := 1, allocs := [" + ", ".join(lallocs) + "], args := [" + ", ".join(largs) + "] }"


def shrink(p, ps, spec, c):
    """Halve tensor dimensions while the kernel stays defined, to keep the witness and its certificate small."""
    changed = True
    while changed:
        changed = False
        for item in spec:
            if item[0] == "int":
                continue
            for d in range(len(item[1])):
                while item[1][d] > 1:
                    old = item[1][d]
                    item[1][d] = old // 2
                    c2 = spec_launch(spec, ps)
                    if c2 is not None and pc.is_defined(p, c2[0]):
                        c, changed = c2, True
                    else:
                        item[1][d] = old
                        break
    return c


def real_launches(p, ps):
    """Launches from the argument records of TileGym's own test runs (launch log, and the cuTile 1.9.0
    harvest's), for this exact specialization (its hash), on one tile block, then shrunk."""
    import struct
    h = p.name.split(".")[0][-10:]
    kinds = entry_kinds(p)
    if kinds is None:
        return
    for f in PROBE:
        if not f.exists():
            continue
        for line in f.read_text().splitlines():
            rec = json.loads(line)
            if rec.get("hash") != h or len(kinds) != len(rec["args"]):
                continue
            spec = []
            for k, a in zip(kinds, rec["args"]):
                if k[0] == "C":
                    continue
                if k[0] == "A":
                    if a.get("kind") != "tensor" or a["dtype"] not in DT:
                        spec = None
                        break
                    spec.append([DT[a["dtype"]], list(a["shape"])])
                elif a.get("kind") == "float":
                    spec.append(["int", struct.unpack("<I", struct.pack("<f", a["value"]))[0] if k[1] == "f32" else 0])
                else:
                    spec.append(["int", int(a["value"]) % (1 << 32)])
            if spec is None:
                continue

            def total(sp):
                n = 0
                for item in sp:
                    if item[0] != "int":
                        m = 1
                        for x in item[1]:
                            m *= x
                        n += m
                return n
            # records of large test shapes: first try every leading dimension 1 (one row or batch; fixed
            # column counts stay), then halve the largest dimension value everywhere it occurs (which keeps
            # equal dimensions of different tensors equal) until the launch fits the witness cap
            if total(spec) > pc.MAX_WITNESS:
                for ld in (1, 16):   # 16 for dimensions with `div_by<16>`
                    lead = [[k, [min(x, ld) for x in v[:-1]] + v[-1:]] if k != "int" else [k, v] for k, v in spec]
                    c = spec_launch(lead, ps) if total(lead) <= pc.MAX_WITNESS else None
                    if c is not None and pc.is_defined(p, c[0]):
                        yield shrink(p, ps, lead, c)
                        return
            while total(spec) > pc.MAX_WITNESS:
                v = max(x for item in spec if item[0] != "int" for x in item[1])
                if v <= 1:
                    break
                for item in spec:
                    if item[0] != "int":
                        item[1] = [x // 2 if x == v else x for x in item[1]]
            c = spec_launch(spec, ps)
            if c is None or not pc.is_defined(p, c[0]):
                continue
            yield shrink(p, ps, spec, c)
            return


SWEEP_MAX = 1024


def sweep_launches(p, ps):
    """A last resort for GEMM-like kernels whose operands have different tile-sized shapes ([1, 512, 128] against
    [1, 256, 512]): every tensor's last two dimensions range over the kernel's three largest tile constants (rounded up to 16),
    leading dimensions and runtime scalars are 1; at most SWEEP_MAX combinations, smallest first."""
    import itertools
    kinds = entry_kinds(p)
    if kinds is None:
        return
    # the three largest tile constants
    consts = sorted({(int(x) + 15) // 16 * 16 for x in re.findall(r"_I(\d+)", entry_name(p)) if 16 <= int(x) <= 8192})[-3:]
    ts = [k for k in kinds if k[0] == "A"]
    free = sum(min(k[1], 2) for k in ts)
    if not consts or not ts or len(consts) ** free > SWEEP_MAX:
        return
    elems = [q[0] for q in ps if q[0]]
    combos = sorted(itertools.product(consts, repeat=free), key=sum)
    for combo in combos:
        it, spec, ti = iter(combo), [], 0
        for k in kinds:
            if k[0] == "C":
                continue
            if k[0] == "A":
                r = k[1]
                spec.append([elems[ti], [1] * (r - 2) + [next(it) for _ in range(min(r, 2))]]); ti += 1
            else:
                spec.append(["int", 1])
        c = spec_launch(spec, ps)
        if c is not None and pc.is_defined(p, c[0]):
            yield shrink(p, ps, spec, c)
            return


def find_launch(p, deadline):
    """acceptance_certs.find_launch's candidates (square tensor launches, then uniform ones), then the
    shaped launches above, each checked by `tiv defined` (Meta.definedC), within the deadline."""
    ps = pc.params(p.read_text())
    cands = list(shaped_launches(p, ps)) + list(pc.tensor_launches(ps)) + list(uniform_launches(ps))
    # smallest total allocation first: small witnesses keep evaluation and certificates cheap
    cands.sort(key=lambda c: sum(len(a["values"]) for a in c[0]["allocations"]))
    import itertools
    # then the shrunk launches of the real test runs (checked as they are built, so only if needed)
    for L, lean in itertools.chain(cands, real_launches(p, ps), sweep_launches(p, ps)):
        if time.time() > deadline:
            return None
        if pc.is_defined(p, L):
            return L, lean
    return None


def main():
    only = set(sys.argv[sys.argv.index("--only") + 1].split(",")) if "--only" in sys.argv else None
    done = set()
    if LOG.exists():
        for line in LOG.read_text().splitlines():
            if line.strip():
                r = json.loads(line); done.add((r["kernel"], r.get("level")))
    CONTRACTS.mkdir(parents=True, exist_ok=True)
    # one specialization per kernel function (scripts/tilegym_select.py)
    funcs = set(sys.argv[sys.argv.index("--functions") + 1].split(",")) if "--functions" in sys.argv else None
    if only:
        groups = {k: [k] for k in sorted(only)}
    else:
        groups = json.loads((DST / "selected.json").read_text())["selected"]
        if funcs:   # these kernel functions only, with all their selected specializations
            groups = {f: ks for f, ks in groups.items() if f in funcs}
    print(len(groups), "kernel functions", flush=True)

    def log(rec):
        with LOG.open("a") as f:
            f.write(json.dumps(rec) + "\n")

    for fn, cands in groups.items():
        if any((c, None) in done or all((c, l) in done for l in (1, 2, 3)) for c in cands):
            continue
        k, p, w, tried = None, None, None, []
        deadline = time.time() + WITNESS_BUDGET
        for c in cands:
            if time.time() > deadline and k is not None:
                tried.append({"kernel": c, "status": "SKIPPED", "reason": "witness search budget spent"})
                continue
            pc_ = SRC / f"{c}.O0.generic.mlir"
            if not pc_.exists() or pc_.read_text().startswith("// rc="):
                tried.append({"kernel": c, "status": "OPTIMIZER_FAILED"})
                continue
            _, o = cli.tp("check", pc_)
            st = cli.last_json(o) or {"status": "INVALID_INPUT", "stage": "import", "reason": o[-300:]}
            if st["status"] != "OK":
                tried.append({"kernel": c, "status": st["status"], "stage": st.get("stage"), "reason": st.get("reason", "")[:600]})
                continue
            fa = false_assume(c)
            wc = None if fa else find_launch(pc_, deadline)
            tried.append({"kernel": c, "status": "OK", "launch": wc is not None, **({"false_assume": fa} if fa else {})})
            if k is None or (w is None and wc is not None):
                k, p, w = c, pc_, wc
            if wc is not None:
                break
        if k is None:
            t = tried[0]
            log({"function": fn, "kernel": t["kernel"], "level": None, **{x: t.get(x) for x in ("status", "stage", "reason")}, "tried": tried})
            print(fn, t["status"], t.get("stage"), (t.get("reason") or "")[:120], flush=True)
            continue
        cpath = CONTRACTS / f"{k}.json"
        if w is not None:
            cpath.write_text(json.dumps(contract_from_launch(p, w[0]), indent=1))
        seen = {}   # optimizer output text -> record of the level that produced it first
        for lvl in (1, 2, 3):
            if (k, lvl) in done:
                continue
            q = SRC / f"{k}.O{lvl}.generic.mlir"
            rec = {"function": fn, "kernel": k, "level": lvl, "tried": tried, "identical": q.exists() and q.read_text() == p.read_text()}
            qt = q.read_text() if q.exists() else None
            if qt in seen:   # the same pair as an earlier level: same verdict
                prev = seen[qt]
                rec.update({x: prev.get(x) for x in ("status", "kind", "reason", "tier", "axioms", "source_safe", "checker", "checker_reason")})
                rec["same_as_level"] = prev["level"]
                log(rec)
                print(k, lvl, rec["status"], "(same output as -O%d)" % prev["level"], flush=True)
                continue
            if not q.exists() or q.read_text().startswith("// rc="):
                rec.update(status="OPTIMIZER_FAILED", reason=(SRC / f"{k}.O{lvl}.stderr.txt").read_text()[-400:])
            elif w is None:
                _, vo = cli.tp("verify", p, q)
                v = cli.last_json(vo) or {}
                fa = [t["false_assume"] for t in tried if t.get("false_assume")]
                rec.update(status="UNKNOWN", checker=v.get("verdict"), checker_reason=v.get("reason", "")[:400],
                           reason="no launch found on which P is defined (non-vacuity witness)"
                           + (f"; the source is undefined on every launch: {fa[0]} (bugs/, bug 4)" if fa else ""))
            else:
                t1 = time.time()
                try:
                    r = cli.verify(p, q, cpath, DST / "verdicts" / f"{k}_O{lvl}")
                    rec.update(status=r["status"], kind=r.get("kind"), reason=r.get("reason", "")[:600], tier=r.get("tier"),
                               axioms=r.get("axioms"), source_safe=r.get("source_safe"))
                except Exception as e:
                    rec.update(status="ERROR", reason=repr(e)[:600])
                rec["seconds"] = round(time.time() - t1, 1)
            log(rec)
            if qt is not None:
                seen[qt] = rec
            print(k, lvl, rec["status"], rec.get("tier"), rec.get("seconds"), (rec.get("reason") or "")[:100], flush=True)


if __name__ == "__main__":
    main()
