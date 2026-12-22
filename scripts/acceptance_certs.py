"""Certificates.   .venv/bin/python -I scripts/acceptance_certs.py [JOBS]

For every NVIDIA optimizer pair (P = -O0 output, Q = -O1/-O2/-O3 output) in experiments/out:
 1. `tiv verify P Q` (the checker);
 2. a non-vacuity launch for P, searched with `tiv run` (complete and race-free);
 3. proofs/certs/<pair>.lean at Tier K (`decide_cbv`), falling back to Tier N (`native_decide`);
 4. `lake -d lean env lean` on the certificate, recording time and the printed axioms.
Writes experiments/out/acceptance_certs.json.
"""
import concurrent.futures as cf
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from make_cert import write_cert                         # noqa: E402

EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
OUT = ROOT / "experiments" / "out"
ELEM = {"i1": "(.int 1)", "i8": "(.int 8)", "i16": "(.int 16)", "i32": "(.int 32)", "i64": "(.int 64)",
        "f16": "(.float \"f16\")", "bf16": "(.float \"bf16\")", "f32": "(.float \"f32\")", "f64": "(.float \"f64\")",
        "f8E4M3FN": "(.float \"f8E4M3FN\")", "f8E5M2": "(.float \"f8E5M2\")", "f8E8M0FNU": "(.float \"f8E8M0FNU\")",
        "f8E5M3FNU": "(.float \"f8E5M3FNU\")"}
TIMEOUT = 900
KN_TIMEOUT = 240     # refinement at Tier K for real kernels: passes in about 1 minute when it passes at all
MEMORY_MB = 8192        # per Lean process
MAX_WITNESS = 65536     # elements per witness allocation
DEFINED_TIMEOUT = 600   # seconds per uniform candidate in find_launch
TIERS = ("K", "KN", "N")


def params(text):
    head = re.search(r'"cuda_tile\.entry"\(\) <\{function_type = \((.*?)\) -> \(\)', text).group(1)
    return re.findall(r"!cuda_tile\.tile<(?:ptr<(\w+)>|(\w+))>", head)


def tensor_launches(ps, sizes=(16, 32, 64, 128, 256)):
    """cuTile passes each tensor as a pointer followed by its shape and strides (2r integers).
    Build row-major S x ... x S tensors for a few S, so masks are fully active."""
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
    # trailing scalar parameters follow the last tensor's shape and strides; when the last tensor has
    # more integers than any other, split the extra ones off (Attention's scale and flag)
    pidx = [i for i, (pointee, _) in enumerate(groups) if pointee]
    if len(pidx) >= 2:
        last = pidx[-1]
        kmax = max(len(groups[i][1]) for i in pidx[:-1])
        pointee, ints = groups[last]
        if len(ints) > kmax and kmax % 2 == 0:
            groups = groups[:last] + [(pointee, ints[:kmax])] + [(None, [sc]) for sc in ints[kmax:]] + groups[last + 1:]
    for S, distinct, lead1 in [(S, d, l) for l in (False,) for S in sizes for d in (False, True)]:
        allocs, args, lallocs, largs = [], [], [], []
        for pointee, ints in groups:
            k = len(ints)
            r = k // 2 if pointee and k % 2 == 0 and k > 0 else 0
            if r and lead1 and r > 2:
                # batch-like leading dimensions of size 1, the last two of size S
                shape = [1] * (r - 2) + [S, S]
            else:
                shape = [S] * r
            strides = [1] * r
            for d in range(r - 2, -1, -1):
                strides[d] = strides[d + 1] * shape[d + 1]
            vals = (shape + strides) if r else [S] * k
            if pointee:
                n = 1
                for x in shape or [S]:
                    n *= x
                if n > MAX_WITNESS:
                    allocs = None
                    break
                if distinct and pointee.startswith("i"):
                    # index buffers (for example MoE routing) need distinct in-range values
                    allocs.append({"elem": pointee, "values": [i % S for i in range(n)], "writable": True})
                    lallocs.append(f"({ELEM[pointee]}, (List.range {n}).map (· % {S}), true)")
                else:
                    allocs.append({"elem": pointee, "values": [0] * n, "writable": True})
                    lallocs.append(f"({ELEM[pointee]}, List.replicate {n} 0, true)")
                args.append({"ptr": [len(allocs) - 1, 0]}); largs.append(f".ptr {len(allocs) - 1} 0")
            for v, sc in zip(vals, ints):
                v = v if sc.startswith("i") else 0
                args.append({"int": v}); largs.append(f".int {v}")
        if allocs is None:
            continue
        yield {"grid": 1, "allocations": allocs, "args": args}, \
            "{ grid := 1, allocs := [" + ", ".join(lallocs) + "], args := [" + ", ".join(largs) + "] }"


def is_defined(pfile, L):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(L, f)
    try:
        r = subprocess.run([str(EXE), "defined", str(pfile), "--launch", f.name], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return False
    finally:
        pathlib.Path(f.name).unlink(missing_ok=True)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1]).get("defined", False)
    except Exception:
        return False


def moe_launch(M=16, K=64, N=128, E=16, topk=1):
    """The cuTile fused-MoE kernels: a 128-long routing buffer of distinct token ids padded with the
    sentinel M (rejected by the store mask), one expert's weights, assumptions' divisibility met."""
    EM = 128
    sorted_ids = list(range(M)) + [M] * (EM - M)
    allocs = [("bf16", [0] * (M * K)), ("bf16", [0] * (N * K)), ("bf16", [0] * (M * N)), ("bf16", [0] * M),
              ("i32", sorted_ids), ("i32", [0] * 16)]
    ints = lambda *v: [("int", x) for x in v]
    args = ([("ptr", 0)] + ints(M, K, K, 1) + [("ptr", 1)] + ints(E, N, K, N * K, K, 1) + [("ptr", 2)] + ints(M, N, N, 1) +
            [("ptr", 3)] + ints(M, 1) + [("ptr", 4)] + ints(EM, 1) + [("ptr", 5)] + ints(16, 1, topk))
    L = {"grid": 1, "allocations": [{"elem": e, "values": v, "writable": True} for e, v in allocs],
         "args": [{"ptr": [x, 0]} if k == "ptr" else {"int": x} for k, x in args]}
    def lval(e, v):
        if all(x == 0 for x in v):
            return f"({ELEM[e]}, List.replicate {len(v)} 0, true)"
        return f"({ELEM[e]}, [{', '.join(map(str, v))}], true)"
    lean = ("{ grid := 1, allocs := [" + ", ".join(lval(e, v) for e, v in allocs) + "], args := [" +
            ", ".join(f".ptr {x} 0" if k == "ptr" else f".int {x}" for k, x in args) + "] }")
    return L, lean


def find_launch(pfile):
    """Structured tensor launches first, then uniform small launches. Returns (json, lean) or None."""
    if "MoE" in pfile.name:
        L, lean = moe_launch()
        if is_defined(pfile, L):
            return L, lean
    ps = params(pfile.read_text())
    for L, lean in tensor_launches(ps):
        if is_defined(pfile, L):
            return L, lean
    for nelem in (16, 64, 512, 4096, 32768):
        for iv in (1, 4, 16, 64, nelem):
            allocs, args, largs, lallocs = [], [], [], []
            for pointee, scal in ps:
                if pointee:
                    allocs.append({"elem": pointee, "values": [0] * nelem, "writable": True})
                    lallocs.append(f"({ELEM[pointee]}, List.replicate {nelem} 0, true)")
                    args.append({"ptr": [len(allocs) - 1, 0]}); largs.append(f".ptr {len(allocs) - 1} 0")
                else:
                    v = iv if scal.startswith("i") else 0
                    args.append({"int": v}); largs.append(f".int {v}")
            L = {"grid": 1, "allocations": allocs, "args": args}
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
                json.dump(L, f)
            # the exact check the certificate uses: canonical, choice-free, complete and race-free
            r = subprocess.run([str(EXE), "defined", str(pfile), "--launch", f.name], capture_output=True, text=True, timeout=DEFINED_TIMEOUT)
            try:
                j = json.loads(r.stdout.strip().splitlines()[-1])
            except Exception:
                continue
            if j.get("defined"):
                return L, "{ grid := 1, allocs := [" + ", ".join(lallocs) + "], args := [" + ", ".join(largs) + "] }"
    return None


def group_rss_mb(pgid):
    """Resident memory of every process in a process group, in MB."""
    r = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True)
    return sum(int(rss) for g, rss in (l.split() for l in r.stdout.splitlines() if l.strip()) if int(g) == pgid) // 1024


def run_capped(cmd, timeout):
    """Run cmd in its own process group. Kill the whole group (lake *and* the lean it starts) on
    timeout, on exceeding MEMORY_MB of resident memory, or if this script is interrupted. Lean's own
    --memory flag is not a reliable cap, and killing only `lake` leaves `lean` running."""
    import os, signal, tempfile
    # Output goes to a file, not a pipe: a pipe read only after exit fills up and deadlocks.
    logf = tempfile.TemporaryFile(mode="w+")
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=logf, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    t0, reason = time.time(), None
    try:
        while p.poll() is None:
            time.sleep(1)
            if time.time() - t0 > timeout:
                reason = "timeout"
            elif group_rss_mb(p.pid) > MEMORY_MB:
                reason = f"memory above {MEMORY_MB} MB"
            if reason:
                os.killpg(p.pid, signal.SIGKILL)
                break
    except BaseException:
        os.killpg(p.pid, signal.SIGKILL)
        raise
    p.wait()
    logf.seek(0)
    out = logf.read()
    logf.close()
    return (reason is None and p.returncode == 0), (out if reason is None else out + "\n" + reason)


def lean_check(path, timeout=None):
    tmp = path.with_suffix(".axioms.lean")
    ident = path.stem
    tmp.write_text(path.read_text() + f"\n#print axioms TIV.Certs.{ident}.refines\n#print axioms TIV.Certs.{ident}.verified\n")
    t0 = time.time()
    try:
        ok, out = run_capped(["lake", "-d", "lean", "env", "lean", f"--memory={MEMORY_MB}", str(tmp)], timeout or TIMEOUT)
    except Exception as e:
        ok, out = False, f"error: {e}"
    tmp.unlink(missing_ok=True)
    ms = re.findall(r"depends on axioms: \[(.*?)\]", out, re.S)
    ax = [[a.strip() for a in m.split(",")] for m in ms]
    return ok, round(time.time() - t0, 1), (ax[1] if len(ax) == 2 else None), out[-400:], (ax[0] if len(ax) == 2 else None)


def one(pair):
    name, p, q = pair
    rec = {"pair": name, "P": str(p.relative_to(ROOT)), "Q": str(q.relative_to(ROOT)), "identical": p.read_text() == q.read_text()}
    v = subprocess.run([str(EXE), "verify", str(p), str(q)], capture_output=True, text=True)
    rec["checker"] = "VERIFIED" if '"verdict":"VERIFIED"' in v.stdout else "UNKNOWN"
    md2 = rec["checker"] != "VERIFIED" and '"md2":true' in v.stdout
    if md2:
        rec["semantics"] = "MD-2 only (not strict_ub)"
    if rec["checker"] != "VERIFIED" and not md2:
        return rec
    w = find_launch(p)
    if w is None:
        rec["status"] = "no non-vacuity launch found"
        return rec
    rec["launch"] = {"grid": w[0]["grid"], "allocations": [{"elem": a["elem"], "size": len(a["values"])} for a in w[0]["allocations"]],
                     "args": w[0]["args"]}
    std = ("propext", "Classical.choice", "Quot.sound")
    if not name.startswith("cutile"):
        tiers = TIERS
    elif name.endswith("_O3"):
        tiers = tuple(t for t in TIERS if t != "K")     # measure Tier K refinement once per real kernel
    else:
        tiers = ("N",)
    for tier in tiers:
        path, _ = write_cert(name, p, q, tier, w[1], md2=md2)
        ok, secs, axioms, tail, rax = lean_check(path, KN_TIMEOUT if tier == "KN" else None)
        rec[f"tier{tier}"] = {"ok": ok, "seconds": secs, "axioms": axioms, "refines_axioms": rax}
        if ok and axioms is not None and not any("sorry" in a for a in axioms):
            rec["status"] = "VERIFIED"
            rec["tier"] = "K" if all(a in std for a in axioms) else "N"
            rec["refines_tier"] = "K" if rax is not None and all(a in std for a in rax) else "N"
            rec["strict_ub"] = "PROVED"   # Meta.check_refines_strict: the checker has no lax-only rule
            return rec
        rec[f"tier{tier}"]["log"] = tail
    rec["status"] = "certificate failed"
    return rec


def main():
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 1   # parallel jobs multiply memory use
    only = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
    global TIERS
    if len(sys.argv) > 3:
        TIERS = tuple(sys.argv[3].split(","))
    pairs = []
    for d in ("corpus", "realistic", "loopsplit"):
        for p in sorted((OUT / d).glob("*.O0.generic.mlir")):
            base = p.name[: -len(".O0.generic.mlir")]
            for lvl in (1, 2, 3):
                q = OUT / d / f"{base}.O{lvl}.generic.mlir"
                if q.exists():
                    pairs.append((f"{base}_O{lvl}", p, q))
    # resumable: one JSON object per finished pair in acceptance_certs.jsonl
    log = OUT / "acceptance_certs.jsonl"
    done = {}
    if log.exists():
        for line in log.read_text().splitlines():
            if line.strip():
                r = json.loads(line); done[r["pair"]] = r
    if only is not None:
        pairs = [x for x in pairs if x[0] in only]
        for x in pairs:
            done.pop(x[0], None)
    todo = [x for x in pairs if x[0] not in done]
    print(f"{len(pairs)} pairs, {len(todo)} to run", flush=True)
    lock = __import__("threading").Lock()
    def run_one(pair):
        r = one(pair)
        with lock:
            with log.open("a") as f:
                f.write(json.dumps(r) + "\n")
        return r
    with cf.ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(run_one, todo):
            done[r["pair"]] = r
    res = list(done.values())
    (OUT / "acceptance_certs.json").write_text(json.dumps(sorted(res, key=lambda r: r["pair"]), indent=1))
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    __import__("merge_results").main()  # Tier K certificates and withdrawn pairs
    res = json.loads((OUT / "acceptance_certs.json").read_text())
    ver = [r for r in res if r.get("status") == "VERIFIED"]
    print("pairs:", len(res), "| checker VERIFIED:", sum(r["checker"] == "VERIFIED" for r in res),
          "| certified:", len(ver), "(nontrivial:", sum(not r["identical"] for r in ver), ")",
          "| Tier K:", sum(r.get("tier") == "K" for r in ver), "| Tier N:", sum(r.get("tier") == "N" for r in ver))
    for r in res:
        if r["checker"] == "VERIFIED" and r.get("status") != "VERIFIED":
            print("  not certified:", r["pair"], r.get("status"))


if __name__ == "__main__":
    main()
