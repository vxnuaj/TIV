"""GPU differential check for the VERIFIED TileGym pairs (as scripts/gpu_diff.py).

For each VERIFIED pair, the launch is its witness launch with every allocation filled with varied
contents; if the Lean semantics of P is not `ok` on the filled launch (index buffers, for example), the
witness's own contents are kept. P and Q are sent in generic form (the custom text of v13.5.0 does not
round-trip, bugs/ bug 5), translated to bytecode, compiled by tileiras at -O0 and -O3 for sm_89, and run
on an L4. A pair passes when every GPU run stores the same memory and, for kernels without float
allocations, that memory equals the Lean semantics' result for P.

    .venv/bin/python -I scripts/tilegym_gpu.py prepare
    .venv/bin/python -I scripts/tilegym_gpu.py gpu
    .venv/bin/python -I scripts/tilegym_gpu.py report

Writes experiments/tilegym/gpu/{items.json,gpu_raw.json,results.json,summary.md}.
"""
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import gpu_diff as g6   # noqa: E402

CORPUS = __import__("os").environ.get("CORPUS", "tilegym")   # or "flashinfer"
TG = ROOT / "experiments" / CORPUS
OUT = TG / "gpu"
SRC = ROOT / "experiments" / "out" / CORPUS
EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"



def gpu_header(meta):
    """`NVIDIA L4, <driver>\nBuild <tileiras build>` as one readable line."""
    parts = [x.strip() for x in (meta or "").strip().splitlines() if x.strip()]
    gpu = parts[0].split(",") if parts else ["unknown GPU"]
    line = f"GPU: {gpu[0].strip()}" + (f", driver {gpu[1].strip()}" if len(gpu) > 1 else "")
    if len(parts) > 1:
        line += f". `tileiras` build: `{parts[1].replace('Build ', '')}`"
    return line + "."


def yes_no(v, floatk=False):
    if floatk:
        return "not compared (float results)"
    return {True: "yes", False: "no", None: "not run"}[v]

def lean_run(Pg, L, f):
    f.write_text(json.dumps(L))
    try:
        r = subprocess.run([str(EXE), "run", str(Pg), "--launch", str(f)], capture_output=True, text=True, timeout=1800)
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception as e:
        return {"status": f"error {e!r}"[:200]}


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    items, cache = [], {}
    for d in sorted((TG / "verdicts").iterdir()):
        v = d / "verdict.json"
        if not v.exists():
            continue
        r = json.loads(v.read_text())
        if r.get("status") != "VERIFIED" or not r.get("witness_launch"):
            continue
        k, lvl = d.name.rsplit("_O", 1)
        Pg, Qg = SRC / f"{k}.O0.generic.mlir", SRC / f"{k}.O{lvl}.generic.mlir"
        if k not in cache:
            L = json.loads(json.dumps(r["witness_launch"]))
            for j, a in enumerate(L["allocations"]):
                a["values"] = g6.fill(a["elem"], len(a["values"]), j)
            lf = OUT / f"{k}.launch.json"
            lean = lean_run(Pg, L, lf)
            if lean.get("status") != "ok":
                L = r["witness_launch"]
                lean = lean_run(Pg, L, lf)
            cache[k] = (L, lean)
        L, lean = cache[k]
        spec = [f"grid {L['grid']}"]
        for a in L["args"]:
            if "ptr" in a:
                al = L["allocations"][a["ptr"][0]]
                spec.append(f"buf {g6.BYTES[al['elem']]} {len(al['values'])} " + " ".join(map(str, al["values"])))
            else:
                spec.append(f"int {a['int']}")
        entry = __import__("re").findall(r'sym_name = "([^"]+)"', Pg.read_text().split('"cuda_tile.entry"', 1)[1])[0]
        items.append({"name": d.name, "entry": entry, "spec": "\n".join(spec) + "\n",
                      "irs": {"0": Pg.read_text(), lvl: Qg.read_text()}, "lean": lean,
                      "ptr_allocs": [a["ptr"][0] for a in L["args"] if "ptr" in a],
                      "float": any(a["elem"] in g6.FLOAT_BITS for a in L["allocations"])})
        print(d.name, lean.get("status"), flush=True)
    (OUT / "items.json").write_text(json.dumps(items))
    print(len(items), "items")


def gpu():
    sys.path.insert(0, str(ROOT))
    from infra.modal_gpu_diff import app, run_items
    items = json.loads((OUT / "items.json").read_text())
    send = [{k: it[k] for k in ("name", "entry", "spec", "irs")} for it in items]
    res = {"meta": None, "results": []}
    # one app run per batch of 10 pairs, retried: long calls were cancelled when the Modal client lost
    # its app heartbeat (9 Dec 2026), which stops the whole app
    B = 10
    for i in range(0, len(send), B):
        r = None
        for attempt in range(3):
            try:
                with app.run():
                    r = run_items.remote(send[i:i + B], [0, 3])
                break
            except Exception as e:
                if r is not None:
                    break   # the heartbeat failed after the result came back
                print("batch", i, "attempt", attempt, "failed:", repr(e)[:200], flush=True)
        if r is None:
            raise RuntimeError(f"batch {i} failed three times")
        res["meta"] = r.get("meta")
        res["results"] += r.get("results", [])
        if r.get("error"):
            res["error"] = r["error"]
        print(i + len(send[i:i + B]), "of", len(send), flush=True)
    (OUT / "gpu_raw.json").write_text(json.dumps(res, indent=1))


def mask():
    """For pairs whose GPU runs disagree: run the Lean semantics of P with every unspecified lane set to
    0, 12345, a 16-bit NaN (0x7FC0) and a 32-bit NaN (0x7FC00000); output elements that differ depend on
    unspecified values (views without padding read out of bounds, MD-3) and are excluded. The NaN fills
    matter: an out-of-bounds lane multiplied by a zero weight is 0 for finite fills but NaN for a NaN fill,
    and the GPU returns whatever memory holds there."""
    res = json.loads((OUT / "results.json").read_text())["rows"]
    items = {it["name"]: it for it in json.loads((OUT / "items.json").read_text())}
    masks = json.loads((OUT / "masks.json").read_text()) if (OUT / "masks.json").exists() else {}
    for r in res:
        n = r["pair"]
        if r["gpu_runs_agree"] or (n in masks and "--fresh" not in sys.argv):
            continue
        k = n.rsplit("_O", 1)[0]
        Pg, lf = SRC / f"{k}.O0.generic.mlir", OUT / f"{k}.launch.json"
        mems = []
        for v in (0, 12345, 0x7FC0, 0x7FC00000):
            o = subprocess.run([str(EXE), "run", str(Pg), "--launch", str(lf), "--unspec", str(v)],
                               capture_output=True, text=True, timeout=3600)
            mems.append(json.loads(o.stdout.strip().splitlines()[-1])["memory"])
        masks[n] = [[len(set(col)) == 1 for col in zip(*bufs)] for bufs in zip(*mems)]
        print(n[:60], "elements depending on unspecified values:", sum(not b for m in masks[n] for b in m), flush=True)
        (OUT / "masks.json").write_text(json.dumps(masks))


def report():
    g6.OUT = OUT
    items = {it["name"]: it for it in json.loads((OUT / "items.json").read_text())}
    raw = json.loads((OUT / "gpu_raw.json").read_text())
    masks = json.loads((OUT / "masks.json").read_text()) if (OUT / "masks.json").exists() else {}
    rows, ok = [], 0
    for r in raw["results"]:
        it = items[r["name"]]
        runs = {k: v for k, v in r.items() if k != "name"}
        mems = {k: [l for l in v.splitlines() if not l.startswith("params")] for k, v in runs.items()
                if not v.startswith(("COMPILE_ERROR", "RUN_ERROR", "TRANSLATE_ERROR"))}
        errors = {k: v[:300] for k, v in runs.items() if k not in mems}
        masked = None
        if r["name"] in masks:
            mk = [masks[r["name"]][k] for k in it["ptr_allocs"]]
            mems = {k: [" ".join(x for x, keep in zip(line.split(), m) if keep) for line, m in zip(v, mk)]
                    for k, v in mems.items()}
            masked = sum(not b for m in mk for b in m)
        distinct = {json.dumps(m) for m in mems.values()}
        agree = not errors and len(distinct) == 1
        lean_cmp = None
        if not it["float"] and agree and it["lean"].get("status") == "ok":
            gm = json.loads(next(iter(distinct)))
            lean_cmp = gm == [" ".join(map(str, it["lean"]["memory"][k])) for k in it["ptr_allocs"]]
        passed = agree and lean_cmp is not False
        ok += passed
        same_level = None   # P and Q agree at each tileiras level (differences come from the back end alone)
        if not agree and not errors:
            lv = sorted({k.split("_")[1] for k in mems})
            same_level = all(len({json.dumps(m) for k, m in mems.items() if k.endswith("_" + t)}) == 1 for t in lv)
        rows.append({"pair": r["name"], "pass": passed, "gpu_runs_agree": agree, "lean_matches": lean_cmp,
                     "float": it["float"], "errors": errors, "excluded_unspecified": masked,
                     "p_q_agree_per_tileiras_level": same_level})
    (OUT / "results.json").write_text(json.dumps({"meta": raw.get("meta"), "rows": rows}, indent=1))
    title = "FlashInfer" if os.environ.get("CORPUS", "tilegym") == "flashinfer" else "TileGym"
    lines = [f"# {title}: GPU check of the verified pairs", "", gpu_header(raw.get("meta")), "",
             f"{ok} of {len(rows)} verified pairs pass. A pair passes when every GPU run of P and Q (`tileiras` "
             "-O0 and -O3) stores the same memory and, for kernels without float results, that memory equals the "
             "Lean semantics' result.", "",
             "| Pair | Passes | GPU runs agree | Equals the Lean result |", "|---|---|---|---|"]
    lines += [f"| {x['pair']} | {yes_no(x['pass'])} | {yes_no(x['gpu_runs_agree'])} | "
              f"{yes_no(x['lean_matches'], x['float'])} |" for x in rows]
    (OUT / "summary.md").write_text("\n".join(lines) + "\n")
    print(f"{ok}/{len(rows)} pass")
    for x in rows:
        if not x["pass"]:
            print("FAIL", x["pair"][:80], x["gpu_runs_agree"], x["lean_matches"], list(x["errors"].values())[:1])


if __name__ == "__main__":
    {"prepare": prepare, "gpu": gpu, "mask": mask, "report": report}[sys.argv[1]]()
