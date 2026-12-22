"""GPU checkpoint: differential tests on an NVIDIA L4 for the spec §8.2 acceptance pairs and
the flagship demo.

For each pair (P = -O0 source, Q = the optimizer output at -On), the launch is the pair's
witness launch with every allocation refilled with varied contents. `source_safe` proves P defined
on every admitted launch whatever the contents, so the filled launch is admitted and P is defined
on it. Both P and Q are compiled by tileiras at -O0 and -O3 and run on the GPU. The check passes when
    * every GPU run of P and of Q stores the same final memory, and
    * for kernels without float allocations, that memory equals the Lean semantics' result for P
      (`tiv run`, canonical oracle).
Writes experiments/optimizer/evaluation/gpu_diff/results.json and summary.md.

    .venv/bin/python -I scripts/gpu_diff.py prepare   # local: launches and Lean results
    .venv/bin/python -I scripts/gpu_diff.py gpu       # Modal L4 (ask the owner first)
    .venv/bin/python -I scripts/gpu_diff.py report    # local: compare and summarize
    .venv/bin/python -I scripts/gpu_diff.py prepare-rest; ... gpu rest   # every other certified
        pair of the acceptance batch, on its Lean-proved witness launch (scripts/acceptance_certs.find_launch)
        with the contents unchanged, since those pairs have no source_safe contract

`report` merges both runs.

    .venv/bin/python -I scripts/gpu_diff.py mask      # for pairs whose GPU runs disagree: run the
        Lean semantics of P with every unspecified lane (MD-3) set to 0 and then to 12345; output
        elements that differ depend on unspecified values and are excluded from the comparison
"""
import json, pathlib, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments/optimizer/evaluation/gpu_diff"
ACC = ROOT / "experiments/optimizer/evaluation/acceptance"
EXE = ROOT / "lean/.lake/build/bin/tiv"
BYTES = {"i1": 1, "i8": 1, "i16": 2, "i32": 4, "i64": 8, "f16": 2, "bf16": 2, "f32": 4, "f64": 8,
         "f8E4M3FN": 1, "f8E5M2": 1, "f8E8M0FNU": 1, "f8E5M3FNU": 1}
FLOAT_BITS = {"f32": [0x3F800000, 0x40000000, 0xBF000000, 0x3E800000, 0x40400000, 0xC0800000, 0x3F400000],
              "f16": [0x3C00, 0x4000, 0xB800, 0x3400, 0x4200, 0xC400, 0x3A00],
              "bf16": [0x3F80, 0x4000, 0xBF00, 0x3E80, 0x4040, 0xC080, 0x3F40],
              "f64": [0x3FF0000000000000, 0x4000000000000000, 0xBFE0000000000000],
              "f8E4M3FN": [0x38, 0x40, 0xB0, 0x30, 0x44, 0xC8, 0x34], "f8E5M2": [0x3C, 0x40, 0xB8, 0x34, 0x42, 0xC4, 0x3A]}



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

def fill(elem, n, salt):
    if elem in FLOAT_BITS:
        b = FLOAT_BITS[elem]
        return [b[(i + salt) % len(b)] for i in range(n)]
    w = int(elem[1:])
    if w == 1:
        return [(i + salt) % 2 for i in range(n)]
    return [((i * 7 + 3 + salt) % 23) - 11 & ((1 << w) - 1) for i in range(n)]


def pairs():
    rows = [json.loads(l) for l in (ACC / "results.jsonl").read_text().splitlines() if l.strip()]
    out = []
    for r in rows:
        if r["status"] != "VERIFIED":
            continue
        d = ACC / r["pair"]
        k, lvl = r["pair"].rsplit("_O", 1)
        sub = "realistic" if k.startswith("cutile_") else "corpus"
        out.append({"pair": r["pair"], "dir": d, "P": ROOT / f"experiments/out/{sub}/{k}.O0.mlir",
                    "Q": ROOT / f"experiments/out/{sub}/{k}.O{lvl}.mlir", "Pg": d / "before.mlir", "lvl": int(lvl)})
    dd = ROOT / "experiments/optimizer/demo/out/optimized"
    if (dd / "verdict.json").exists():
        out.append({"pair": "flagship_O3", "dir": dd, "P": ROOT / "experiments/out/demo/flagship.O0.mlir",
                    "Q": ROOT / "experiments/out/demo/flagship.O3.mlir", "Pg": dd / "before.mlir", "lvl": 3})
    return out


def entry_of(text):
    import re
    return re.findall(r"entry @([\w$.]+)\(", text)[0]


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    items = []
    for i, p in enumerate(pairs()):
        L = json.loads((p["dir"] / "verdict.json").read_text())["witness_launch"]
        for j, a in enumerate(L["allocations"]):
            a["values"] = fill(a["elem"], len(a["values"]), i + j)
        lf = OUT / f"{p['pair']}.launch.json"
        lf.write_text(json.dumps(L))
        r = subprocess.run([str(EXE), "run", str(p["Pg"]), "--launch", str(lf)], capture_output=True, text=True, timeout=1800)
        lean = json.loads(r.stdout.strip().splitlines()[-1])
        spec = [f"grid {L['grid']}"]
        for a in L["args"]:
            if "ptr" in a:
                al = L["allocations"][a["ptr"][0]]
                spec.append(f"buf {BYTES[al['elem']]} {len(al['values'])} " + " ".join(map(str, al["values"])))
            else:
                spec.append(f"int {a['int']}")
        ptrs = [a["ptr"][0] for a in L["args"] if "ptr" in a]
        items.append({"name": p["pair"], "entry": entry_of(p["P"].read_text()), "spec": "\n".join(spec) + "\n",
                      "irs": {"0": p["P"].read_text(), str(p["lvl"]): p["Q"].read_text()},
                      "lean": lean, "ptr_allocs": ptrs,
                      "float": any(a["elem"] in FLOAT_BITS for a in L["allocations"])})
        print(p["pair"], lean["status"], flush=True)
    (OUT / "items.json").write_text(json.dumps(items))
    print(len(items), "items")


def item_for(name, L, Pc, Qc, lvl, Pg, lean=None):
    if lean is None:
        r = subprocess.run([str(EXE), "run", str(Pg), "--launch", str(OUT / f"{name}.launch.json")],
                           capture_output=True, text=True, timeout=3600)
        lean = json.loads(r.stdout.strip().splitlines()[-1])
    spec = [f"grid {L['grid']}"]
    for a in L["args"]:
        if "ptr" in a:
            al = L["allocations"][a["ptr"][0]]
            spec.append(f"buf {BYTES[al['elem']]} {len(al['values'])} " + " ".join(map(str, al["values"])))
        else:
            spec.append(f"int {a['int']}")
    return {"name": name, "entry": entry_of(Pc.read_text()), "spec": "\n".join(spec) + "\n",
            "irs": {"0": Pc.read_text(), str(lvl): Qc.read_text()}, "lean": lean,
            "ptr_allocs": [a["ptr"][0] for a in L["args"] if "ptr" in a],
            "float": any(a["elem"] in FLOAT_BITS for a in L["allocations"])}


def prepare_rest():
    sys.path.insert(0, str(ROOT / "scripts"))
    import acceptance_certs as pc
    done = {it["name"] for it in json.loads((OUT / "items.json").read_text())}
    items, cache = [], {}   # P, its witness launch and its Lean result are the same at every level
    for r in json.load(open(ROOT / "experiments/out/acceptance_certs.json")):
        if not r.get("tier") or r["pair"] in done:
            continue
        Pg, Qg = ROOT / r["P"], ROOT / r["Q"]
        if r["P"] not in cache:
            cache[r["P"]] = [pc.find_launch(Pg)[0], None]
        L = cache[r["P"]][0]
        (OUT / f"{r['pair']}.launch.json").write_text(json.dumps(L))
        lvl = int(r["pair"].rsplit("_O", 1)[1])
        it = item_for(r["pair"], L, pathlib.Path(str(Pg).replace(".generic.mlir", ".mlir")),
                      pathlib.Path(str(Qg).replace(".generic.mlir", ".mlir")), lvl, Pg, cache[r["P"]][1])
        cache[r["P"]][1] = it["lean"]
        items.append(it)
        print(r["pair"], it["lean"]["status"], flush=True)
    (OUT / "items_rest.json").write_text(json.dumps(items))
    print(len(items), "items")


def gpu(which=""):
    sys.path.insert(0, str(ROOT))
    from infra.modal_gpu_diff import app, run_items
    suffix = "_rest" if which == "rest" else ""
    items = json.loads((OUT / f"items{suffix}.json").read_text())
    send = [{k: it[k] for k in ("name", "entry", "spec", "irs")} for it in items]
    with app.run():
        res = run_items.remote(send, [0, 3])
    (OUT / f"gpu_raw{suffix}.json").write_text(json.dumps(res, indent=1))
    print(res.get("meta"), res.get("error", ""))


UNSPEC = (0, 12345)


def mask():
    rows = json.loads((OUT / "results.json").read_text())["rows"]
    names = [x["pair"] for x in rows if not x["gpu_runs_agree"]]
    pg = {}
    for p in pairs():
        pg[p["pair"]] = p["Pg"]
    for r in json.load(open(ROOT / "experiments/out/acceptance_certs.json")):
        pg.setdefault(r["pair"], ROOT / r["P"])
    masks, cache = {}, {}
    if (OUT / "masks.json").exists():
        masks = json.loads((OUT / "masks.json").read_text())
    for n in names:
        if n in masks:
            continue
        key = (str(pg[n]), (OUT / f"{n}.launch.json").read_text())
        if key not in cache:
            mems = []
            for v in UNSPEC:
                r = subprocess.run([str(EXE), "run", str(pg[n]), "--launch", str(OUT / f"{n}.launch.json"), "--unspec", str(v)],
                                   capture_output=True, text=True, timeout=3600)
                mems.append(json.loads(r.stdout.strip().splitlines()[-1])["memory"])
            cache[key] = [[a == b for a, b in zip(x, y)] for x, y in zip(*mems)]
        masks[n] = cache[key]
        dep = sum(not b for m in masks[n] for b in m)
        print(n, "elements depending on unspecified values:", dep, flush=True)
        (OUT / "masks.json").write_text(json.dumps(masks))


def report():
    items = {it["name"]: it for it in json.loads((OUT / "items.json").read_text())}
    raw = json.loads((OUT / "gpu_raw.json").read_text())
    if (OUT / "gpu_raw_rest.json").exists():
        items.update({it["name"]: it for it in json.loads((OUT / "items_rest.json").read_text())})
        raw["results"] += json.loads((OUT / "gpu_raw_rest.json").read_text())["results"]
    masks = json.loads((OUT / "masks.json").read_text()) if (OUT / "masks.json").exists() else {}
    rows, ok = [], 0
    for r in raw["results"]:
        it = items[r["name"]]
        runs = {k: v for k, v in r.items() if k != "name"}
        mems = {k: [l for l in v.splitlines() if not l.startswith("params")] for k, v in runs.items()
                if not v.startswith(("COMPILE_ERROR", "RUN_ERROR", "TRANSLATE_ERROR"))}
        errors = {k: v[:200] for k, v in runs.items() if k not in mems}
        masked = None
        if r["name"] in masks:
            m = [masks[r["name"]][k] for k in it["ptr_allocs"]]
            mems = {k: [" ".join(x for x, keep in zip(line.split(), mk) if keep) for line, mk in zip(v, m)]
                    for k, v in mems.items()}
            masked = sum(not b for mk in m for b in mk)
        distinct = {json.dumps(mm) for mm in mems.values()}
        gpu_agree = not errors and len(distinct) == 1
        lean_cmp = None
        if not it["float"] and gpu_agree and it["lean"]["status"] == "ok":
            gm = json.loads(next(iter(distinct)))
            lm = [" ".join(map(str, it["lean"]["memory"][k])) for k in it["ptr_allocs"]]
            lean_cmp = gm == lm
        passed = gpu_agree and lean_cmp is not False
        ok += passed
        rows.append({"pair": r["name"], "pass": passed, "gpu_runs_agree": gpu_agree, "lean_matches": lean_cmp,
                     "float": it["float"], "errors": errors, "runs": sorted(runs),
                     "excluded_unspecified": masked})
    (OUT / "results.json").write_text(json.dumps({"meta": raw.get("meta"), "rows": rows}, indent=1))
    lines = ["# GPU check of the optimizer pairs", "", gpu_header(raw.get("meta")), "",
             f"{ok} of {len(rows)} pairs pass. A pair passes when every GPU run of P and Q (`tileiras` -O0 and -O3) "
             "stores the same memory and, for kernels without float results, that memory equals the Lean "
             "semantics' result.", "",
             "| Pair | Passes | GPU runs agree | Equals the Lean result |", "|---|---|---|---|"]
    for x in rows:
        lines.append(f"| {x['pair']} | {yes_no(x['pass'])} | {yes_no(x['gpu_runs_agree'])} | "
                     f"{yes_no(x['lean_matches'], x['float'])} |")
    (OUT / "summary.md").write_text("\n".join(lines) + "\n")
    print(f"{ok}/{len(rows)} pass")
    for x in rows:
        if not x["pass"]:
            print("FAIL", x["pair"], x["gpu_runs_agree"], x["lean_matches"], x["errors"])


if __name__ == "__main__":
    {"prepare": prepare, "prepare-rest": prepare_rest, "mask": mask, "gpu": lambda: gpu(sys.argv[2] if len(sys.argv) > 2 else ""),
     "report": report}[sys.argv[1]]()
