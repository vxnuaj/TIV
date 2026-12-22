"""Re-check every Tier K real-kernel certificate against the current library.

For each pair in experiments/tier_k/runs/tierk_pairs.json: a one-file certificate (proofs/tier_k/<pair>.lean)
is checked by `lean` with `#print axioms`; a module certificate (proofs/CertsK/<pair>{S,W}/) is rebuilt module
by module by `lake -d lean build`. One Lean process at a time, each under a 14 GB RSS cap (peaks are recorded).

    .venv/bin/python -I scripts/tierk_recheck.py

Results: experiments/tier_k/runs/recheck.jsonl (one line per pair).
"""
import json, pathlib, re, subprocess, time
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments/tier_k/runs/recheck.jsonl"
import os
CAP_KB = int(os.environ.get("RECHECK_CAP_GB", "14")) * 1024 * 1024
LIMIT_S = 3 * 3600  # per module; the slowest certified module took 41 minutes
STD = {"propext", "Classical.choice", "Quot.sound"}


def run_capped(cmd, pattern, log):
    t0 = time.time()
    with open(log, "w") as lf:
        p = subprocess.Popen(cmd, cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT)
        peak, killed = 0, None
        while p.poll() is None:
            for pid in subprocess.run(["pgrep", "-f", pattern], capture_output=True, text=True).stdout.split():
                r = subprocess.run(["ps", "-o", "rss=", "-p", pid], capture_output=True, text=True).stdout.strip()
                if r.isdigit():
                    peak = max(peak, int(r))
                    if int(r) > CAP_KB:
                        killed = "memory"
                        subprocess.run(["kill", "-9", pid])
            if killed is None and time.time() - t0 > LIMIT_S:
                killed = "time"
                for pid in subprocess.run(["pgrep", "-f", pattern], capture_output=True, text=True).stdout.split():
                    subprocess.run(["kill", "-9", pid])
            time.sleep(2)
    return p.returncode, killed, round(time.time() - t0), round(peak / 1048576, 1), pathlib.Path(log).read_text()


def axioms_of(out):
    m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
    return [a.strip() for a in m.group(1).split(",")] if m else None


def one_file(pair):
    src = ROOT / "proofs" / "tier_k" / f"{pair}.lean"
    ident = re.search(r"namespace (\S+)", src.read_text()).group(1)
    tmp = src.with_suffix(".recheck.lean")
    tmp.write_text(src.read_text() + f"\n#print axioms {ident}.verified\n")
    rc, killed, sec, peak, out = run_capped(["lake", "-d", "lean", "env", "lean", "-DmaxRecDepth=100000000", str(tmp)],
                                            f"lean .*{tmp.name}", str(tmp) + ".log")
    tmp.unlink(missing_ok=True)
    pathlib.Path(str(tmp) + ".log").unlink(missing_ok=True)
    ax = axioms_of(out)
    ok = killed is None and rc == 0 and "error" not in out and ax is not None and set(ax) <= STD
    return {"kind": "file", "ok": ok, "killed": killed, "seconds": sec, "peak_gb": peak, "axioms": ax}


def modules(pair, ident):
    d = ROOT / "proofs" / "CertsK" / ident
    # Defs, then the modules Main imports (in order), then Main
    main = (d / "Main.lean").read_text()
    parts = ["Defs"] + re.findall(rf"^import CertsK\.{ident}\.(\w+)$", main, re.M) + ["Main"]
    steps, out = [], ""
    for part in parts:
        mod = f"CertsK.{ident}.{part}"
        rc, killed, sec, peak, out = run_capped(["lake", "-d", "lean", "build", mod], f"lean .*proofs/CertsK/{ident}/{part}.lean",
                                                str(d / f"_{part}.recheck.log"))
        (d / f"_{part}.recheck.log").unlink(missing_ok=True)
        steps.append({"mod": part, "ok": rc == 0 and killed is None, "killed": killed, "seconds": sec, "peak_gb": peak})
        if not steps[-1]["ok"]:
            break
    ax = axioms_of(out)
    ok = all(s["ok"] for s in steps) and len(steps) == len(parts) and ax is not None and set(ax) <= STD
    return {"kind": "modules", "ident": ident, "ok": ok, "axioms": ax, "steps": steps}


def certified_dirs():
    """The module directory of each pair's last Tier K result (failed attempts may sit beside it)."""
    out = {}
    for name in ("results_split.jsonl", "results_loops.jsonl", "results_pieces.jsonl"):
        f = ROOT / "experiments/tier_k/runs" / name
        for line in f.read_text().splitlines():
            d = json.loads(line)
            if d.get("tier") != "K":
                continue
            ident = re.sub(r"[^A-Za-z0-9_]", "_", d["pair"])
            out[d["pair"]] = ident + ("P" if "steps_plan" in d else "L" if "pieces" in d else
                                      "W" if d.get("mode") == "whole" else "S")
    return out


CERTIFIED = certified_dirs()
done = set()
if OUT.exists():
    done = {json.loads(l)["pair"] for l in OUT.read_text().splitlines() if l.strip()}
ONLY = set(filter(None, __import__("os").environ.get("RECHECK_PAIRS", "").split(",")))   # e.g. one pair per Modal call
for pair in json.loads((ROOT / "experiments/tier_k/runs/tierk_pairs.json").read_text()):
    if pair in done or (ONLY and pair not in ONLY):
        continue
    ident = re.sub(r"[^A-Za-z0-9_]", "_", pair)
    mods = [i for i in [CERTIFIED.get(pair)] if i and (ROOT / "proofs" / "CertsK" / i / "Main.lean").exists()]
    r = {"pair": pair, **(modules(pair, mods[0]) if mods else one_file(pair))}
    with open(OUT, "a") as f:
        f.write(json.dumps(r) + "\n")
    print(pair, r["ok"], flush=True)
    if mods:
        # compiled modules are up to 1 GB per pair; the disk fills without this (5 Dec 2026)
        import shutil
        for sub in ("lib/lean", "ir"):
            shutil.rmtree(ROOT / "lean" / "lean" / "lean/.lake/build" / sub / "proofs" / "CertsK" / mods[0], ignore_errors=True)
