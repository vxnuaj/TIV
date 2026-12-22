"""GPU litmus stress runs.

Generates experiments/memory_model/litmus_full (gen_litmus_full.py), runs every kernel on an L4 through tileiras -O0 and
-O3 with R instances per launch and K launches, and compares the histogram of per-instance result
pairs with the model: a pair listed as `forbidden` (backed by a Tier K verdict theorem) or
`impossible` must never appear. Writes experiments/out/litmus_gpu.json and prints a table.

Usage:  .venv/bin/python -I scripts/litmus_gpu.py [R] [K]
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
L7 = ROOT / "experiments" / "memory_model" / "litmus_full"
SENTINEL = 7777


def spec(R, K):
    return (f"grid {2 * R}\nrepeat {K}\noutw 2\nbuf 4 {4 * R} " + " ".join(["0"] * (4 * R)) +
            f"\nbuf 4 {2 * R} " + " ".join([str(SENTINEL)] * (2 * R)) + f"\nint {R}\n")


def main():
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    import subprocess
    subprocess.run([sys.executable, "-I", str(L7 / "gen_litmus_full.py")], check=True)
    meta = json.loads((L7 / "tests.json").read_text())
    tests = [{"name": n, "mlir": (L7 / f"{n}.mlir").read_text(), "spec": spec(R, K)} for n in meta]
    import modal
    from infra.modal_litmus_full import app, run_tests
    with modal.enable_output(), app.run():
        res = run_tests.remote(tests, [0, 3])
    (L7 / "generic").mkdir(exist_ok=True)
    report = {"meta": res.get("meta"), "R": R, "K": K, "tests": {}}
    if res.get("error"):
        print("runner build failed:", res["error"][-800:])
    ok_all = True
    for row in res["results"]:
        n = row["name"]
        if row.get("generic"):
            (L7 / "generic" / f"{n}.generic.mlir").write_text(row["generic"])
        m = meta[n]
        bad = {tuple(p) for p in m["forbidden"]} | {tuple(p) for p in m["impossible"]}
        entry = {"model": m["model"], "levels": {}}
        if row.get("error"):
            entry["error"] = row["error"]
            ok_all = False
            print(f"{n:14s} ERROR {row['error'][:300]}")
        for lvl in ("t0", "t3"):
            out = row.get(lvl)
            if out is None:
                continue
            if not out.startswith("hist"):
                entry["levels"][lvl] = {"error": out[:600]}
                ok_all = False
                print(f"{n:14s} {lvl} {out[:300]}")
                continue
            hist = {}
            for ln in out.splitlines():
                if ln.startswith("hist"):
                    *vals, c = map(int, ln.split()[1:])
                    hist[tuple(vals)] = c
            seen_bad = {k: v for k, v in hist.items() if k in bad}
            unwritten = {k: v for k, v in hist.items() if SENTINEL in k}
            verdict = "VIOLATION" if seen_bad else ("INCOMPLETE" if unwritten else "consistent")
            ok_all &= verdict == "consistent"
            entry["levels"][lvl] = {"hist": {",".join(map(str, k)): v for k, v in sorted(hist.items())}, "verdict": verdict}
            print(f"{n:14s} {lvl} {verdict:10s} " + "  ".join(f"{k}:{v}" for k, v in sorted(hist.items())))
        report["tests"][n] = entry
    out = ROOT / "experiments" / "out" / "litmus_gpu.json"
    out.write_text(json.dumps(report, indent=1) + "\n")
    print("meta:", (res.get("meta") or "").strip().replace("\n", " | "))
    print("ALL CONSISTENT" if ok_all else "NOT ALL CONSISTENT", "->", out.relative_to(ROOT))
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
