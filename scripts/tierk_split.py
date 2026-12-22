"""A symbolic-witness Tier K certificate split into separately checked modules.

`decide_cbv` on the whole symbolic run (`Meta.symCheck2`) costs more memory than its parts checked
one by one. This writes proofs/CertsK/<ident>S/{Defs,A,B,C,D,Main}.lean: A evaluates the run's straight-line
prefix (up to the first node producing float values, whose lanes stay opaque under `cbv`) to the
printed literal (E1, S1) by `cbv`; B runs the rest from that literal by `decide_cbv`; C and D are the
refinement and taint checks; Main combines them with `Meta.verifiedSym3`. Each module is built alone
under the 8 GB cap.

    .venv/bin/python -I scripts/tierk_split.py [--whole] PAIR [PAIR ...]

With --whole the symbolic run is not split: module S proves `symCheck2 F P L0` with the smallest fuel F,
and C and D still run in their own processes.

Results: experiments/tier_k/runs/results_split.jsonl.
"""
import json, pathlib, re, subprocess, sys, time
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
RES = ROOT / "experiments/tier_k/runs/results_split.jsonl"
CAP_KB = 14 * 1024 * 1024  # one Lean process at a time on a 48 GB machine
LIMIT = 10800

def certsrc(pair):
    # cover/ holds the launches re-checked by scripts/tierk_shrink.py (smaller AttentionFMHA witnesses)
    f = ROOT / "proofs" / "tier_k" / "cover" / f"{pair}.lean"
    return f if f.exists() else ROOT / "proofs" / "tier_k" / f"{pair}.lean"


GEN = r'''import TIV.TierK
open TIV TIV.Sem TIV.Meta
{P}
{L0}
def K0 : Kernel := (elabKernel P).getD {{ params := [], body := .done .ret [] }}
def pp {{α}} [Repr α] (x : α) : String := (repr x).pretty 1000000000
def showHS (s : HS) : String :=
  let wr := s.trace.toList.filter (·.kind == .write)
  let mem := wr.foldl (fun acc e => s!"({{acc}}).insert {{e.addr}} {{e.val}}") "(∅ : Std.HashMap Nat Nat)"
  s!"\{{ allocs := {{pp s.allocs}}, mem := {{mem}}, trace := {{pp s.trace}}, blk := {{s.blk}}, cur := {{s.cur}}, next := {{s.next}}, nunspec := {{s.nunspec}}, nreduce := {{s.nreduce}}, attr := {{pp s.attr}} }}"
def isFloatTy : Ty → Bool
  | .tile _ (.float _) => true
  | _ => false
/-- Index of the first straight-line node with a float-typed result. -/
def firstFloat : STree → Nat → Nat
  | .pure sg _ _ _ t, i => if sg.toOp.outs.any isFloatTy then i else firstFloat t (i + 1)
  | .mem sg _ _ _ t, i => if sg.toOp.outs.any isFloatTy then i else firstFloat t (i + 1)
  | .bid _ _ t, i | .mov _ _ t, i => firstFloat t (i + 1)
  | _, i => i
def main : IO Unit := do
  let k := firstFloat K0.body 0
  let b := bindN (fun _ => default) 0 (paramVals K0 L0)
  match symPreV Oracle.canonical {{ blk := 0, grid := 1 }} b k K0.body [] {{ L0.initState with blk := 0 }} with
  | some (E1, S1) =>
    let ok (F : Nat) : Bool := (symExec Oracle.canonical {{ blk := 0, grid := 1 }} b F (dropS k K0.body) E1 S1).isSome
    let F := ((List.range 4096).find? ok).getD 4096
    IO.println s!"-- k {{k}}"
    IO.println s!"-- fuel {{F}}"
    IO.println s!"def Klit : Kernel := \{{ params := {{pp K0.params}}, body := {{pp K0.body}} }}"
    IO.println s!"def E1 : List (Nat × SVal) := {{pp E1}}"
    IO.println s!"def S1 : HS := {{showHS S1}}"
  | none => IO.println "-- prefix fails"
#eval main
'''


def gen(pair):
    old = (ROOT / "proofs" / "certs" / f"{pair}.lean").read_text()
    pq = [l for l in old.splitlines() if l.startswith(("def P ", "def Q "))]
    src = certsrc(pair).read_text()
    L0 = [l for l in src.splitlines() if l.startswith("def L0")][0]
    g = ROOT / "proofs" / "tier_k" / f"{pair}.gen.lean"
    g.write_text(GEN.format(P=pq[0], L0=L0))
    out = subprocess.run(["lake", "-d", "lean", "env", "lean", str(g)], cwd=ROOT, capture_output=True, text=True).stdout
    g.unlink()
    m = re.search(r"-- k (\d+)", out)
    if not m:
        return None
    k = int(m.group(1))
    F = int(re.search(r"-- fuel (\d+)", out).group(1))
    lines = [l for l in out.splitlines() if l.startswith(("def E1", "def S1", "def Klit"))]
    return k, F, pq, L0, lines


def write(pair, k, F, pq, L0, lines):
    ident = re.sub(r"[^A-Za-z0-9_]", "_", pair) + "S"
    d = ROOT / "proofs" / "CertsK" / ident
    d.mkdir(parents=True, exist_ok=True)
    head = "import TIV.TierK\n\nset_option maxHeartbeats 0\nset_option cbv.maxSteps 1000000000\n\n"
    ns = f"namespace CertsK.{ident}\n\nopen TIV TIV.Sem TIV.Check TIV.Meta\n\n"
    end = f"\nend CertsK.{ident}\n"
    run = "Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L0))"
    (d / "Defs.lean").write_text(head + ns + "\n".join(pq) + "\n" + L0 + "\n" + "\n".join(lines) + "\n" + end)
    imp = f"import CertsK.{ident}.Defs\n"
    run = "Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals Klit L0))"
    (d / "K.lean").write_text(imp + head + ns + "theorem hK : elabKernel P = some Klit := by cbv\n" + end)
    (d / "A.lean").write_text(imp + head + ns + f"""theorem hA : symPreV {run} {k} Klit.body [] {{ L0.initState with blk := 0 }} = some (E1, S1) := by cbv
""" + end)
    (d / "B.lean").write_text(imp + head + ns + f"""theorem hB : ((symExec {run} {F} (dropS {k} Klit.body) E1 S1).map fun p =>
    match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false = true := by decide_cbv

theorem hg : (L0.grid == 1 && decide ({k} ≤ nStraight Klit.body)) = true := by decide_cbv
""" + end)
    (d / "C.lean").write_text(imp + head + ns + "theorem check_ok : check P Q = true := by decide_cbv\n" + end)
    (d / "D.lean").write_text(imp + head + ns + "theorem taint_ok : (tchkX Klit.body (fun _ => false)).isSome = true := by decide_cbv\n" + end)
    (d / "Main.lean").write_text(f"import CertsK.{ident}.K\nimport CertsK.{ident}.A\nimport CertsK.{ident}.B\nimport CertsK.{ident}.C\nimport CertsK.{ident}.D\n\n"
        + ns + f"""theorem verified : TIVVerified P Q (fun _ => True) :=
  Meta.verifiedSym4 P Q _ check_ok L0 trivial Klit hK taint_ok {k} {F} E1 S1 hg hA hB

#print axioms verified
""" + end)
    return ident


def build(mod):
    t0 = time.time()
    log = ROOT / "proofs" / "CertsK" / f"_{mod.replace('.', '_')}.log"
    with open(log, "w") as lf:
        p = subprocess.Popen(["lake", "-d", "lean", "build", mod], cwd=ROOT, stdout=lf, stderr=subprocess.STDOUT)
        peak, killed = 0, None
        path = mod.replace(".", "/") + ".lean"
        while p.poll() is None:
            for pid in subprocess.run(["pgrep", "-f", f"lean .*{path}"], capture_output=True, text=True).stdout.split():
                r = subprocess.run(["ps", "-o", "rss=", "-p", pid], capture_output=True, text=True).stdout.strip()
                if r.isdigit():
                    peak = max(peak, int(r))
                    if int(r) > CAP_KB:
                        killed = "memory"
                        subprocess.run(["kill", "-9", pid])
            if time.time() - t0 > LIMIT:
                killed = "time"
                subprocess.run(["pkill", "-9", "-f", f"lean .*{path}"])
            time.sleep(2)
    out = log.read_text()
    ok = killed is None and p.returncode == 0
    return {"mod": mod, "ok": ok, "killed": killed, "seconds": round(time.time() - t0),
            "peak_gb": round(peak / 1048576, 1), "out": out[-800:] if not ok else out[-300:]}


WHOLE = "--whole" in sys.argv


def write_whole(pair, F):
    old = (ROOT / "proofs" / "certs" / f"{pair}.lean").read_text()
    pq = [l for l in old.splitlines() if l.startswith(("def P ", "def Q "))]
    src = certsrc(pair).read_text()
    L0 = [l for l in src.splitlines() if l.startswith("def L0")][0]
    ident = re.sub(r"[^A-Za-z0-9_]", "_", pair) + "W"
    d = ROOT / "proofs" / "CertsK" / ident
    d.mkdir(parents=True, exist_ok=True)
    head = "import TIV.TierK\n\nset_option maxHeartbeats 0\nset_option cbv.maxSteps 1000000000\n\n"
    ns = f"namespace CertsK.{ident}\n\nopen TIV TIV.Sem TIV.Check TIV.Meta\n\n"
    end = f"\nend CertsK.{ident}\n"
    (d / "Defs.lean").write_text(head + ns + "\n".join(pq) + "\n" + L0 + "\n" + end)
    imp = f"import CertsK.{ident}.Defs\n"
    (d / "S.lean").write_text(imp + head + ns + f"theorem sym_ok : symCheck2 {F} P L0 = true := by decide_cbv\n" + end)
    (d / "C.lean").write_text(imp + head + ns + "theorem check_ok : check P Q = true := by decide_cbv\n" + end)
    (d / "D.lean").write_text(imp + head + ns + """theorem taint_ok : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true := by
  decide_cbv
""" + end)
    (d / "Main.lean").write_text(f"import CertsK.{ident}.S\nimport CertsK.{ident}.C\nimport CertsK.{ident}.D\n\n"
        + ns + f"""theorem verified : TIVVerified P Q (fun _ => True) :=
  Meta.verifiedSym2 {F} P Q _ check_ok L0 trivial taint_ok sym_ok

#print axioms verified
""" + end)
    return ident


def fuel_of(pair):
    """Smallest fuel of `symCheck2` (as `tierk_real.sym_covers`)."""
    src = certsrc(pair).read_text()
    i, j, k = src.index("theorem check_ok"), src.index("/-- Non-vacuity"), src.index("theorem taint_ok")
    ident = src[src.index("namespace ") + 10:].split("\n")[0]
    tmp = ROOT / "proofs" / "tier_k" / f"{pair}.fuel.lean"
    tmp.write_text(src[:i] + src[j:k] + """
def okF (F : Nat) : Bool := symCheck2 F P L0
def bs : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | n + 1, lo, hi => if lo + 1 ≥ hi then hi else if okF ((lo + hi) / 2) then bs n lo ((lo + hi) / 2) else bs n ((lo + hi) / 2) hi
#eval if okF 4096 then s!"fuel {bs 20 0 4096}" else "fuel none"
""" + f"end {ident}\n")
    out = subprocess.run(["lake", "-d", "lean", "env", "lean", str(tmp)], cwd=ROOT, capture_output=True, text=True).stdout
    tmp.unlink()
    m = re.search(r"fuel (\d+)", out)
    return int(m.group(1)) if m else None


for pair in [a for a in sys.argv[1:] if not a.startswith("--")]:
    if WHOLE:
        F = fuel_of(pair)
        if F is None:
            r = {"pair": pair, "ok": False, "reason": "not covered"}
        else:
            ident = write_whole(pair, F)
            steps = []
            for part in ("Defs", "C", "D", "S", "Main"):
                st = build(f"CertsK.{ident}.{part}")
                steps.append(st)
                print(pair, part, st["ok"], st["killed"], st["seconds"], st["peak_gb"], flush=True)
                if not st["ok"]:
                    break
            out = steps[-1]["out"]
            m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
            axioms = [a.strip() for a in m.group(1).split(",")] if m else None
            ok = all(x["ok"] for x in steps) and len(steps) == 5 and axioms is not None and "sorryAx" not in axioms
            r = {"pair": pair, "mode": "whole", "fuel": F, "ok": ok, "axioms": axioms,
                 "steps": [{x: st[x] for x in ("mod", "ok", "killed", "seconds", "peak_gb")} for st in steps],
                 "tier": "K" if ok and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} else None}
        with open(RES, "a") as f:
            f.write(json.dumps(r) + "\n")
        print(pair, r.get("tier"), flush=True)
        continue
    g = gen(pair)
    if g is None:
        r = {"pair": pair, "ok": False, "reason": "prefix evaluation failed"}
    else:
        k, F, pq, L0, lines = g
        ident = write(pair, k, F, pq, L0, lines)
        steps = []
        for part in ("Defs", "K", "A", "B", "C", "D", "Main"):
            s = build(f"CertsK.{ident}.{part}")
            steps.append(s)
            print(pair, part, s["ok"], s["killed"], s["seconds"], s["peak_gb"], flush=True)
            if not s["ok"]:
                break
        out = steps[-1]["out"]
        m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
        axioms = [a.strip() for a in m.group(1).split(",")] if m else None
        ok = all(s["ok"] for s in steps) and len(steps) == 7 and axioms is not None and "sorryAx" not in axioms
        r = {"pair": pair, "k": k, "fuel": F, "ok": ok, "axioms": axioms,
             "steps": [{x: s[x] for x in ("mod", "ok", "killed", "seconds", "peak_gb")} for s in steps],
             "tier": "K" if ok and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} else None,
             "error": None if ok else steps[-1]["out"][-600:]}
    with open(RES, "a") as f:
        f.write(json.dumps(r) + "\n")
    print(pair, r.get("tier"), flush=True)
