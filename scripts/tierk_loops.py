"""Tier K certificates with the symbolic run checked one loop per module.

As scripts/tierk_split.py, but the run after the straight-line prefix is cut further: each stretch of
straight-line nodes (`Meta.symExec_pre_eq`) and each top-level `for` loop (`Meta.symExec_loop`) is
evaluated to a printed literal in its own module, and the final module runs what follows the last loop.
Main chains the pieces into the hypothesis of `Meta.verifiedSym4`. Each module is built alone under the
memory cap of scripts/tierk_split.py.

    .venv/bin/python -I scripts/tierk_loops.py PAIR [PAIR ...]

Writes proofs/CertsK/<ident>L/. Results: experiments/tier_k/runs/results_loops.jsonl.
"""
import json, pathlib, re, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
_argv, sys.argv = sys.argv, sys.argv[:1]  # tierk_split runs its pairs on import
from tierk_split import certsrc, build  # noqa: E402
sys.argv = _argv

RES = ROOT / "experiments/tier_k/runs/results_loops.jsonl"
STD = {"propext", "Classical.choice", "Quot.sound"}
FR = 300  # fuel of the last piece; loop steps and straight stretches add to it backwards

GEN = r'''import TIV.TierK
open TIV TIV.Sem TIV.Meta
{P}
{L0}
def K0 : Kernel := (elabKernel P).getD {{ params := [], body := .done .ret [] }}
def pp {{α}} [Repr α] (x : α) : String := (repr x).pretty 1000000000
/-- Runs of events equal but for an address advancing by a fixed stride, as `evRun e0 stride n`. -/
def runs : List Event → List (Event × Nat × Nat)
  | [] => []
  | e :: es =>
    match runs es with
    | (e1, st, n) :: rest =>
      if e1.addr ≥ e.addr && {{ e1 with addr := e.addr }} == e && (n == 1 || e1.addr - e.addr == st) then
        (e, e1.addr - e.addr, n + 1) :: rest
      else (e, 0, 1) :: (e1, st, n) :: rest
    | [] => [(e, 0, 1)]
def showTrace (t : Array Event) : String :=
  let rs := (runs t.toList).map fun (e, st, n) => s!"evRun ({{pp e}}) {{st}} {{n}}"
  s!"(List.flatten [{{", ".intercalate rs}}]).toArray"
def showHS (s : HS) : String :=
  let wr := s.trace.toList.filter (·.kind == .write)
  let mem := wr.foldl (fun acc e => s!"({{acc}}).insert {{e.addr}} {{e.val}}") "(∅ : Std.HashMap Nat Nat)"
  s!"\{{ allocs := layout L0.allocs, mem := {{mem}}, trace := {{showTrace s.trace}}, blk := {{s.blk}}, cur := {{s.cur}}, next := {{s.next}}, nunspec := {{s.nunspec}}, nreduce := {{s.nreduce}}, attr := {{pp s.attr}} }}"
def isFloatTy : Ty → Bool
  | .tile _ (.float _) => true
  | _ => false
def firstFloat : STree → Nat → Nat
  | .pure sg _ _ _ t, i => if sg.toOp.outs.any isFloatTy then i else firstFloat t (i + 1)
  | .mem sg _ _ _ t, i => if sg.toOp.outs.any isFloatTy then i else firstFloat t (i + 1)
  | .bid _ _ t, i | .mov _ _ t, i => firstFloat t (i + 1)
  | _, i => i
/-- Pieces up to the last top-level loop: `some n` a straight stretch of `n` nodes, `none` a loop. -/
partial def kinds (t : STree) : List (Option Nat) :=
  let n := nStraight t
  match dropS n t with
  | .loop .. => (if n > 0 then [some n] else []) ++ [none] ++ kinds (loopNext (dropS n t))
  | _ => []
/-- Fuel before each piece, from the fuel `fr` of the last one. -/
def fuels (ks : List (Option Nat)) (fr : Nat) : List Nat :=
  ks.foldr (fun k acc => (match k with | some n => acc.head! + n | none => acc.head! + 1) :: acc) [fr]
def main : IO Unit := do
  let k := firstFloat K0.body 0
  let b := bindN (fun _ => default) 0 (paramVals K0 L0)
  let o := Oracle.canonical
  let cx : Ctx := {{ blk := 0, grid := 1 }}
  match symPreV o cx b k K0.body [] {{ L0.initState with blk := 0 }} with
  | none => IO.println "-- prefix fails"
  | some (E1, S1) =>
    IO.println s!"-- k {{k}}"
    IO.println s!"def Klit : Kernel := \{{ params := {{pp K0.params}}, body := {{pp K0.body}} }}"
    if !(decide (S1.allocs.toList.map allocShape = (layout L0.allocs).toList.map allocShape)) then IO.println "-- allocs differ"; return
    IO.println s!"def E1 : List (Nat × SVal) := {{pp E1}}"
    IO.println s!"def S1 : HS := {{showHS S1}}"
    let t0 := dropS k K0.body
    let ks := kinds t0
    let fs := fuels ks {FR}
    let mut t := t0
    let mut E := E1
    let mut S := S1
    let mut i := 1
    for (kd, f) in ks.zip fs.tail do
      let r := match kd with
        | some n => (symPreV o cx b n t E S).map fun p => (p, dropS n t)
        | none => (symLoopStep o cx b f t E S).map fun p => (p, loopNext t)
      match r with
      | none => IO.println s!"-- piece {{i}} fails"; return
      | some ((E', S'), t') =>
        i := i + 1
        IO.println s!"-- piece {{match kd with | some n => s!"pre {{n}}" | none => "loop"}} fuel {{f}}"
        IO.println s!"def E{{i}} : List (Nat × SVal) := {{pp E'}}"
        IO.println s!"def S{{i}} : HS := {{showHS S'}}"
        t := t'; E := E'; S := S'
    let ok := ((symExec o cx b {FR} t E S).map fun p =>
      match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false
    IO.println s!"-- start fuel {{fs.head!}}"
    IO.println s!"-- last {{ok}}"
#eval main
'''


def gen(pair):
    old = (ROOT / "proofs" / "certs" / f"{pair}.lean").read_text()
    pq = [l for l in old.splitlines() if l.startswith(("def P ", "def Q "))]
    src = certsrc(pair).read_text()
    L0 = [l for l in src.splitlines() if l.startswith("def L0")][0]
    g = ROOT / "proofs" / "tier_k" / f"{pair}.loops.lean"
    g.write_text(GEN.format(P=pq[0], L0=L0, FR=FR))
    out = subprocess.run(["lake", "-d", "lean", "env", "lean", str(g)], cwd=ROOT, capture_output=True, text=True).stdout
    g.unlink()
    if "-- last true" not in out:
        return None, out[-1500:]
    k = int(re.search(r"-- k (\d+)", out).group(1))
    F = int(re.search(r"-- start fuel (\d+)", out).group(1))
    pieces = [(m.group(1), int(m.group(2))) for m in re.finditer(r"-- piece (pre \d+|loop) fuel (\d+)", out)]
    lines = [l for l in out.splitlines() if re.match(r"def (Klit|E\d+|S\d+) ", l)]
    return (k, F, pieces, pq, L0, lines), None


def write(pair, k, F, pieces, pq, L0, lines):
    ident = re.sub(r"[^A-Za-z0-9_]", "_", pair) + "L"
    d = ROOT / "proofs" / "CertsK" / ident
    d.mkdir(parents=True, exist_ok=True)
    head = "import TIV.TierK\n\nset_option maxHeartbeats 0\nset_option cbv.maxSteps 1000000000\n\n"
    ns = f"namespace CertsK.{ident}\n\nopen TIV TIV.Sem TIV.Check TIV.Meta\n\n"
    end = f"\nend CertsK.{ident}\n"
    run = "Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals Klit L0))"
    evrun = "/-- `n` events like `e`, the address advancing by `st` (printed trace runs). -/\ndef evRun (e : Event) (st n : Nat) : List Event := (List.range n).map fun j => { e with addr := e.addr + st * j }\n"
    (d / "Defs.lean").write_text(head + ns + "\n".join(pq) + "\n" + L0 + "\n" + evrun + "\n".join(lines) + "\n" + end)
    imp = f"import CertsK.{ident}.Defs\n"
    mods = ["Defs"]

    def mod(name, body):
        (d / f"{name}.lean").write_text(imp + head + ns + body + end)
        mods.append(name)

    mod("K", "theorem hK : elabKernel P = some Klit := by cbv\n")
    mod("A", f"theorem hA : symPreV {run} {k} Klit.body [] {{ L0.initState with blk := 0 }} = some (E1, S1) := by cbv\n"
        f"\ntheorem hg : (L0.grid == 1 && decide ({k} ≤ nStraight Klit.body)) = true := by decide_cbv\n")
    t = f"(dropS {k} Klit.body)"
    fuel = F
    eqs = []
    for j, (kind, f) in enumerate(pieces, start=1):
        if kind == "loop":
            mod(f"P{j}", f"theorem h{j} : symLoopStep {run} {f} {t} E{j} S{j} = some (E{j + 1}, S{j + 1}) := by cbv\n")
            eqs.append(f"have e{j} : symExec {run} {fuel} {t} E{j} S{j} = symExec {run} {f} (loopNext {t}) E{j + 1} S{j + 1} :=\n"
                       f"    symExec_loop _ _ _ {f} _ _ _ _ _ h{j}")
            t, fuel = f"(loopNext {t})", f
        else:
            n = int(kind.split()[1])
            mod(f"P{j}", f"theorem h{j} : symPreV {run} {n} {t} E{j} S{j} = some (E{j + 1}, S{j + 1}) := by cbv\n"
                f"\ntheorem k{j} : decide ({n} ≤ nStraight {t}) = true := by decide_cbv\n")
            eqs.append(f"have e{j} : symExec {run} {fuel} {t} E{j} S{j} = symExec {run} {fuel - n} (dropS {n} {t}) E{j + 1} S{j + 1} :=\n"
                       f"    symExec_pre_eq _ _ _ {n} {fuel - n} _ _ _ _ _ (of_decide_eq_true k{j}) h{j}")
            t, fuel = f"(dropS {n} {t})", fuel - n
    last = len(pieces) + 1
    mod("R", f"""theorem hR : ((symExec {run} {fuel} {t} E{last} S{last}).map fun p =>
    match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false = true := by decide_cbv
""")
    mod("C", "theorem check_ok : check P Q = true := by decide_cbv\n")
    mod("D", "theorem taint_ok : (tchkX Klit.body (fun _ => false)).isSome = true := by decide_cbv\n")
    proof = "".join(f"  {e}\n" for e in eqs) + (f"  rw [{', '.join(f'e{j}' for j in range(1, len(pieces) + 1))}]\n" if eqs else "") + "  exact hR"
    pieces_imp = "".join(f"import CertsK.{ident}.{m}\n" for m in mods if m != "Defs")
    (d / "Main.lean").write_text(pieces_imp + "\n" + ns + f"""theorem hB : ((symExec {run} {F} (dropS {k} Klit.body) E1 S1).map fun p =>
    match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false = true := by
{proof}

theorem verified : TIVVerified P Q (fun _ => True) :=
  Meta.verifiedSym4 P Q _ check_ok L0 trivial Klit hK taint_ok {k} {F} E1 S1 hg hA hB

#print axioms verified
""" + end)
    mods.append("Main")
    return ident, mods


for pair in sys.argv[1:]:
    g, err = gen(pair)
    if g is None:
        r = {"pair": pair, "ok": False, "reason": "generation failed", "out": err}
    else:
        k, F, pieces, pq, L0, lines = g
        ident, mods = write(pair, k, F, pieces, pq, L0, lines)
        steps = []
        for part in mods:
            s = build(f"CertsK.{ident}.{part}")
            steps.append(s)
            print(pair, part, s["ok"], s["killed"], s["seconds"], s["peak_gb"], flush=True)
            if not s["ok"]:
                break
        out = steps[-1]["out"]
        m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
        axioms = [a.strip() for a in m.group(1).split(",")] if m else None
        ok = all(s["ok"] for s in steps) and len(steps) == len(mods) and axioms is not None and set(axioms) <= STD
        r = {"pair": pair, "k": k, "fuel": F, "pieces": pieces, "ok": ok, "axioms": axioms,
             "peak_gb": max(s["peak_gb"] for s in steps),
             "steps": [{x: s[x] for x in ("mod", "ok", "killed", "seconds", "peak_gb")} for s in steps],
             "tier": "K" if ok else None, "error": None if ok else steps[-1]["out"][-600:]}
    with open(RES, "a") as f:
        f.write(json.dumps(r) + "\n")
    print(pair, r.get("tier"), flush=True)
