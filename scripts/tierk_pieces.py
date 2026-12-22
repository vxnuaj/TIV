"""Tier K certificates with the symbolic run checked one small step per module.

As scripts/tierk_loops.py, but the run is cut finer: straight-line stretches end after each memory operation,
`reduce` nodes are steps of their own (`Meta.symExec_red`), and a `for` loop that runs its body exactly once
is entered (`Meta.loopHead`), its body cut the same way, and left (`Meta.loopExit`, `Meta.symLoopStep_once`).
Other loops are one step (`Meta.symExec_loop`). Each step's result is a printed literal; Main chains the
steps into the hypothesis of `Meta.verifiedSym4`.

    .venv/bin/python -I scripts/tierk_pieces.py [--memtaint] PAIR [PAIR ...]

With --memtaint (MoE_0, MoE_1): loads are untainted (`MT.tchkW`) and the witness run's final check is
`finW` (also no read after a write to the same address, no unspecified value, no reduction);
Main concludes with `Meta.verifiedSymW`.

Writes proofs/CertsK/<ident>P/ and, once a pair checks, deletes its compiled modules from lean/.lake/build (about 1 GB
per AttentionFMHA pair; a re-check rebuilds them). Results: experiments/tier_k/runs/results_pieces.jsonl.
"""
import json, pathlib, re, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
_argv, sys.argv = sys.argv, sys.argv[:1]  # tierk_split runs its pairs on import
import tierk_split  # noqa: E402
from tierk_split import certsrc, build  # noqa: E402
sys.argv = _argv
# The batched zero reads of AttentionFMHA's 128-key loads need 20 to 22 GB under `cbv` (2,048 in-bound
# lanes each); the user allowed a 24 GB cap for these certificates (4 Dec 2026), one Lean process at a time.
tierk_split.CAP_KB = int(__import__("os").environ.get("TIERK_CAP_GB", "24")) * 1024 * 1024

RES = ROOT / "experiments/tier_k/runs/results_pieces.jsonl"
STD = {"propext", "Classical.choice", "Quot.sound"}
G0 = 1000  # fuel at the start of the run after the prefix; each step uses a known amount

GEN = r'''import TIV.TierK
open TIV TIV.Sem TIV.Meta
{P}
{L0}
def K0 : Kernel := (elabKernel P).getD {{ params := [], body := .done .ret [] }}
def pp {{α}} [Repr α] (x : α) : String := (repr x).pretty 1000000000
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
/-- Straight-line nodes up to and including the first memory operation. -/
def upToMem : STree → Nat
  | .mem _ _ _ _ _ => 1
  | .bid _ _ t | .pure _ _ _ _ t | .mov _ _ t => upToMem t + 1
  | _ => 0
structure G where
  o : Oracle := Oracle.canonical
  cx : Ctx := {{ blk := 0, grid := 1 }}
  b : AEnv
  i : Nat := 1
def emit (g : G) (step : String) (E : List (Nat × SVal)) (S : HS) : IO G := do
  let i := g.i + 1
  IO.println s!"-- step {{step}}"
  IO.println s!"def E{{i}} : List (Nat × SVal) := {{pp E}}"
  IO.println s!"def S{{i}} : HS := {{showHS S}}"
  return {{ g with i }}
/-- Walk a tree from (E, S) with fuel f, printing a step per piece. `inBody`: stop at `.done .cont`,
returning its values. -/
partial def walk (g : G) (f : Nat) (t : STree) (E : List (Nat × SVal)) (S : HS) (inBody : Bool) :
    IO (Option (G × Nat × STree × List (Nat × SVal) × HS × List SVal)) := do
  let n := upToMem t
  let n := if n == 0 then nStraight t else n
  if n > 0 then
    match symPreV g.o g.cx g.b n t E S with
    | some (E', S') => let g ← emit g s!"pre {{n}}" E' S'; walk g (f - n) (dropS n t) E' S' inBody
    | none => IO.println "-- fail pre"; return none
  else match t with
  | .red .. =>
    match symRedStep g.o g.cx g.b t E S with
    | some (E', S') => let g ← emit g "red" E' S'; walk g (f - 1) (redNext t) E' S' inBody
    | none => IO.println "-- fail red"; return none
  | .loop .. =>
    match loopHead g.b t E with
    | some Eb =>
      let g ← emit g "enter" Eb S
      match ← walk g (f - 1) (loopBody t) Eb S true with
      | some (g, _, _, _, S1, vs) =>
        match loopExit t E vs with
        | some E' =>
          IO.println s!"def VS{{g.i + 1}} : List SVal := {{pp vs}}"
          let g ← emit g "exit" E' S1
          walk g (f - 1) (loopNext t) E' S1 inBody
        | none => IO.println "-- fail exit"; return none
      | none => return none
    | none =>
      match symLoopStep g.o g.cx g.b (f - 1) t E S with
      | some (E', S') => let g ← emit g "loop" E' S'; walk g (f - 1) (loopNext t) E' S' inBody
      | none => IO.println "-- fail loop"; return none
  | .done .cont as => if inBody then return some (g, f, t, E, S, as.map (lookS g.b E)) else return some (g, f, t, E, S, [])
  | _ =>
    if inBody then
      IO.println "-- fail body end"
      return none
    else return some (g, f, t, E, S, [])
def main : IO Unit := do
  let k := firstFloat K0.body 0
  let b := bindN (fun _ => default) 0 (paramVals K0 L0)
  match symPreV Oracle.canonical {{ blk := 0, grid := 1 }} b k K0.body [] {{ L0.initState with blk := 0 }} with
  | none => IO.println "-- prefix fails"
  | some (E1, S1) =>
    IO.println s!"-- k {{k}}"
    IO.println s!"def Klit : Kernel := \{{ params := {{pp K0.params}}, body := {{pp K0.body}} }}"
    IO.println s!"def E1 : List (Nat × SVal) := {{pp E1}}"
    IO.println s!"def S1 : HS := {{showHS S1}}"
    match ← walk {{ b }} {G0} (dropS k K0.body) E1 S1 false with
    | some (_, f, t, E, S, _) =>
      let ok := ((symExec Oracle.canonical {{ blk := 0, grid := 1 }} b f t E S).map fun p =>
        match p.1 with | .ret | .next => {FIN} | _ => false).getD false
      IO.println s!"-- last fuel {{f}} {{ok}}"
    | none => IO.println "-- walk fails"
#eval main
'''


def gen(pair):
    old = (ROOT / "proofs" / "certs" / f"{pair}.lean").read_text()
    pq = [l for l in old.splitlines() if l.startswith(("def P ", "def Q "))]
    src = certsrc(pair).read_text()
    L0 = [l for l in src.splitlines() if l.startswith("def L0")][0]
    g = ROOT / "proofs" / "tier_k" / f"{pair}.pieces.lean"
    fin = "finW p.2.2" if MEMTAINT else "raceFreeFast p.2.2.trace.toList"
    g.write_text(GEN.format(P=pq[0], L0=L0, G0=G0, FIN=fin))
    out = subprocess.run(["lake", "-d", "lean", "env", "lean", str(g)], cwd=ROOT, capture_output=True, text=True).stdout
    g.unlink()
    if not re.search(r"-- last fuel \d+ true", out):
        return None, out[-2000:]
    k = int(re.search(r"-- k (\d+)", out).group(1))
    steps = re.findall(r"-- step (pre \d+|red|loop|enter|exit)", out)
    lines = [l for l in out.splitlines() if re.match(r"def (Klit|E\d+|S\d+|VS\d+) ", l)]
    return (k, steps, pq, L0, lines), None


def plan(k, steps):
    """Mirror the walk. Returns the step modules, the equation theorems for Main (in order), the names of the
    top-level chain, and the final (tree, fuel, index)."""
    run = "Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals Klit L0))"
    mods, thms = [], []
    stack = []          # open loops: (loop tree term, env index before it, fuel at it, outer chain, head index)
    t, g, i = f"(dropS {k} Klit.body)", G0, 1
    chain = []          # equation names of the current level
    for st in steps:
        j = i + 1
        if st.startswith("pre"):
            n = int(st.split()[1])
            mods.append((f"P{j}", f"theorem h{j} : symPreV {run} {n} {t} E{i} S{i} = some (E{j}, S{j}) := by cbv\n\n"
                                   f"theorem k{j} : decide ({n} ≤ nStraight {t}) = true := by decide_cbv\n"))
            thms.append(f"theorem e{j} : symExec {run} {g} {t} E{i} S{i} = symExec {run} {g - n} (dropS {n} {t}) E{j} S{j} :=\n"
                        f"  symExec_pre_eq _ _ _ {n} {g - n} _ _ _ _ _ (of_decide_eq_true k{j}) h{j}\n")
            chain.append(f"e{j}")
            t, g = f"(dropS {n} {t})", g - n
        elif st == "red":
            mods.append((f"P{j}", f"theorem h{j} : symRedStep {run} {t} E{i} S{i} = some (E{j}, S{j}) := by cbv\n"))
            thms.append(f"theorem e{j} : symExec {run} {g} {t} E{i} S{i} = symExec {run} {g - 1} (redNext {t}) E{j} S{j} :=\n"
                        f"  symExec_red _ _ _ {g - 1} _ _ _ _ _ h{j}\n")
            chain.append(f"e{j}")
            t, g = f"(redNext {t})", g - 1
        elif st == "loop":
            mods.append((f"P{j}", f"theorem h{j} : symLoopStep {run} {g - 1} {t} E{i} S{i} = some (E{j}, S{j}) := by cbv\n"))
            thms.append(f"theorem e{j} : symExec {run} {g} {t} E{i} S{i} = symExec {run} {g - 1} (loopNext {t}) E{j} S{j} :=\n"
                        f"  symExec_loop _ _ _ {g - 1} _ _ _ _ _ h{j}\n")
            chain.append(f"e{j}")
            t, g = f"(loopNext {t})", g - 1
        elif st == "enter":
            mods.append((f"P{j}", f"theorem h{j} : loopHead (bindN (fun _ => default) 0 (paramVals Klit L0)) {t} E{i} = some E{j} := by cbv\n\n"
                                   f"theorem s{j} : S{j} = S{i} := by cbv\n"))
            stack.append((t, i, g, chain, j))
            chain = []
            t, g = f"(loopBody {t})", g - 1
            # the body starts in (E{j}, S{j}); rewrite S{j} to S{i}... the head equation needs state S{i}
            thms.append(f"theorem q{j} : symExec {run} {g} {t} E{j} S{i} = symExec {run} {g} {t} E{j} S{j} := by rw [s{j}]\n")
            chain.append(f"q{j}")
        elif st == "exit":
            tl, il, gl, outer, jh = stack.pop()
            mods.append((f"P{j}", f"theorem d{j} : symExec {run} {g} {t} E{i} S{i} = some (.cont, VS{j}, S{i}) := by cbv\n\n"
                                   f"theorem h{j} : loopExit {tl} E{il} VS{j} = some E{j} := by cbv\n\n"
                                   f"theorem s{j} : S{j} = S{i} := by cbv\n"))
            rw = f"rw [{', '.join(chain)}]; " if chain else ""
            thms.append(f"theorem e{j} : symExec {run} {gl} {tl} E{il} S{il} = symExec {run} {gl - 1} (loopNext {tl}) E{j} S{j} := by\n"
                        f"  rw [s{j}]\n"
                        f"  exact symExec_loop _ _ _ {gl - 1} _ _ _ _ _ (symLoopStep_once _ _ _ {gl - 1} _ _ _ _ _ _ _ h{jh}\n"
                        f"    (by {rw}exact d{j}) h{j})\n")
            chain = outer + [f"e{j}"]
            t, g = f"(loopNext {tl})", gl - 1
        i = j
    return mods, thms, chain, (t, g, i)


def write(pair, k, steps, pq, L0, lines):
    ident = re.sub(r"[^A-Za-z0-9_]", "_", pair) + "P"
    d = ROOT / "proofs" / "CertsK" / ident
    d.mkdir(parents=True, exist_ok=True)
    head = "import TIV.TierK\n\nset_option maxHeartbeats 0\nset_option cbv.maxSteps 1000000000\n\n"
    ns = f"namespace CertsK.{ident}\n\nopen TIV TIV.Sem TIV.Check TIV.Meta\n\n"
    end = f"\nend CertsK.{ident}\n"
    run = "Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals Klit L0))"
    evrun = "/-- `n` events like `e`, the address advancing by `st` (printed trace runs). -/\ndef evRun (e : Event) (st n : Nat) : List Event := (List.range n).map fun j => { e with addr := e.addr + st * j }\n"
    (d / "Defs.lean").write_text(head + ns + "\n".join(pq) + "\n" + L0 + "\n" + evrun + "\n".join(lines) + "\n" + end)
    imp = f"import CertsK.{ident}.Defs\n"
    names = ["Defs"]

    def mod(name, body):
        (d / f"{name}.lean").write_text(imp + head + ns + body + end)
        names.append(name)

    mod("K", "theorem hK : elabKernel P = some Klit := by cbv\n")
    mod("A", f"theorem hA : symPreV {run} {k} Klit.body [] {{ L0.initState with blk := 0 }} = some (E1, S1) := by cbv\n"
        f"\ntheorem hg : (L0.grid == 1 && decide ({k} ≤ nStraight Klit.body)) = true := by decide_cbv\n")
    mods, thms, chain, (t, g, i) = plan(k, steps)
    for name, body in mods:
        mod(name, body)
    fin = "finW p.2.2" if MEMTAINT else "raceFreeFast p.2.2.trace.toList"
    mod("R", f"""theorem hR : ((symExec {run} {g} {t} E{i} S{i}).map fun p =>
    match p.1 with | .ret | .next => {fin} | _ => false).getD false = true := by decide_cbv
""")
    mod("C", "theorem check_ok : check P Q = true := by decide_cbv\n")
    taint = "MT.tchkW" if MEMTAINT else "tchkX"
    mod("D", f"theorem taint_ok : ({taint} Klit.body (fun _ => false)).isSome = true := by decide_cbv\n")
    proof = (f"  rw [{', '.join(chain)}]\n" if chain else "") + "  exact hR"
    imports = "".join(f"import CertsK.{ident}.{m}\n" for m in names if m != "Defs")
    (d / "Main.lean").write_text(imports + "\n" + ns + "\n".join(thms) + f"""
theorem hB : ((symExec {run} {G0} (dropS {k} Klit.body) E1 S1).map fun p =>
    match p.1 with | .ret | .next => {fin} | _ => false).getD false = true := by
{proof}

theorem verified : TIVVerified P Q (fun _ => True) :=
  Meta.{"verifiedSymW" if MEMTAINT else "verifiedSym4"} P Q _ check_ok L0 trivial Klit hK taint_ok {k} {G0} E1 S1 hg hA hB

#print axioms verified
""" + end)
    names.append("Main")
    return ident, names


MEMTAINT = "--memtaint" in sys.argv


if __name__ == "__main__":
    for pair in [a for a in sys.argv[1:] if not a.startswith("--")]:
        res, err = gen(pair)
        if res is None:
            r = {"pair": pair, "ok": False, "reason": "generation failed", "out": err}
        else:
            k, steps, pq, L0, lines = res
            ident, names = write(pair, k, steps, pq, L0, lines)
            out_steps = []
            for part in names:
                st = build(f"CertsK.{ident}.{part}")
                out_steps.append(st)
                print(pair, part, st["ok"], st["killed"], st["seconds"], st["peak_gb"], flush=True)
                if not st["ok"]:
                    break
            out = out_steps[-1]["out"]
            m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
            axioms = [a.strip() for a in m.group(1).split(",")] if m else None
            ok = all(s["ok"] for s in out_steps) and len(out_steps) == len(names) and axioms is not None and set(axioms) <= STD
            r = {"pair": pair, "k": k, "steps_plan": steps, "ok": ok, "axioms": axioms,
                 "peak_gb": max(s["peak_gb"] for s in out_steps),
                 "steps": [{x: s[x] for x in ("mod", "ok", "killed", "seconds", "peak_gb")} for s in out_steps],
                 "tier": "K" if ok else None, "error": None if ok else out_steps[-1]["out"][-800:]}
        with open(RES, "a") as f:
            f.write(json.dumps(r) + "\n")
        print(pair, r.get("tier"), flush=True)
        if r.get("tier") == "K":
            # the compiled modules are about 1 GB per pair and a re-check rebuilds them: free the disk
            import shutil
            for sub in ("lib/lean", "ir"):
                shutil.rmtree(ROOT / "lean" / "lean" / "lean/.lake/build" / sub / "proofs" / "CertsK" / ident, ignore_errors=True)
