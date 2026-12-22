/-
Executable decision procedure for the axiomatic memory model of `TIV.Sem.MemModel`, for small
executions (litmus tests). It enumerates every reads-from map (each read reads a write to its
location with its value, or the initial value) and every coherence order (for each location, every
strict partial order on its writes), and checks each clause with Boolean transitive closures.

Each Boolean clause mirrors the Prop of the same name in `MemModel`. `Meta/MemCheckSound.lean`
proves that `legalB` and `racyB` decide `Legal` and `RacyExec` (`legalB_iff`, `racyB_iff`), so the
litmus verdicts are verdicts of the Prop model.
-/
import TIV.Sem.MemModel

namespace TIV.Sem.MM

open TIV.Sem

/-- Transitive closure of a relation on `0..n-1` (Floyd–Warshall). -/
def closureM (n : Nat) (r : Nat → Nat → Bool) : Array (Array Bool) :=
  let m0 : Array (Array Bool) := (Array.range n).map fun i => (Array.range n).map fun j => r i j
  (List.range n).foldl (fun m k =>
    m.mapIdx fun i row => row.mapIdx fun j b => b || ((m[i]!)[k]! && (m[k]!)[j]!)) m0

def closure (n : Nat) (r : Nat → Nat → Bool) : Nat → Nat → Bool :=
  let m := closureM n r
  fun i j => i < n && j < n && (m[i]!)[j]!

/-- A finite witness: `rf` as a list indexed by event, `co` as a list of ordered pairs. -/
structure WitnessB where
  rf : List (Option Nat)
  co : List (Nat × Nat)
  deriving Repr

def WitnessB.toW (X : WitnessB) : Witness Nat := { rf := fun r => X.rf.getD r none, co := fun a b => (a, b) ∈ X.co }

section
variable (es : Events)

def n : Nat := es.length
def isRB (i : Nat) : Bool := i < es.length && (ev es i).kind == .read
def isWB (i : Nat) : Bool := i < es.length && (ev es i).kind == .write
def sameLocB (i j : Nat) : Bool := (ev es i).addr == (ev es j).addr
def poB (i j : Nat) : Bool := i < es.length && j < es.length && (ev es i).blk == (ev es j).blk && (ev es i).inst < (ev es j).inst
def rpoB (i j : Nat) : Bool := i < es.length && j < es.length && (ev es i).blk == (ev es j).blk && (ev es j).deps.contains (ev es i).inst
def moStrongB (i j : Nat) : Bool :=
  i != j && sameLocB es i j &&
    (rpoB es i j || rpoB es j i ||
      match (ev es i).scope, (ev es j).scope with
      | some si, some sj => si.incl (ev es i).blk (ev es j).blk && sj.incl (ev es j).blk (ev es i).blk
      | _, _ => false)
def rmwB (i j : Nat) : Bool :=
  isRB es i && isWB es j && (ev es i).blk == (ev es j).blk && (ev es i).inst == (ev es j).inst &&
    match (ev es i).rmw, (ev es j).rmw with
    | some p, some q => p == q
    | _, _ => false
def isRelB (i : Nat) : Bool := (ev es i).ord == .release || (ev es i).ord == .acqRel
def isAcqB (i : Nat) : Bool := (ev es i).ord == .acquire || (ev es i).ord == .acqRel

variable (X : WitnessB)

def rfB (w r : Nat) : Bool := X.rf.getD r none == some w
def coB (a b : Nat) : Bool := X.co.contains (a, b)

def obsB : Nat → Nat → Bool := closure es.length fun a b => moStrongB es a b && (rfB X a b || rmwB es a b)
def rpoStarB (a b : Nat) : Bool := a == b || closure es.length (rpoB es) a b

def swB (a b : Nat) : Bool :=
  isRelB es a && isAcqB es b &&
    (List.range es.length).any fun c => (List.range es.length).any fun d =>
      rpoStarB es a c && obsB es X c d && rpoStarB es d b

def hbB : Nat → Nat → Bool := closure es.length fun a b => rpoB es a b || swB es X a b

def frB (r w : Nat) : Bool :=
  isRB es r && isWB es w && sameLocB es r w && r != w &&
    match X.rf.getD r none with
    | some w' => coB X w' w
    | none => true

def commB (a b : Nat) : Bool := rfB X a b || coB X a b || frB es X a b

def idx : List Nat := List.range es.length

def rfWfB (init : Nat → Nat) : Bool :=
  (idx es).all fun r => !isRB es r ||
    match X.rf.getD r none with
    | some w => isWB es w && sameLocB es w r && (ev es w).val == (ev es r).val
    | none => (ev es r).val == init (ev es r).addr

def coWfB : Bool :=
  X.co.all (fun (a, b) => isWB es a && isWB es b && sameLocB es a b) &&
  (idx es).all (fun a => !coB X a a) &&
  X.co.all (fun (a, b) => X.co.all fun (b', c) => b != b' || coB X a c)

def coTotalStrongB : Bool :=
  (idx es).all fun a => (idx es).all fun b =>
    !(isWB es a && isWB es b && sameLocB es a b && a != b &&
      (moStrongB es a b || hbB es X a b || hbB es X b a)) || coB X a b || coB X b a

def coherenceB : Bool :=
  (idx es).all fun a => (idx es).all fun b =>
    !(isWB es a && isWB es b && sameLocB es a b && hbB es X a b) || coB X a b

def atomicityB : Bool :=
  (idx es).all fun r => (idx es).all fun w => !rmwB es r w ||
    ((match X.rf.getD r none with | some w' => coB X w' w | none => true) &&
    (idx es).all fun W => !(isWB es W && W != w && moStrongB es W r) ||
      match X.rf.getD r none with
      | some w' => !(coB X w' W && coB X W w)
      | none => !coB X W w)

def causalityB : Bool :=
  (idx es).all fun a => (idx es).all fun b => !commB es X a b || !hbB es X b a

def noThinAirB : Bool :=
  let c := closure es.length fun a b => poB es a b || rfB X a b || rmwB es a b
  (idx es).all fun i => !c i i

def consistentB (init : Nat → Nat) : Bool :=
  rfWfB es X init && coWfB es X && coTotalStrongB es X && coherenceB es X && atomicityB es X &&
    causalityB es X && noThinAirB es X

def raceB : Bool :=
  (idx es).any fun i => (idx es).any fun j =>
    i != j && sameLocB es i j && (isWB es i || isWB es j) &&
      !hbB es X i j && !hbB es X j i && !moStrongB es i j

end

/-! ### Enumeration of witnesses -/

/-- All sublists (subsets, order kept). -/
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

def product : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (product xss).map (x :: ·)

/-- Candidate coherence orders on the writes `ws` of one location. Every pair of distinct writes is
ordered one way or the other, or left unordered; a morally strong pair is never left unordered,
because `CoTotalStrong` requires it to be ordered. Of these, the strict partial orders are kept. -/
def strictOrders (es : Events) (ws : List Nat) : List (List (Nat × Nat)) :=
  let pairs := ws.flatMap fun a => (ws.filter (a < ·)).map fun b => (a, b)
  let opts := pairs.map fun (a, b) =>
    if moStrongB es a b then [[(a, b)], [(b, a)]] else [[(a, b)], [(b, a)], []]
  (product opts).map List.flatten |>.filter fun r =>
    r.all (fun (a, b) => r.all fun (b', c) => b != b' || a == c || r.contains (a, c))

/-- Candidate reads-from choices for event `r`. -/
def rfChoices (es : Events) (init : Nat → Nat) (r : Nat) : List (Option Nat) :=
  if isRB es r then
    (if (ev es r).val == init (ev es r).addr then [none] else []) ++
      ((idx es).filter fun w => isWB es w && sameLocB es w r && (ev es w).val == (ev es r).val).map some
  else [none]

def witnesses (es : Events) (init : Nat → Nat) : List WitnessB :=
  let rfs := product ((idx es).map (rfChoices es init))
  let locs := ((idx es).filter (isWB es)).map (fun w => (ev es w).addr) |>.eraseDups
  let cos := (product (locs.map fun l => strictOrders es ((idx es).filter fun w => isWB es w && (ev es w).addr == l))).map List.flatten
  rfs.flatMap fun rf => cos.map fun co => { rf, co }

/-- Some witness makes the execution consistent. -/
def legalB (es : Events) (init : Nat → Nat) : Bool := (witnesses es init).any (consistentB es · init)

/-- Some consistent witness has a data race. -/
def racyB (es : Events) (init : Nat → Nat) : Bool :=
  (witnesses es init).any fun X => consistentB es X init && raceB es X

end TIV.Sem.MM
