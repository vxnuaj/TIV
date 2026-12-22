/-
The full CUDA Tile IR 13.5 memory model (NVIDIA Memory Model §8; spec §5.5, MD-19 to MD-23) as an
axiomatic consistency predicate on candidate executions.

An execution is a list of events (an event is identified by its index) together with a reads-from
map `rf` and a coherence order `co`, both chosen existentially. v1 (`TIV.Sem.Memory`) is the
special case in which every event is `weak`.

Clause-by-clause correspondence with NVIDIA §8:
* §8.1  events: one read or write per element; an atomic gives a read and a write sharing `rmw`.
* §8.2  scopes, with inclusion fixed by MD-19 (`Scope.incl`).
* §8.4  moral strength (MD-20: read as "exactly when") (`MoStrong`).
* §8.6  coherence order (`Witness.co`), program order (MD-1, `Po`), waits-for (token dependencies
        recorded in `deps`), reads-from (`Witness.rf`), RMW order (`Rmw`).
* §8.7  restricted program order (`Rpo`), observation (`Obs`), from-reads (`Fr`), happens-before
        (`Hb`, with the release/acquire clause `Sw`).
* §8.8  the coherence, atomicity (MD-21) and causality axioms.
* §8.9  no-thin-air, strengthened to acyclicity of program order and reads-from (MD-23).
* §8.10 data races (`Race`).
-/
import TIV.Sem.Memory

namespace TIV.Sem.MM

open TIV.Sem

/-- An execution's events as a list; an event is named by its index. -/
abbrev Events := List Event

def ev (es : Events) (i : Nat) : Event := es.getD i default

def Valid (es : Events) (i : Nat) : Prop := i < es.length

/-- A candidate execution over an arbitrary type `ι` of event names: the event of each name, and
the names that belong to the execution. The list form (`Events.exe`) names events by index; the
full-model semantics names them by (tile block, position in the block), so that a block prefix of
one execution is literally part of another (spec §5.5). -/
structure Exe (ι : Type) where
  ev : ι → Event
  dom : ι → Prop

def Events.exe (es : Events) : Exe Nat := ⟨ev es, Valid es⟩

section
variable {ι : Type} (G : Exe ι)

def IsR (i : ι) : Prop := G.dom i ∧ (G.ev i).kind = .read
def IsW (i : ι) : Prop := G.dom i ∧ (G.ev i).kind = .write
def SameLoc (i j : ι) : Prop := (G.ev i).addr = (G.ev j).addr

/-- §8.6, MD-1: program order is the dynamic execution order of one tile block. Two events of one
instruction instance (the lanes of a tile access, or the read and write of an atomic) are not
ordered. -/
def Po (i j : ι) : Prop := G.dom i ∧ G.dom j ∧ (G.ev i).blk = (G.ev j).blk ∧ (G.ev i).inst < (G.ev j).inst

/-- §8.7: restricted program order. Every public Tile IR memory operation is token-ordered (§8.5),
so the program-ordered clause never applies and rpo is program order intersected with waits-for.
Token dependencies (`deps`) are transitively closed by the interpreter, so rpo needs no closure. -/
def Rpo (i j : ι) : Prop :=
  G.dom i ∧ G.dom j ∧ (G.ev i).blk = (G.ev j).blk ∧ (G.ev i).inst ∈ (G.ev j).deps

/-- MD-19: `tl_blk` includes exactly the executing tile block; `device` and `sys` include every
tile block of the launch. -/
def _root_.TIV.Sem.Scope.incl : Scope → Nat → Nat → Bool
  | .tlBlk, own, other => own == other
  | .device, _, _ => true
  | .sys, _, _ => true

/-- §8.4, MD-20: two accesses to one location are morally strong exactly when they are related by
restricted program order, or each specifies a scope that includes the other's tile block. -/
def MoStrong (i j : ι) : Prop :=
  i ≠ j ∧ SameLoc G i j ∧
    (Rpo G i j ∨ Rpo G j i ∨
      ∃ si sj, (G.ev i).scope = some si ∧ (G.ev j).scope = some sj ∧
        si.incl (G.ev i).blk (G.ev j).blk = true ∧ sj.incl (G.ev j).blk (G.ev i).blk = true)

/-- §8.6: the read and the write of one atomic lane are related by RMW order. The interpreter tags an
atomic's lanes by lane index, so the pair is identified by tile block, instruction instance and tag
together. -/
def Rmw (i j : ι) : Prop :=
  IsR G i ∧ IsW G j ∧ (G.ev i).blk = (G.ev j).blk ∧ (G.ev i).inst = (G.ev j).inst ∧
    ∃ p, (G.ev i).rmw = some p ∧ (G.ev j).rmw = some p

def IsRelease (i : ι) : Prop := (G.ev i).ord = .release ∨ (G.ev i).ord = .acqRel
def IsAcquire (i : ι) : Prop := (G.ev i).ord = .acquire ∨ (G.ev i).ord = .acqRel

end

/-- A choice of reads-from and coherence order. `rf r = none` means `r` reads the initial value. -/
structure Witness (ι : Type) where
  rf : ι → Option ι
  co : ι → ι → Prop

section
variable {ι : Type} (G : Exe ι) (X : Witness ι)

def Rf (w r : ι) : Prop := X.rf r = some w

/-- §8.7: observation order, the transitive closure of morally strong reads-from and RMW order. -/
def Obs : ι → ι → Prop :=
  Relation.TransGen fun a b => MoStrong G a b ∧ (Rf X a b ∨ Rmw G a b)

/-- Reflexive-transitive closure of restricted program order (core Lean has only `TransGen`). -/
def RpoStar (a b : ι) : Prop := a = b ∨ Relation.TransGen (Rpo G) a b

/-- §8.7 (c): a release `a` synchronizes with an acquire `b` when some `c` at or rpo-after `a` is
observed by some `d` at or rpo-before `b`. -/
def Sw (a b : ι) : Prop :=
  IsRelease G a ∧ IsAcquire G b ∧ ∃ c d, RpoStar G a c ∧ Obs G X c d ∧ RpoStar G d b

/-- §8.7: happens-before, the transitive closure of restricted program order and synchronization. -/
def Hb : ι → ι → Prop := Relation.TransGen fun a b => Rpo G a b ∨ Sw G X a b

/-- §8.7: from-reads. A read is fr-before every write that is coherence-after the write it reads.
A read of the initial value is fr-before every write to its location (initial values are
co-first, MD-21). -/
def Fr (r w : ι) : Prop :=
  IsR G r ∧ IsW G w ∧ SameLoc G r w ∧ r ≠ w ∧
    match X.rf r with
    | some w' => X.co w' w
    | none => True

/-- §8.10: two accesses conflict when they access one location and at least one is a write. -/
def Conflict (i j : ι) : Prop :=
  G.dom i ∧ G.dom j ∧ i ≠ j ∧ SameLoc G i j ∧ (IsW G i ∨ IsW G j)

/-- §8.10: a data race is a conflicting pair that is neither happens-before ordered nor morally
strong. -/
def Race : Prop :=
  ∃ i j, Conflict G i j ∧ ¬ Hb G X i j ∧ ¬ Hb G X j i ∧ ¬ MoStrong G i j

/-- Well-formed reads-from: each read reads a write to its location with its value, or the initial
value. Writes and invalid indices read nothing. -/
def RfWf (init : Nat → Nat) : Prop :=
  ∀ r, IsR G r →
    match X.rf r with
    | some w => IsW G w ∧ SameLoc G w r ∧ (G.ev w).val = (G.ev r).val
    | none => (G.ev r).val = init (G.ev r).addr

/-- `co` relates only writes to one location, and is a strict partial order (§8.6). -/
def CoWf : Prop :=
  (∀ a b, X.co a b → IsW G a ∧ IsW G b ∧ SameLoc G a b) ∧
  (∀ a, ¬ X.co a a) ∧
  (∀ a b c, X.co a b → X.co b c → X.co a c)

/-- §8.6, MD-20: overlapping writes that are morally strong or happens-before ordered are related
in coherence order. -/
def CoTotalStrong : Prop :=
  ∀ a b, IsW G a → IsW G b → SameLoc G a b → a ≠ b →
    (MoStrong G a b ∨ Hb G X a b ∨ Hb G X b a) → X.co a b ∨ X.co b a

/-- §8.8 coherence: if a write happens before an overlapping write, it precedes it in coherence
order. -/
def Coherence : Prop :=
  ∀ a b, IsW G a → IsW G b → SameLoc G a b → Hb G X a b → X.co a b

/-- §8.8 atomicity, MD-21: the write an atomic's read reads precedes the atomic's own write in
coherence order, and no morally strong write falls between them. (Without the first part an atomic's
write could precede the write it read, losing the read's write: amended 24 Nov 2026.) -/
def Atomicity : Prop :=
  ∀ r w, Rmw G r w → (∀ w', X.rf r = some w' → X.co w' w) ∧ ∀ W, IsW G W → W ≠ w → MoStrong G W r →
    match X.rf r with
    | some w' => ¬ (X.co w' W ∧ X.co W w)
    | none => ¬ X.co W w

/-- §8.7: communication order, the union of reads-from, coherence order and from-reads (not closed
under transitivity). -/
def Comm (a b : ι) : Prop := Rf X a b ∨ X.co a b ∨ Fr G X a b

/-- §8.8 causality: "Relations in communication order cannot contradict happens before." No
communication edge runs against happens-before. NVIDIA's two bullets are instances: a read does not
read a write it happens before (`Rf`), and a read does not read a write coherence-before a write that
happens before it, nor the initial value then (`Fr`). As stated, the axiom constrains single
communication edges, not cycles of them; so, for example, two rpo-ordered relaxed reads of one
location may observe two writes against coherence order (CoRR). That is a weakening of PTX, which
NVIDIA §8.11 says is intended. -/
def Causality : Prop := ∀ a b, Comm G X a b → ¬ Hb G X b a

/-- MD-23 (strengthening §8.9): program order, reads-from and RMW order (an atomic lane's read
before its own write) together are acyclic. RMW order is needed because an atomic's read and write
share one instruction instance, so program order does not order them: without it, an atomic could
read its own write (for a failing CAS, any value it writes back), a value out of thin air. -/
def NoThinAir : Prop :=
  ∀ i, ¬ Relation.TransGen (fun a b => Po G a b ∨ Rf X a b ∨ Rmw G a b) i i

/-- A witness makes the execution consistent. -/
def Consistent (init : Nat → Nat) : Prop :=
  RfWf G X init ∧ CoWf G X ∧ CoTotalStrong G X ∧ Coherence G X ∧ Atomicity G X ∧
    Causality G X ∧ NoThinAir G X

end

/-- An execution is legal when some witness makes it consistent; it is racy when some consistent
witness exhibits a data race. -/
def Legal {ι : Type} (G : Exe ι) (init : Nat → Nat) : Prop := ∃ X, Consistent G X init

def RacyExec {ι : Type} (G : Exe ι) (init : Nat → Nat) : Prop := ∃ X, Consistent G X init ∧ Race G X

end TIV.Sem.MM
