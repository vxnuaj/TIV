/-
Memory events and the weak fragment of the CUDA Tile IR 13.5 memory model (spec §4.4, §5.1;
NVIDIA memory model §8.5 to §8.10).

* Each lane of a load or store is one Read or Write event (NVIDIA §8.1).
* `waitsFor a b`: b's instruction consumed a token produced (transitively) by a's instruction (§8.6).
* `rpo a b`: restricted program order, program order intersected with waits-for (§8.7). Program
  order is the dynamic execution order within a tile block (MD-1), recorded as the instance id.
* With only weak operations (no scopes, no release/acquire) moral strength reduces to rpo, and
  happens-before is rpo (§8.4, §8.7). Distinct tile blocks are never ordered.
* `race`: two conflicting events (same address, at least one write) unordered by happens-before
  (§8.10). This includes two lanes of one store writing the same address (internal overlap, §8.12.2)
  and conflicting accesses from different tile blocks.
* `consistentRF` (MD-17): every read returns the happens-before-latest write to its address, or the
  initial value. In race-free executions this is exactly what the coherence and causality axioms
  (§8.8) allow.
-/
import Std
import TIV.Sem.Value

namespace TIV.Sem

inductive Kind where
  | read | write
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Memory ordering semantics (NVIDIA §8.3; `AttrDefs.td` encodes them as 0 to 4 in this order). -/
inductive Ordering where
  | weak | relaxed | acquire | release | acqRel
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Memory scopes (NVIDIA §8.2; encoded as 0 to 2). -/
inductive Scope where
  | tlBlk | device | sys
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The ordering attributes of one memory access. The default is a weak access, which is
all v1 programs produce. -/
structure MemAttr where
  ord : Ordering := .weak
  scope : Option Scope := none
  rmw : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure Event where
  blk : Nat        -- tile block id
  inst : Nat       -- instruction instance id; allocated in dynamic program order (MD-1)
  kind : Kind
  addr : Nat
  val : Nat
  deps : List Nat  -- instruction instances this instance waits for (through tokens)
  /-- ordering of the access; v1 (weak fragment) events are `weak` -/
  ord : Ordering := .weak
  /-- scope, present exactly when `ord` is not `weak` (NVIDIA §8.2) -/
  scope : Option Scope := none
  /-- for one lane of an atomic, the identifier shared by its read and its write (RMW order, §8.6) -/
  rmw : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

def waitsFor (a b : Event) : Bool := b.deps.contains a.inst

/-- Restricted program order is program order intersected with waits-for (§8.7). A token can only
be consumed after it is produced, so waits-for already implies program order; the handler enforces
this by construction (every dependency is an earlier instance, `Meta.good_final`), and `rpo` is
therefore stated without a separate program-order test. -/
def rpo (a b : Event) : Bool := a.blk == b.blk && waitsFor a b

def hb (a b : Event) : Bool := rpo a b

def conflict (a b : Event) : Bool := a.addr == b.addr && (a.kind == .write || b.kind == .write)

/-! ### Specification-level definitions (lists, Props) -/

/-- No two conflicting events are unordered by happens-before (§8.10). Ordered pairs in trace order;
the relation is symmetric, so this is every pair. -/
def RaceFree (tr : List Event) : Prop :=
  tr.Pairwise fun a b => conflict a b = true → hb a b = true ∨ hb b a = true

def isWriteTo (x : Nat) (e : Event) : Bool := e.kind == .write && e.addr == x

/-- Value of address `x` after the writes of `tr` are applied in trace order. -/
def seqValue (tr : List Event) (init : Nat → Nat) (x : Nat) : Nat :=
  match (tr.filter (isWriteTo x)).getLast? with
  | some w => w.val
  | none => init x

/-- MD-17: the value a read must return, the last (in trace order) write to its address that
happens before it, else the initial value. In race-free traces whose order respects happens-before
this is the happens-before-maximal write. -/
def expectedRead (tr : List Event) (init : Nat → Nat) (r : Event) : Nat :=
  match (tr.filter (fun w => isWriteTo r.addr w && hb w r)).getLast? with
  | some w => w.val
  | none => init r.addr

def ConsistentRF (tr : List Event) (init : Nat → Nat) : Prop :=
  ∀ e ∈ tr, e.kind = .read → e.val = expectedRead tr init e

/-! ### Executable checks (used by the CLI and the tests) -/

def consistentRF (tr : Array Event) (init : Nat → Nat) : Bool :=
  tr.toList.all fun e => e.kind != .read || e.val == expectedRead tr.toList init e

/-- Race search grouped by address (`i < j` covers every unordered pair once). -/
def race? (tr : Array Event) : Option (Event × Event) := Id.run do
  let mut byAddr : Std.HashMap Nat (Array Event) := {}
  for e in tr do
    byAddr := byAddr.insert e.addr ((byAddr.getD e.addr #[]).push e)
  for (_, es) in byAddr.toList do
    for i in [0:es.size] do
      for j in [i+1:es.size] do
        let a := es[i]!
        let b := es[j]!
        if conflict a b && !hb a b && !hb b a then return some (a, b)
  return none

def raceFree (tr : Array Event) : Bool := (race? tr).isNone

end TIV.Sem
