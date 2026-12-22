/-
Litmus executions for the full memory model, stated as executions with fixed read values (an
outcome) and checked against NVIDIA §8 as formalized in `TIV.Sem.MemModel`. Addresses: x = 0,
y = 4, the lock `l` = 8, data `d` = 12; every location starts at 0.

`legalB` decides whether the outcome is allowed; `racyB` whether an allowed execution races.
-/
import TIV.Sem.MemCheck

namespace TIV.Litmus.MM

open TIV.Sem TIV.Sem.MM

def x := 0
def y := 4
def l := 8
def d := 12

/-- An access: tile block, instance, kind, address, value, token dependencies, ordering, scope. -/
def acc (blk inst : Nat) (k : Kind) (a v : Nat) (deps : List Nat := []) (o : Sem.Ordering := .weak)
    (sc : Option Scope := none) (rmw : Option Nat := none) : Event :=
  { blk, inst, kind := k, addr := a, val := v, deps, ord := o, scope := sc, rmw }

def init0 : Nat → Nat := fun _ => 0

/-- Message passing with weak accesses across tile blocks: allowed, and racy (weak accesses cannot
communicate between tile blocks, §8.2). -/
def mpWeak : Events :=
  [acc 0 0 .write x 1, acc 0 1 .write y 1 [0], acc 1 0 .read y 1, acc 1 1 .read x 0 [0]]

/-- Message passing with a release store and an acquire load of the flag (device scope): the stale
outcome (flag 1, data 0) is forbidden. -/
def mpRelAcqStale : Events :=
  [acc 0 0 .write x 1, acc 0 1 .write y 1 [0] .release (some .device),
   acc 1 0 .read y 1 [] .acquire (some .device), acc 1 1 .read x 0 [0]]

/-- The same with the fresh outcome (flag 1, data 1): allowed and race-free. -/
def mpRelAcqFresh : Events :=
  [acc 0 0 .write x 1, acc 0 1 .write y 1 [0] .release (some .device),
   acc 1 0 .read y 1 [] .acquire (some .device), acc 1 1 .read x 1 [0]]

/-- Message passing with a relaxed flag: no synchronization, so the stale outcome is allowed and the
weak data accesses race. -/
def mpRelaxed : Events :=
  [acc 0 0 .write x 1, acc 0 1 .write y 1 [0] .relaxed (some .device),
   acc 1 0 .read y 1 [] .relaxed (some .device), acc 1 1 .read x 0 [0]]

/-- Store buffering with relaxed accesses: both reads see 0. Allowed and race-free (morally strong). -/
def sbRelaxed : Events :=
  [acc 0 0 .write x 1 [] .relaxed (some .device), acc 0 1 .read y 0 [] .relaxed (some .device),
   acc 1 0 .write y 1 [] .relaxed (some .device), acc 1 1 .read x 0 [] .relaxed (some .device)]

/-- Load buffering with relaxed accesses: both reads see the other block's later write. Forbidden by
MD-23 (program order and reads-from acyclic). -/
def lbRelaxed : Events :=
  [acc 0 0 .read x 1 [] .relaxed (some .device), acc 0 1 .write y 1 [] .relaxed (some .device),
   acc 1 0 .read y 1 [] .relaxed (some .device), acc 1 1 .write x 1 [] .relaxed (some .device)]

/-- CoRR with relaxed accesses: two token-ordered reads see the write, then the initial value.
Allowed by NVIDIA §8.8 as written (causality constrains single communication edges). -/
def corrRelaxed : Events :=
  [acc 0 0 .write x 1 [] .relaxed (some .device),
   acc 1 0 .read x 1 [] .relaxed (some .device), acc 1 1 .read x 0 [0] .relaxed (some .device)]

/-- CoRR within one tile block: the write is token-ordered before both reads. Forbidden (causality:
the second read is from-reads before a write that happens before it). -/
def corrSameBlock : Events :=
  [acc 0 0 .write x 1, acc 0 1 .read x 1 [0], acc 0 2 .read x 0 [0, 1]]

/-- Two tile blocks both acquire a lock with `atomic_cas` (0 to 1): forbidden by atomicity. -/
def casBothWin : Events :=
  [acc 0 0 .read l 0 [] .acquire (some .device) (some 0), acc 0 0 .write l 1 [] .acquire (some .device) (some 0),
   acc 1 0 .read l 0 [] .acquire (some .device) (some 1), acc 1 0 .write l 1 [] .acquire (some .device) (some 1)]

/-- Two relaxed atomic increments that both read 0: forbidden by atomicity. -/
def incLost : Events :=
  [acc 0 0 .read x 0 [] .relaxed (some .device) (some 0), acc 0 0 .write x 1 [] .relaxed (some .device) (some 0),
   acc 1 0 .read x 0 [] .relaxed (some .device) (some 1), acc 1 0 .write x 1 [] .relaxed (some .device) (some 1)]

/-- Two relaxed atomic increments, the second reading the first: allowed and race-free. -/
def incOk : Events :=
  [acc 0 0 .read x 0 [] .relaxed (some .device) (some 0), acc 0 0 .write x 1 [] .relaxed (some .device) (some 0),
   acc 1 0 .read x 1 [] .relaxed (some .device) (some 1), acc 1 0 .write x 2 [] .relaxed (some .device) (some 1)]

/-- The `LayerNorm_1` lock pattern. Block 0 takes the lock (`atomic_cas` acquire), writes `d`
(weak), and releases (`atomic_rmw xchg` release). Block 1 takes the lock from block 0's release and
reads `d`. Seeing the write is allowed and race-free; seeing the stale value is forbidden. -/
def lockHandoff (dv : Nat) : Events :=
  [acc 0 0 .read l 0 [] .acquire (some .device) (some 0), acc 0 0 .write l 1 [] .acquire (some .device) (some 0),
   acc 0 1 .write d 1 [0],
   acc 0 2 .read l 1 [0, 1] .release (some .device) (some 1), acc 0 2 .write l 0 [0, 1] .release (some .device) (some 1),
   acc 1 0 .read l 0 [] .acquire (some .device) (some 2), acc 1 0 .write l 1 [] .acquire (some .device) (some 2),
   acc 1 1 .read d dv [0]]

/-- The same without the lock in block 1 (it reads `d` directly): racy. -/
def lockSkipped : Events :=
  [acc 0 0 .read l 0 [] .acquire (some .device) (some 0), acc 0 0 .write l 1 [] .acquire (some .device) (some 0),
   acc 0 1 .write d 1 [0],
   acc 0 2 .read l 1 [0, 1] .release (some .device) (some 1), acc 0 2 .write l 0 [0, 1] .release (some .device) (some 1),
   acc 1 0 .read d 1]

/-- `tl_blk` scope does not make accesses of different tile blocks morally strong: racy. -/
def sbTlBlk : Events :=
  [acc 0 0 .write x 1 [] .relaxed (some .tlBlk), acc 1 0 .read x 1 [] .relaxed (some .tlBlk)]

/-- A failing `atomic_cas` that reads its own write-back (value 7, from nowhere): forbidden by MD-23
with RMW order; before RMW order was added it was legal, since the read and the write share one
instruction instance and program order does not order them. -/
def casSelfRead : Events :=
  [acc 0 0 .read l 7 [] .acquire (some .device) (some 0), acc 0 0 .write l 7 [] .acquire (some .device) (some 0)]

/-- `incOk` with the interpreter's tagging: both atomics tag their single lane 0. Legal and
race-free; RMW order must not pair one block's read with the other block's write. -/
def incOkLaneTags : Events :=
  [acc 0 0 .read x 0 [] .relaxed (some .device) (some 0), acc 0 0 .write x 1 [] .relaxed (some .device) (some 0),
   acc 1 0 .read x 1 [] .relaxed (some .device) (some 0), acc 1 0 .write x 2 [] .relaxed (some .device) (some 0)]

/-- A relaxed store x := 1 in block 0 and an atomic add in block 1 that reads it and writes 2. -/
def rmwAfterStore : Events :=
  [acc 0 0 .write x 1 [] .relaxed (some .device),
   acc 1 0 .read x 1 [] .relaxed (some .device) (some 0), acc 1 0 .write x 2 [] .relaxed (some .device) (some 0)]

/-- The witness in which the add's write precedes, in coherence order, the store it read. -/
def rmwBackwards : WitnessB := { rf := [none, some 0, none], co := [(2, 0)] }

end TIV.Litmus.MM
