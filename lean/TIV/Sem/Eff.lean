/-
The interaction layer of the semantics.

A kernel denotes a tree of effects (`Eff`): memory reads and writes, fresh instruction instances,
unspecified values (MD-3), reduction orders (MD-16) and tile-block switches. Its operations never see
the oracle. `handle o t s` interprets a tree against an oracle and the memory state, and is the only
place where memory, the event trace and the oracle meet. Every program-level meta-theorem is an
induction over `handle`, so it holds for every program.
-/
import Std
import TIV.Sem.Value
import TIV.Sem.Memory

namespace TIV.Sem

open TIV

inductive Fail where
  | ub (msg : String)
  | unsupported (msg : String)
  /-- A `loop` exceeded the iteration bound: the run is cut off as non-terminating (MD-26). Only
  `loopWhile` raises it; pure steps cannot (`Fail.pure`). -/
  | diverge
  deriving Repr, Inhabited, BEq, DecidableEq

/-- Errors of pure steps, which never diverge: `diverge` cannot arise from a pure step by
construction. -/
def Fail.pure : Fail → Fail
  | .diverge => .unsupported "divergence in a pure step"
  | e => e

inductive Eff (α : Type) where
  | ret (a : α)
  | fail (e : Fail)
  /-- start a new instruction instance; returns its id -/
  | fresh (k : Nat → Eff α)
  /-- one lane of a load; returns the value read -/
  | read (addr : Nat) (elem : ElemTy) (deps : List Nat) (k : Nat → Eff α)
  /-- one lane of a store -/
  | write (addr : Nat) (elem : ElemTy) (val : Nat) (deps : List Nat) (k : Eff α)
  /-- an unspecified lane value (MD-3) -/
  | unspec (k : Nat → Eff α)
  /-- the combination order of a reduction of the given length (MD-16) -/
  | order (len : Nat) (k : List Nat → Eff α)
  /-- subsequent events belong to this tile block -/
  | setBlk (b : Nat) (k : Eff α)
  /-- a pause with no effect; loops yield here so the (tail-recursive) handler drives iteration -/
  | tick (k : Unit → Eff α)
  /-- the next memory access has these ordering attributes; v1 programs never emit it -/
  | attr (a : MemAttr) (k : Eff α)
  deriving Inhabited

def Eff.bind : Eff α → (α → Eff β) → Eff β
  | .ret a, f => f a
  | .fail e, _ => .fail e
  | .fresh k, f => .fresh fun n => (k n).bind f
  | .read a e d k, f => .read a e d fun v => (k v).bind f
  | .write a e v d k, f => .write a e v d (k.bind f)
  | .unspec k, f => .unspec fun v => (k v).bind f
  | .order n k, f => .order n fun l => (k l).bind f
  | .setBlk b k, f => .setBlk b (k.bind f)
  | .tick k, f => .tick fun u => (k u).bind f
  | .attr a k, f => .attr a (k.bind f)

instance : Monad Eff where
  pure := .ret
  bind := Eff.bind

structure Oracle where
  /-- `none`: canonical, a read returns the current memory value. `some f`: a read returns
  `f trace e`, where `trace` is the trace so far and `e` the pending read event (whose `val` holds
  the canonical value). -/
  read : Option (List Event → Event → Nat) := none
  /-- value of the k-th unspecified lane (MD-3) -/
  unspec : Nat → Nat := fun _ => 0
  /-- order in which the k-th reduction (of the given length) combines its elements (MD-16) -/
  reduceOrder : Nat → Nat → List Nat := fun _ n => List.range n

def Oracle.canonical : Oracle := {}

/-- The order the k-th reduction of length `n` uses: the oracle's choice when it is a permutation
of `0..n-1`, else the canonical order (MD-16: every element is combined exactly once). -/
def Oracle.orderOf (o : Oracle) (k n : Nat) : List Nat :=
  let l := o.reduceOrder k n
  if l.isPerm (List.range n) then l else List.range n

/-- The same choices of unspecified values and reduction orders, with canonical reads. -/
def Oracle.canon (o : Oracle) : Oracle := { o with read := none }

structure Alloc where
  base : Nat
  elem : ElemTy
  data : Array Nat     -- initial contents (never mutated; memory lives in `HS.mem`)
  writable : Bool
  deriving Repr, Inhabited

/-- Validate an access: in bounds of one allocation, of its element type, aligned, and writable for
stores. -/
def accessL (addr : Nat) (elem : ElemTy) (isWrite : Bool) : List Alloc → Option Fail
  | [] => some (.ub s!"out-of-bounds access at address {addr}")
  | a :: as =>
    let sz := a.elem.size
    if a.base ≤ addr && addr < a.base + a.data.size * sz then
      if a.elem != elem then some (.ub s!"access of {elem.render} to an allocation of {a.elem.render}")
      else if (addr - a.base) % sz != 0 then some (.ub "misaligned access")
      else if isWrite && !a.writable then some (.ub "write to a read-only allocation")
      else none
    else accessL addr elem isWrite as

def access (allocs : Array Alloc) (addr : Nat) (elem : ElemTy) (isWrite : Bool) : Option Fail :=
  accessL addr elem isWrite allocs.toList

/-- What an access depends on: everything but the initial contents. -/
def Alloc.shape (a : Alloc) : Nat × ElemTy × Nat × Bool := (a.base, a.elem, a.data.size, a.writable)

def initAt (allocs : Array Alloc) (addr : Nat) : Nat :=
  match allocs.find? (fun a => a.base ≤ addr && addr < a.base + a.data.size * a.elem.size) with
  | some a => a.data[(addr - a.base) / a.elem.size]!
  | none => 0

/-- Handler state. -/
structure HS where
  allocs : Array Alloc
  mem : Std.HashMap Nat Nat := {}
  trace : Array Event := #[]
  blk : Nat := 0
  cur : Nat := 0
  next : Nat := 0
  nunspec : Nat := 0
  nreduce : Nat := 0
  /-- attributes of the next memory access, reset after it -/
  attr : MemAttr := {}

def HS.init (s : HS) : Nat → Nat := initAt s.allocs

/-- The pending event of a memory access. Dependencies are restricted to earlier instances, which is
a no-op for every token the interpreter can build (tokens carry ids returned by `fresh`). -/
def HS.event (s : HS) (kind : Kind) (addr val : Nat) (deps : List Nat) : Event :=
  { blk := s.blk, inst := s.cur, kind, addr, val, deps := deps.filter (· < s.cur),
    ord := s.attr.ord, scope := s.attr.scope, rmw := s.attr.rmw }

def HS.readEv (s : HS) (addr : Nat) (deps : List Nat) : Event :=
  s.event .read addr (s.mem.getD addr (s.init addr)) deps

def HS.pushRead (s : HS) (e : Event) (v : Nat) : HS := { s with trace := s.trace.push { e with val := v }, attr := {} }

def HS.pushWrite (s : HS) (addr v : Nat) (deps : List Nat) : HS :=
  { s with mem := s.mem.insert addr v, trace := s.trace.push (s.event .write addr v deps), attr := {} }

def HS.fresh (s : HS) : HS := { s with cur := s.next, next := s.next + 1 }

/-- The oracle's answer to a pending read (canonical: the current memory value). -/
def Oracle.answer (o : Oracle) (s : HS) (e : Event) : Nat :=
  match o.read with
  | none => e.val
  | some f => f s.trace.toList e

def handle (o : Oracle) : Eff α → HS → Except Fail α × HS
  | .ret a, s => (.ok a, s)
  | .fail e, s => (.error e, s)
  | .fresh k, s => handle o (k s.next) s.fresh
  | .read addr e deps k, s =>
    match access s.allocs addr e false with
    | some err => (.error err, s)
    | none => handle o (k (o.answer s (s.readEv addr deps))) (s.pushRead (s.readEv addr deps) (o.answer s (s.readEv addr deps)))
  | .write addr e v deps k, s =>
    match access s.allocs addr e true with
    | some err => (.error err, s)
    | none => handle o k (s.pushWrite addr v deps)
  | .unspec k, s => handle o (k (o.unspec s.nunspec)) { s with nunspec := s.nunspec + 1 }
  | .order n k, s => handle o (k (o.orderOf s.nreduce n)) { s with nreduce := s.nreduce + 1 }
  | .setBlk b k, s => handle o k { s with blk := b }
  | .tick k, s => handle o (k ()) s
  | .attr a k, s => handle o k { s with attr := a }

/-- Executable handler with a step budget (for the CLI and tests). It agrees with `handle` whenever
it finishes (`Meta.handleB_sound`); `none` means the budget ran out. -/
def handleB (o : Oracle) : Nat → Eff α → HS → Option (Except Fail α × HS)
  | 0, _, _ => none
  | n + 1, t, s =>
    match t with
    | .ret a => some (.ok a, s)
    | .fail e => some (.error e, s)
    | .fresh k => handleB o n (k s.next) s.fresh
    | .read addr e deps k =>
      match access s.allocs addr e false with
      | some err => some (.error err, s)
      | none => handleB o n (k (o.answer s (s.readEv addr deps))) (s.pushRead (s.readEv addr deps) (o.answer s (s.readEv addr deps)))
    | .write addr e v deps k =>
      match access s.allocs addr e true with
      | some err => some (.error err, s)
      | none => handleB o n k (s.pushWrite addr v deps)
    | .unspec k => handleB o n (k (o.unspec s.nunspec)) { s with nunspec := s.nunspec + 1 }
    | .order m k => handleB o n (k (o.orderOf s.nreduce m)) { s with nreduce := s.nreduce + 1 }
    | .setBlk b k => handleB o n k { s with blk := b }
    | .tick k => handleB o n (k ()) s
    | .attr a k => handleB o n k { s with attr := a }

end TIV.Sem
