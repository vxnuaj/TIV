/-
Contract JSON v1 (spec §6.2): strict schema validation against the kernel's parameter types, and
elaboration into an executable admissibility predicate over launch states.

Validation is closed: unknown keys, missing keys, defaulted fields, duplicate ids, unbound
parameters and unused allocations are all `INVALID_INPUT`. Allocation element types follow §4.2 and
the §4.6 float extension. Satisfiability of the contract (non-vacuity, spec §5.2) is a separate proof
obligation. Here only directly contradictory integer ranges are rejected.
-/
import Lean.Data.Json
import TIV.Syntax

namespace TIV.Contract

open Lean (Json)
open TIV

abbrev R := Except String

structure Allocation where
  id : String
  elem : ElemTy
  count : Nat
  align : Nat
  writable : Bool
  /-- fixed initial contents (a module `global`), else arbitrary -/
  init : Option (List Nat) := none
  /-- the replica count of multicast storage (MD-30) on its first replica, else 0 -/
  replicas : Nat := 0
  deriving Repr, BEq

inductive Binding where
  | pointer (alloc : String) (offset : Nat)
  | integer (width : Nat) (smin smax : Option Int)
  deriving Repr, BEq

inductive Term where
  | arg (i : Nat)
  | const (c : Int)
  | elemCount (alloc : String)
  | add (a b : Term)
  deriving Repr, BEq

structure Relation where
  signed : Bool
  lhs : Term
  op : String
  rhs : Term
  deriving Repr, BEq

structure Contract where
  entry : String
  grid : Nat
  allocs : List Allocation
  args : List (Nat × Binding)
  relations : List Relation
  deriving Repr

def elemSize : ElemTy → Nat
  | .int 1 | .int 8 | .float "f8E4M3FN" | .float "f8E5M2" | .float "f8E8M0FNU" | .float "f8E5M3FNU" => 1
  | .int 16 | .float "f16" | .float "bf16" => 2
  | .int 32 | .float "f32" | .float "tf32" => 4
  | .int 64 | .float "f64" => 8
  | _ => 0

def parseElemName (s : String) : R ElemTy :=
  match s with
  | "i1" => pure (.int 1) | "i8" => pure (.int 8) | "i16" => pure (.int 16)
  | "i32" => pure (.int 32) | "i64" => pure (.int 64)
  | "f16" | "bf16" | "f32" | "f64" | "tf32" | "f8E4M3FN" | "f8E5M2" | "f8E8M0FNU" | "f8E5M3FNU" => pure (.float s)
  | _ => throw s!"unsupported element_type {s}"

def obj (j : Json) (what : String) (required : List String) (optional : List String := []) : R (List (String × Json)) := do
  let .obj kvs := j | throw s!"{what} must be an object"
  let keys := kvs.toArray.toList.map (·.1)
  for k in keys do
    if !(required.contains k || optional.contains k) then throw s!"{what}: undeclared key {k}"
  for k in required do
    if !keys.contains k then throw s!"{what}: missing key {k}"
  return kvs.toArray.toList

def field (kvs : List (String × Json)) (k : String) : Option Json := (kvs.find? (·.1 == k)).map (·.2)
def getStr (kvs : List (String × Json)) (k : String) (what : String) : R String := do
  match field kvs k with | some (.str s) => pure s | _ => throw s!"{what}: {k} must be a string"
def getInt (kvs : List (String × Json)) (k : String) (what : String) : R Int := do
  match field kvs k with
  | some (.num n) => if n.exponent == 0 then pure n.mantissa else throw s!"{what}: {k} must be an integer"
  | _ => throw s!"{what}: {k} must be an integer"
def getBool (kvs : List (String × Json)) (k : String) (what : String) : R Bool := do
  match field kvs k with | some (.bool b) => pure b | _ => throw s!"{what}: {k} must be a boolean"
def getArr (kvs : List (String × Json)) (k : String) (what : String) : R (List Json) := do
  match field kvs k with | some (.arr a) => pure a.toList | _ => throw s!"{what}: {k} must be an array"

def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

def sRange (w : Nat) : Int × Int := (-(2 ^ (w - 1) : Int), (2 ^ (w - 1) : Int) - 1)

partial def parseTerm (j : Json) : R Term := do
  let .obj kvs := j | throw "relation term must be an object"
  match kvs.toArray.toList with
  | [("arg", .num n)] => if n.exponent == 0 && n.mantissa ≥ 0 then pure (.arg n.mantissa.toNat) else throw "arg must be a natural number"
  | [("const", .num n)] => if n.exponent == 0 then pure (.const n.mantissa) else throw "const must be an integer"
  | [("element_count", .str a)] => pure (.elemCount a)
  | [("add", .arr xs)] =>
    match xs.toList with
    | [a, b] => return .add (← parseTerm a) (← parseTerm b)
    | _ => throw "add takes exactly two terms"
  | _ => throw "relation term must be one of arg, const, element_count, add"

partial def termRefs : Term → List Nat × List String
  | .arg i => ([i], [])
  | .const _ => ([], [])
  | .elemCount a => ([], [a])
  | .add a b => let (x, y) := termRefs a; let (u, v) := termRefs b; (x ++ u, y ++ v)

/-- Validate a contract against the kernel's name and parameter types (rank-0 tiles). `globals`: the
module's `global`s (symbol, element type, initial bits, writable). Each becomes an
allocation with fixed contents, bound to the pointer parameter after the entry's own (`elabKernel`). -/
def validate (j : Json) (kernel : String) (params : List Ty) (globals : List (String × ElemTy × List Nat × Bool) := [])
    (allocas : List (String × ElemTy × Nat) := []) : R Contract := do
  let top ← obj j "contract" ["schema_version", "tile_ir_version", "entry", "grid", "allocations", "arguments", "relations"]
  if (← getInt top "schema_version" "contract") != 1 then throw "schema_version must be 1"
  if (← getStr top "tile_ir_version" "contract") != "13.5" then throw "tile_ir_version must be \"13.5\""
  let entry ← getStr top "entry" "contract"
  if entry != kernel then throw s!"entry {entry} does not match the kernel {kernel}"
  let grid ← match (← getArr top "grid" "contract") with
    | [.num a, .num b, .num c] =>
      -- NVIDIA limits each grid dimension to 2^24 - 1 (get_tile_block_id, get_num_tile_blocks)
      if a.exponent == 0 && b == 1 && c == 1 && a.mantissa ≥ 1 && a.mantissa < 16777216 then pure a.mantissa.toNat
      else throw "grid must be [n, 1, 1] with 1 <= n <= 2^24 - 1"
    | _ => throw "grid must be [n, 1, 1]"
  -- allocations
  let mut allocs : Array Allocation := #[]
  for a in (← getArr top "allocations" "contract") do
    let kv ← obj a "allocation" ["id", "element_type", "element_count", "alignment_bytes", "writable"] ["replicas"]
    let id ← getStr kv "id" "allocation"
    if allocs.any (·.id == id) then throw s!"duplicate allocation id {id}"
    let elem ← parseElemName (← getStr kv "element_type" s!"allocation {id}")
    let count ← getInt kv "element_count" s!"allocation {id}"
    if count ≤ 0 then throw s!"allocation {id}: element_count must be strictly positive"
    let align ← getInt kv "alignment_bytes" s!"allocation {id}"
    if align ≤ 0 || !isPow2 align.toNat || align.toNat < elemSize elem then
      throw s!"allocation {id}: alignment_bytes must be a power of two of at least the element size"
    -- launches place allocations at multiples of 256 (`Sem.layout`) and admit alignments up to 256 only:
    -- a larger one would leave the contract with no launch
    if align > 256 then
      throw s!"allocation {id}: alignment_bytes above 256 is not supported (launches place allocations 256-byte aligned)"
    let wr ← getBool kv "writable" s!"allocation {id}"
    -- MD-30: multicast storage of `replicas` copies (one per device of the multicast group, at
    -- least 2), laid out as consecutive allocations `id`, `id#1`, ...
    let reps ← if (field kv "replicas").isSome then getInt kv "replicas" s!"allocation {id}" else pure 1
    if (field kv "replicas").isSome && (reps < 2 || reps > 64) then
      throw s!"allocation {id}: replicas must be between 2 and 64"
    for r in [0:reps.toNat] do
      let rid := if r == 0 then id else s!"{id}#{r}"
      if allocs.any (·.id == rid) then throw s!"duplicate allocation id {rid}"
      allocs := allocs.push { id := rid, elem, count := count.toNat, align := align.toNat, writable := wr, replicas := if r == 0 && reps ≥ 2 then reps.toNat else 0 }
  -- arguments
  let mut args : Array (Nat × Binding) := #[]
  for a in (← getArr top "arguments" "contract") do
    let .obj kvs0 := a | throw "argument must be an object"
    let kind := match kvs0.toArray.toList.find? (·.1 == "kind") with | some (_, .str s) => s | _ => ""
    let kv ← if kind == "pointer" then obj a "argument" ["index", "kind", "allocation", "element_offset"]
      else if kind == "integer" then obj a "argument" ["index", "kind", "type"] ["signed_min", "signed_max"]
      else if kind == "float" then obj a "argument" ["index", "kind", "type", "bits"]
      else throw "argument kind must be \"pointer\", \"integer\" or \"float\""
    let idx ← getInt kv "index" "argument"
    if idx < 0 || idx.toNat ≥ params.length then throw s!"argument index {idx} is out of range"
    let i := idx.toNat
    if args.any (·.1 == i) then throw s!"argument {i} is bound twice"
    let pty := params[i]!
    if kind == "pointer" then
      let aid ← getStr kv "allocation" s!"argument {i}"
      let some al := allocs.find? (·.id == aid) | throw s!"argument {i}: unknown allocation {aid}"
      let off ← getInt kv "element_offset" s!"argument {i}"
      if off < 0 || off.toNat ≥ al.count then throw s!"argument {i}: element_offset must lie inside allocation {aid}"
      match pty with
      | .tile [] (.ptr e a) =>
        if e != al.elem then throw s!"argument {i}: pointee {e.render} does not match allocation {aid} of {al.elem.render}"
        let mc := a.any fun x => (x.splitOn "multicast").length > 1
        if mc && al.replicas < 2 then throw s!"argument {i}: a multicast pointer needs an allocation with replicas (MD-30)"
      | _ => throw s!"argument {i}: parameter {pty.render} is not a pointer"
      args := args.push (i, .pointer aid off.toNat)
    else if kind == "float" then
      -- A float scalar with one fixed bit pattern: passed as its bits (the semantics passes every
      -- scalar argument as bits), so it is the one-value range of those bits read signed.
      let t ← getStr kv "type" s!"argument {i}"
      let w ← match t with
        | "f16" | "bf16" => pure 16 | "f32" => pure 32 | "f64" => pure 64
        | _ => throw s!"argument {i}: unsupported float type {t}"
      if pty != .tile [] (.float t) then throw s!"argument {i}: type {t} does not match parameter {pty.render}"
      let b ← getInt kv "bits" s!"argument {i}"
      if b < 0 || b ≥ 2 ^ w then throw s!"argument {i}: bits must fit in {w} bits"
      let v : Int := if b ≥ 2 ^ (w - 1) then b - 2 ^ w else b
      args := args.push (i, .integer w (some v) (some v))
    else
      let w ← match (← getStr kv "type" s!"argument {i}") with
        | "i1" => pure 1 | "i8" => pure 8 | "i16" => pure 16 | "i32" => pure 32 | "i64" => pure 64
        | t => throw s!"argument {i}: unsupported integer type {t}"
      if pty != .tile [] (.int w) then throw s!"argument {i}: type i{w} does not match parameter {pty.render}"
      let hasMin := (field kv "signed_min").isSome
      let hasMax := (field kv "signed_max").isSome
      if hasMin != hasMax then throw s!"argument {i}: signed_min and signed_max must be given together"
      let mut range : Option Int × Option Int := (none, none)
      if hasMin then
        let lo ← getInt kv "signed_min" s!"argument {i}"
        let hi ← getInt kv "signed_max" s!"argument {i}"
        let (tlo, thi) := sRange w
        if lo < tlo || hi > thi then throw s!"argument {i}: range is not valid for i{w}"
        if lo > hi then throw s!"argument {i}: empty range (contradictory contract)"
        range := (some lo, some hi)
      args := args.push (i, .integer w range.1 range.2)
  for k in [0:params.length] do
    if !args.any (·.1 == k) then throw s!"parameter {k} is not bound"
  for ((name, e, bits, wr), gi) in globals.zipIdx do
    if bits.isEmpty then throw s!"global {name} has no elements"
    if allocs.any (·.id == "@" ++ name) then throw s!"allocation id @{name} is taken"
    let al : Allocation := ⟨"@" ++ name, e, bits.length, elemSize e, wr, some bits, 0⟩
    allocs := allocs.push al
    args := args.push (params.length + gi, .pointer ("@" ++ name) 0)
  -- MD-29: each top-level `alloca` site is an allocation of one slice per tile block, contents arbitrary
  for ((res, e, stride), ai) in allocas.zipIdx do
    if allocs.any (·.id == "&" ++ res) then throw s!"allocation id &{res} is taken"
    let al : Allocation := ⟨"&" ++ res, e, grid * stride, elemSize e, true, none, 0⟩
    allocs := allocs.push al
    args := args.push (params.length + globals.length + ai, .pointer ("&" ++ res) 0)
  -- MD-30: each multicast pointer parameter takes two hidden i32 arguments after the allocas: the
  -- replica count R and the replica stride D in elements (`Sem.layout` spaces equal allocations
  -- evenly, so replica r starts r * D elements after replica 0)
  let hbase := params.length + globals.length + allocas.length
  let mcps := (params.zipIdx.filter fun (t, _) => match t with
    | .tile [] (.ptr _ (some a)) => (a.splitOn "multicast").length > 1
    | _ => false).map (·.2)
  for (pi, jx) in mcps.zipIdx do
    let some (_, .pointer aid _) := args.find? (·.1 == pi) | throw s!"argument {pi}: a multicast pointer must be bound to an allocation"
    let some al := allocs.find? (·.id == aid) | throw s!"argument {pi}: unknown allocation {aid}"
    let esz := elemSize al.elem
    let strideB := (max (esz * al.count) 1 + 256 + 255) / 256 * 256
    -- the hidden stride is a signed i32 argument
    if strideB / esz ≥ 2 ^ 31 then throw s!"allocation {aid}: replicas too large for the i32 replica stride (MD-30)"
    args := args.push (hbase + 2 * jx, .integer 32 (some al.replicas) (some al.replicas))
    args := args.push (hbase + 2 * jx + 1, .integer 32 (some (strideB / esz : Nat)) (some (strideB / esz : Nat)))
  for al in allocs do
    -- replicas 1 .. R-1 of multicast storage are reached through the multicast pointer (MD-30)
    let isReplica := allocs.any fun b => (List.range b.replicas).any fun r => r ≥ 1 && al.id == s!"{b.id}#{r}"
    if !isReplica && !args.any (fun (_, b) => b == .pointer al.id (match b with | .pointer _ o => o | _ => 0)) then
      if !args.any (fun (_, b) => match b with | .pointer x _ => x == al.id | _ => false) then
        throw s!"allocation {al.id} is not used by any argument"
  -- relations
  let mut rels : Array Relation := #[]
  for r in (← getArr top "relations" "contract") do
    let kv ← obj r "relation" ["signedness", "lhs", "op", "rhs"]
    let sg ← match (← getStr kv "signedness" "relation") with
      | "signed" => pure true | "unsigned" => pure false | s => throw s!"relation signedness {s}"
    let op ← getStr kv "op" "relation"
    if !["le", "lt", "eq"].contains op then throw s!"relation op {op} must be le, lt or eq"
    let lhs ← parseTerm ((field kv "lhs").getD .null)
    let rhs ← parseTerm ((field kv "rhs").getD .null)
    let (is, as) := let (a, b) := termRefs lhs; let (c, d) := termRefs rhs; (a ++ c, b ++ d)
    for i in is do
      match args.find? (·.1 == i) with
      | some (_, .integer _ _ _) => pure ()
      | _ => throw s!"relation refers to argument {i}, which is not an integer argument"
    for a in as do
      if !allocs.any (·.id == a) then throw s!"relation refers to unknown allocation {a}"
    rels := rels.push { signed := sg, lhs, op, rhs }
  return { entry, grid, allocs := allocs.toList, args := args.toList, relations := rels.toList }

/-! ### Elaboration: admissibility of a launch state -/

/-- A launch state as far as the contract constrains it: the grid and the bit patterns of the
integer arguments. Allocation contents are universally quantified (spec §6.2), so they are not part
of the predicate. The memory model extends this. -/
structure LaunchState where
  grid : Nat
  intArgs : List (Nat × Nat)   -- argument index ↦ bit pattern

def toSigned (w v : Nat) : Int := if v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

def Contract.width (c : Contract) (i : Nat) : Nat :=
  match c.args.find? (·.1 == i) with | some (_, .integer w _ _) => w | _ => 64

partial def Contract.evalTerm (c : Contract) (s : LaunchState) (signed : Bool) : Term → Int
  | .arg i => let v := ((s.intArgs.find? (·.1 == i)).map (·.2)).getD 0
              if signed then toSigned (c.width i) v else v
  | .const k => k
  | .elemCount a => ((c.allocs.find? (·.id == a)).map (fun x => (x.count : Int))).getD 0
  | .add a b => c.evalTerm s signed a + c.evalTerm s signed b

def Contract.admits (c : Contract) (s : LaunchState) : Bool :=
  s.grid == c.grid &&
  c.args.all (fun (i, b) => match b with
    | .pointer _ _ => true
    | .integer w lo hi =>
      match s.intArgs.find? (·.1 == i) with
      | none => false
      | some (_, v) => v < 2 ^ w &&
          (match lo with | some l => toSigned w v ≥ l | none => true) &&
          (match hi with | some h => toSigned w v ≤ h | none => true)) &&
  c.relations.all (fun r =>
    let a := c.evalTerm s r.signed r.lhs
    let b := c.evalTerm s r.signed r.rhs
    match r.op with | "le" => a ≤ b | "lt" => a < b | _ => a == b)

end TIV.Contract
