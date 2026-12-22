/-
Fragment membership (spec §4 including the revision 3 extensions of §4.6) and well-formedness
typing for imported programs (spec §6.2 statuses `UNSUPPORTED` and `INVALID_INPUT`).

`coverage` answers whether a program lies in TIV-Core-13.5 and names the first reason it does
not. `typecheck` checks SSA scoping, per-operation typing rules, region structure and terminators.
Attribute values are decoded here from their verbatim text.
-/
import TIV.Syntax
import TIV.Parse
import TIV.Sem.Exec

namespace TIV.Fragment

open TIV

abbrev R := Except String

/-! ### Operation and type allowlists -/

def coreOps : List String :=
  ["module", "entry", "return", "constant", "iota", "addi", "subi", "muli", "divi", "remi", "mini",
   "maxi", "cmpi", "andi", "ori", "xori", "exti", "trunci", "select", "broadcast", "reshape",
   "permute", "offset", "get_tile_block_id", "get_num_tile_blocks", "make_tensor_view",
   "make_partition_view", "get_tensor_shape", "get_index_space_shape", "make_token", "join_tokens",
   "load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko", "assume", "if", "for",
   "continue", "yield", "shli", "shri", "extract", "insert", "cat", "loop", "break",
   -- (spec §5.5)
   "atomic_cas_tko", "atomic_rmw_tko", "atomic_red_view_tko", "memory_fence_alias_tko", "gdc_wait_tko", "gdc_launch_dependents_tko",
   "negi", "absi", "mulhii", "bitcast", "ptr_to_int", "int_to_ptr", "ptr_to_ptr", "pack", "unpack", "assert",
   "print_tko", "get_global", "make_strided_view", "make_gather_scatter_view", "alloca",
   "multimem_store_view_tko", "multimem_reduce_view_tko", "multimem_load_reduce_view_tko"]

/-- Orderings each memory operation accepts (`Ops.td` v13.5.0 `OnlyVariants`; `AttrDefs.td`
numbering: weak 0, relaxed 1, acquire 2, release 3, acq_rel 4). -/
def allowedOrderings : String → List Nat
  | "load_ptr_tko" | "load_view_tko" => [0, 1, 2]
  | "store_ptr_tko" | "store_view_tko" => [0, 1, 3]
  | "atomic_cas_tko" | "atomic_rmw_tko" => [1, 2, 3, 4]
  | "atomic_red_view_tko" => [1]
  | "multimem_store_view_tko" => [0, 1, 3]
  | "multimem_reduce_view_tko" => [1, 3]
  | "multimem_load_reduce_view_tko" => [0, 1, 2]
  | _ => []

/-- A multicast pointer attribute (MD-30), in the custom or the generic spelling. -/
def isMcAttr (a : String) : Bool := a == "#cuda_tile.ptr_attr<multicast>" || a == "<multicast>"

def isMcPtr : Ty → Bool
  | .tile _ (.ptr _ (some a)) => isMcAttr a
  | _ => false

/-- Element types per multimem reduction kind (`Ops.td` v13.5.0 tables): `load` for
`multimem_load_reduce_view_tko`, otherwise `multimem_reduce_view_tko`. -/
def mmKindOk (load : Bool) (kind : String) (e : ElemTy) : Bool :=
  let ints := e == .int 32 || e == .int 64
  match kind with
  | "add" => ints || [ElemTy.float "f16", .float "bf16", .float "f32", .float "f64"].contains e
  | "min" | "max" => ints || (load && (e == .float "f16" || e == .float "bf16"))
  | "umin" | "umax" | "and" | "or" | "xor" => ints
  | _ => false

/-- §4.6: floating-point and MMA operations as uninterpreted functions, and reduce/scan. -/
def floatOps : List String :=
  ["addf", "subf", "mulf", "divf", "negf", "absf", "fma", "maxf", "minf", "exp", "exp2", "log",
   "log2", "sqrt", "rsqrt", "tanh", "tan", "sin", "cos", "sinh", "cosh", "atan2", "ceil", "floor",
   "fpowf", "fpowi", "cmpf", "ftof", "itof", "ftoi", "remf"]
def mmaOps : List String := ["mmaf", "mmai"]
/-- `scan` and `mmaf_scaled` have semantics since 24 Nov 2026. -/
def rev3Ops : List String := floatOps ++ mmaOps ++ ["reduce", "scan", "mmaf_scaled"]

def intWidths : List Nat := [1, 8, 16, 32, 64]
def floatNames : List String := ["f16", "bf16", "f32", "f64", "tf32", "f8E4M3FN", "f8E5M2", "f8E8M0FNU", "f8E5M3FNU", "f4E2M1FN"]
/-- Float element types allowed in memory: `f4E2M1FN` packs two elements per byte, which the byte-addressed
memory model does not represent, so it is a tile element type only. -/
def memFloatNames : List String := floatNames.filter (· != "f4E2M1FN")

def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

partial def elemOk : ElemTy → R Unit
  | .int w => if intWidths.contains w then pure () else throw s!"integer type i{w} is outside the fragment"
  | .float n => if floatNames.contains n then pure () else throw s!"element type {n} is outside the fragment"
  | .ptr p a => do
    if let some x := a then
      if x != "#cuda_tile.ptr_attr<none>" && !isMcAttr x then throw s!"pointer attribute {x} (unicast) is outside the fragment"
    match p with
    | .int 1 | .int 8 | .int 16 | .int 32 | .int 64 => pure ()
    | .float n => if memFloatNames.contains n then pure () else throw s!"pointee {n} is outside the fragment"
    | _ => throw s!"pointee {p.render} is outside the fragment"

/-- Tile shapes of any rank (9 Dec 2026; rank was limited to 4 before, a scope choice that no proof
used): every dimension a power of two, at most 65,536 elements. -/
def shapeOk (shape : List Nat) : R Unit := do
  for d in shape do
    if !isPow2 d then throw s!"tile dimension {d} is not a power of two"
  if shape.foldl (· * ·) 1 > 65536 then throw s!"tile has more than 65536 elements"

def tyOk : Ty → R Unit
  | .tile s e => do shapeOk s; elemOk e
  | .token => pure ()
  | .tensorView t => elemOk t.elem
  | .partitionView p => do
    shapeOk p.tile
    elemOk p.tv.elem
    match p.padding, p.tv.elem with
    | none, _ => pure ()
    | some "zero", _ => pure ()
    | some v, .float n =>
      -- a low-precision format admits only the padding values it has: -0.0 when signed, infinities
      -- when IEEE-like, NaN when it has one
      let ok := match Sem.miniOf n with
        | none => ["neg_zero", "nan", "pos_inf", "neg_inf"].contains v
        | some f => (v == "neg_zero" && f.signed) || ((v == "pos_inf" || (v == "neg_inf" && f.signed)) && f.special == 0) ||
            (v == "nan" && f.special != 2)
      if ok then pure () else throw s!"padding {v} is not a value of {n}"
    | some v, _ => throw s!"padding_value {v} on an integer view"
  | .other r => throw s!"type {r} is outside the fragment"

/-- Attributes TIV interprets, plus semantically inert ones (spec §4.3). -/
def knownAttrs : List String :=
  ["overflow", "signedness", "comparison_predicate", "rounding", "rounding_mode", "flush_to_zero",
   "value", "predicate", "permutation", "dim", "identities", "reverse", "operandSegmentSizes",
   "memory_ordering_semantics", "memory_scope", "inbounds", "optimization_hints", "unsignedCmp",
   "function_type", "sym_name", "arg_attrs", "res_attrs", "producer", "signedness_lhs",
   "signedness_rhs", "comparison_ordering", "propagate_nan", "approx", "mode", "reduction", "name"]
def inertDiscardable : List String := ["cuda_tile.loop_split"]

/-! ### Attribute syntax

The semantics decodes attribute text with light parsers that are exact on the spellings NVIDIA's printer
produces. A kernel is accepted only if each interpreted attribute has exactly that canonical spelling,
so no other spelling (hex integers, inner spaces, unknown enum values) can be read differently from
MLIR's meaning. -/

/-- A decimal integer: an optional `-`, then digits. -/
def decInt (s : String) : Bool :=
  match s.toList with
  | '-' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | ds => !ds.isEmpty && ds.all Char.isDigit

/-- Enum attributes: key, the enum's mnemonic, and its cases (NVIDIA Tile IR 13.5, AttrDefs.td). -/
def enumAttrs : List (String × String × List String) :=
  let sg := ["signed", "unsigned"]
  let rd := ["nearest_even", "zero", "negative_inf", "positive_inf", "approx", "full", "nearest_int_to_zero", "nearest_away"]
  [("signedness", "signedness", sg), ("signedness_lhs", "signedness", sg), ("signedness_rhs", "signedness", sg),
   ("overflow", "overflow", ["none", "no_signed_wrap", "no_unsigned_wrap", "no_wrap"]),
   ("comparison_predicate", "comparison_predicate",
     ["equal", "not_equal", "less_than", "less_than_or_equal", "greater_than", "greater_than_or_equal"]),
   ("comparison_ordering", "comparison_ordering", ["ordered", "unordered"]),
   ("rounding", "rounding", rd), ("rounding_mode", "rounding", rd),
   ("reduction", "multimem_reduction_kind", ["add", "min", "max", "umin", "umax", "and", "or", "xor"])]

/-- `pre ++ x ++ post` ↦ `x`. -/
def between (v pre post : String) : Option String :=
  if v.startsWith pre && v.endsWith post && v.length ≥ pre.length + post.length then
    some ((v.drop pre.length).toString.dropEnd post.length).toString
  else none

/-- A comma-separated list as the generic printer writes it (`a, b, c`; empty for no elements). -/
def items (s : String) : List String := if s.isEmpty then [] else s.splitOn ", "

/-- A typed integer attribute `n : iW`. -/
def typedInt (v : String) : Bool :=
  match v.splitOn " : " with
  | [n, t] => decInt n && ["i1", "i8", "i16", "i32", "i64"].contains t
  | _ => false

/-- `array<T: x, y, …>` (or `array<T>`) with every element satisfying `ok`. -/
def arrayOf (ty : String) (ok : String → Bool) (v : String) : Bool :=
  v == s!"array<{ty}>" || match between v s!"array<{ty}: " ">" with
    | some b => (items b).all ok
    | none => false

/-- A scalar element type spelled in an attribute (`i32`, `f32`, `bf16`, …). -/
def scalarElem (t : String) : Option ElemTy :=
  if floatNames.contains t then some (.float t)
  else if t.startsWith "i" then ((t.drop 1).toString.toNat?).bind fun w => if intWidths.contains w then some (.int w) else none
  else none

/-- `assume` predicates: `div_by<n>`, `div_by<n, every k along d>`, `bounded<lo, hi>` (each a decimal
integer or `?`), `same_elements<[g, …]>`. -/
def predicateOk (v : String) : Bool :=
  (match between v "#cuda_tile.div_by<" ">" with
   | some b => match items b with
     | [d] => decInt d
     | [d, r] => decInt d && match r.splitOn " " with
       | ["every", k, "along", a] => decInt k && decInt a
       | _ => false
     | _ => false
   | none => false) ||
  (match between v "#cuda_tile.bounded<" ">" with
   | some b => match items b with
     | [lo, hi] => (lo == "?" || decInt lo) && (hi == "?" || decInt hi)
     | _ => false
   | none => false) ||
  (match between v "#cuda_tile.same_elements<[" "]>" with
   | some b => (items b).all decInt
   | none => false)

/-- Reduction identities `[lit : T, …]`: each literal decodes exactly in its type. -/
def identitiesOk (v : String) : Bool :=
  match between v "[" "]" with
  | some b => (items b).all fun it => match it.splitOn " : " with
    | [lit, t] => match scalarElem t with
      | some e => (Sem.literalBits e lit).isSome
      | none => false
    | _ => false
  | none => false

/-- The canonical spelling of an interpreted attribute of operation `o`. Attributes not listed here are
inert (names, types, hints) or are decoded and checked elsewhere (memory ordering and scope). -/
def attrValueOk (o : Op) (k : String) (v : Option String) : Bool :=
  match enumAttrs.find? (·.1 == k) with
  | some (_, mn, cases) => match v.bind fun v => between v s!"#cuda_tile.{mn}<" ">" with
    | some c => cases.contains c
    | none => false
  | none =>
  if ["flush_to_zero", "propagate_nan", "unsignedCmp", "approx"].contains k then v.isNone
  else match v with
  | none => !["dim", "mode", "memory_ordering_semantics", "memory_scope", "operandSegmentSizes",
      "permutation", "inbounds", "predicate", "reverse", "identities", "value"].contains k
  | some v =>
    if ["dim", "mode", "memory_ordering_semantics", "memory_scope"].contains k then typedInt v
    else if k == "operandSegmentSizes" || k == "permutation" then arrayOf "i32" decInt v
    else if k == "inbounds" then arrayOf "i1" (fun x => x == "true" || x == "false") v
    else if k == "predicate" then predicateOk v
    else if k == "reverse" then v == "true" || v == "false"
    -- get_global's symbol reference
    else if k == "name" then o.short == "get_global" && v.startsWith "@" && v.length > 1 &&
      (v.drop 1).toString.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '$')
    -- each literal decodes exactly, and the semantics reads exactly these literals (`Sem.reduceIds`)
    else if k == "identities" then identitiesOk v &&
      Sem.reduceIds o == ((between v "[" "]").map fun b => (items b).map fun it => (it.splitOn " : ").headD "").getD []
    -- a constant's literal must decode exactly in its type and match its shape
    else if k == "value" && o.short == "constant" then (Sem.constStep o).toBool
    else true

/-! ### Coverage -/

mutual
  partial def coverOp (o : Op) : R Unit := do
    let n := o.short
    if o.name == "builtin.module" then pure ()
    else if !o.name.startsWith "cuda_tile." then throw s!"operation {o.name} is not a cuda_tile operation"
    else if !(coreOps.contains n || rev3Ops.contains n) then throw s!"operation cuda_tile.{n} is outside the fragment"
    for a in o.attrs do
      if !knownAttrs.contains a.key then throw s!"attribute {a.key} on cuda_tile.{n} is not recognized"
      if n == "mmai" && (a.key == "signedness_lhs" || a.key == "signedness_rhs") &&
          a.value != some "#cuda_tile.signedness<signed>" then
        throw s!"cuda_tile.mmai with an unsigned operand is outside the fragment"
      if !attrValueOk o a.key a.value then
        throw s!"attribute {a.key} on cuda_tile.{n} is not in its canonical form: {(a.value.getD "").take 60}"
    for a in o.disc do
      if !inertDiscardable.contains a.key then throw s!"discardable attribute {a.key} on cuda_tile.{n} is not recognized"
    -- §8.2, §8.3: weak takes no scope; every other ordering takes exactly one scope (0 to 2)
    let ordN := (o.attr? "memory_ordering_semantics").join.bind fun v => ((v.splitOn ":").head?.getD v).trimAscii.toString.toNat?
    let scN := (o.attr? "memory_scope").join.bind fun v => ((v.splitOn ":").head?.getD v).trimAscii.toString.toNat?
    match ordN with
    | some k =>
      if !(allowedOrderings n).contains k then throw s!"memory ordering {k} on cuda_tile.{n} is not allowed"
      match k, scN with
      | 0, none => pure ()
      | 0, some _ => throw s!"weak cuda_tile.{n} must not have a memory scope"
      | _, some sc => if sc > 2 then throw s!"memory scope {sc} on cuda_tile.{n}"
      | _, none => throw s!"cuda_tile.{n} with ordering {k} needs a memory scope"
    | none =>
      if (o.attr? "memory_ordering_semantics").isSome then throw s!"unreadable memory ordering on cuda_tile.{n}"
      if !(allowedOrderings n).isEmpty && !(allowedOrderings n).contains 0 then
        throw s!"cuda_tile.{n} needs a memory ordering"
      if scN.isSome then throw s!"memory scope without an ordering on cuda_tile.{n}"
    for t in o.ins ++ o.outs do tyOk t
    for r in o.regions do coverRegion r
  partial def coverRegion (r : Region) : R Unit :=
    r.blocks.forM fun b => do
      for (_, t) in b.args do tyOk t
      b.ops.forM coverOp
end

/-- A module `global` (MD-28): known attributes in canonical form, and an initializer that decodes
exactly, one literal per element of its declared shape or a splat. -/
def globalOk (g : Op) : R Unit := do
  for a in g.attrs do
    let ok := match a.key, a.value with
      | "sym_name", some _ => true
      | "constant", none => true
      | "alignment", some v => typedInt v
      | "symbol_visibility", some v => v == "#cuda_tile.symbol_visibility<public>" || v == "#cuda_tile.symbol_visibility<private>"
      | "value", some _ => true
      | _, _ => false
    if !ok then throw s!"attribute {a.key} on cuda_tile.global is not recognized or not in its canonical form"
  if !g.disc.isEmpty then throw "discardable attributes on cuda_tile.global are not recognized"
  -- NVIDIA's verifier requires a rank-1 initializer type
  match (g.attr? "value").join with
  | some v => if ((((v.splitOn "tile<").getLast?.getD "").takeWhile (· != '>')).toString.splitOn "x").length != 2 then
      throw "a cuda_tile.global must have a rank-1 type"
  | none => pure ()
  match Sem.globalDef? g with
  | none => throw "the initializer of a cuda_tile.global is not decoded exactly"
  | some d => elemOk d.elem

/-- Module-level structure: one `cuda_tile.module` with exactly one `entry`, whose parameters are
rank-0 tiles (MD-13). -/
def moduleShape (root : Op) : R Op := do
  let mods := if root.name == "cuda_tile.module" then [root]
    else (root.regions.flatMap (·.blocks)).flatMap (·.ops) |>.filter (·.name == "cuda_tile.module")
  let [m] := mods | throw s!"expected exactly one cuda_tile.module, found {mods.length}"
  let items := (m.regions.flatMap (·.blocks)).flatMap (·.ops)
  for it in items do
    if it.name != "cuda_tile.entry" && it.name != "cuda_tile.global" then
      throw s!"module item {it.name} is outside the fragment (one entry and its globals)"
    if it.name == "cuda_tile.global" then globalOk it
  let [e] := items.filter (·.name == "cuda_tile.entry") | throw s!"expected exactly one entry"
  let [r] := e.regions | throw "entry must have one region"
  let [b] := r.blocks | throw "entry must have one block"
  for (n, t) in b.args do
    match t with
    | .tile [] _ => pure ()
    | _ => throw s!"entry parameter {n} : {t.render} is not a rank-0 tile (MD-13)"
  return e

/-- Every operation nested in `o`, `o` included. -/
partial def allOps (o : Op) : List Op :=
  o :: (o.regions.flatMap (·.blocks)).flatMap (fun b => b.ops.flatMap allOps)

/-- Float operations whose float-model entry point (`conv`, `ofInt`, `toInt`, `mma`, `mmaS`) has no
key for value attributes, and the attributes that would change their value. -/
def keylessFloatOps : List String := ["ftof", "itof", "ftoi", "mmaf", "mmai", "mmaf_scaled"]
def valueAttrs : List String := ["rounding_mode", "flush_to_zero", "propagate_nan", "signedness_lhs", "signedness_rhs"]

/-- A kernel may use each keyless float operation with one set of value attributes only. Then the
GPU's behavior on the kernel is one float model, although that model sees no attributes for these
operations (`docs/fidelity.md`; `Sem.floatKey` covers the keyed operations). -/
def keylessVariantsOk (e : Op) : R Unit := do
  let ops := (allOps e).filter (fun o => keylessFloatOps.contains o.short)
  for n in keylessFloatOps do
    let vs := (ops.filter (·.short == n)).map fun o => valueAttrs.map fun k => o.attr? k
    match vs with
    | v :: rest =>
      if rest.any (· != v) then
        throw s!"cuda_tile.{n} appears with two sets of value attributes; the float model cannot tell them apart"
    | [] => pure ()

def coverage (root : Op) : R Unit := do
  let e ← moduleShape root
  coverOp e
  keylessVariantsOk e

/-! ### Typing -/

def elemOf : Ty → Option ElemTy
  | .tile _ e => some e
  | _ => none
def shapeOf : Ty → Option (List Nat)
  | .tile s _ => some s
  | _ => none
def isInt : Ty → Bool | .tile _ (.int _) => true | _ => false
def isFloat : Ty → Bool | .tile _ (.float _) => true | _ => false
def isI1 : Ty → Bool | .tile _ (.int 1) => true | _ => false
def isPtr : Ty → Bool | .tile _ (.ptr _ _) => true | _ => false
def isTileTy : Ty → Bool | .tile _ _ => true | _ => false
def widthOf : Ty → Nat | .tile _ (.int w) => w | _ => 0

/-- Bit width of an element type (as `ElemTy.width` in `Sem.Value`). -/
def bitWidth : ElemTy → Nat
  | .int w => w
  | .ptr _ _ => 64
  | .float "f8E4M3FN" | .float "f8E5M2" | .float "f8E8M0FNU" | .float "f8E5M3FNU" => 8
  | .float "f4E2M1FN" => 4
  | .float "f16" | .float "bf16" => 16
  | .float "f64" => 64
  | .float _ => 32

/-- Storage size in bytes (as `ElemTy.size` in `Sem.Value`). -/
def byteSize : ElemTy → Nat
  | .int 1 | .int 8 => 1
  | .float "f8E4M3FN" | .float "f8E5M2" | .float "f8E8M0FNU" | .float "f8E5M3FNU" | .float "f4E2M1FN" => 1
  | .int 16 | .float "f16" | .float "bf16" => 2
  | .int 32 | .float "f32" | .float "tf32" => 4
  | _ => 8

def segs (o : Op) : Option (List Nat) := do
  let v ← (o.attr? "operandSegmentSizes").join
  let body := (v.splitOn ":").getD 1 ""
  let nums := (body.splitOn ",").map (fun x => ((x.trimAscii.toString.takeWhile Char.isDigit).toString).toNat?)
  nums.mapM id

def expect (b : Bool) (msg : String) : R Unit := if b then pure () else throw msg

structure Scope where
  vals : List (String × Ty)

def Scope.find (s : Scope) (v : String) : Option Ty := (s.vals.find? (·.1 == v)).map (·.2)

def resultNames (o : Op) : List String :=
  match o.results with
  | none => []
  | some r => if r.count == 1 then [r.name] else (List.range r.count).map (fun k => s!"{r.name}#{k}")

def terminators : List String := ["yield", "continue", "return", "break"]

/-- Typing rule for a single operation, given its operand types. -/
def opRule (o : Op) (ins : List Ty) : R Unit := do
  let n := o.short
  let outs := o.outs
  let bad := fun (m : String) => s!"cuda_tile.{n}: {m}"
  expect (ins == o.ins) (bad "operand types do not match the function type")
  expect ((resultNames o).length == outs.length) (bad "result count does not match the function type")
  -- MD-30: a multicast pointer is only the base of a multicast tensor_view
  if n != "make_tensor_view" && (ins ++ outs).any isMcPtr then
    throw s!"cuda_tile.{n} on a multicast pointer is outside the fragment (only make_tensor_view takes one, MD-30)"
  let kind := match (o.attr? "reduction").join with
    | some v => ((((v.splitOn "<").getLast?).getD v).splitOn ">").head?.getD v
    | none => "add"
  match n with
  | "addi" | "subi" | "muli" | "divi" | "remi" | "mini" | "maxi" | "andi" | "ori" | "xori" | "shli" | "shri" =>
    match ins with
    | [a, b] => do expect (a == b && isInt a && outs == [a]) (bad "expects two equal integer tiles and returns that type")
    | _ => throw (bad "expects two operands")
  | "addf" | "subf" | "mulf" | "divf" | "maxf" | "minf" | "remf" | "atan2" | "fpowf" =>
    match ins with
    | [a, b] => expect (a == b && isFloat a && outs == [a]) (bad "expects two equal float tiles")
    | _ => throw (bad "expects two operands")
  | "negf" | "absf" | "exp" | "exp2" | "log" | "log2" | "sqrt" | "rsqrt" | "tanh" | "tan" | "sin" | "cos"
  | "sinh" | "cosh" | "ceil" | "floor" =>
    expect (ins.length == 1 && isFloat ins[0]! && outs == ins) (bad "expects one float tile and returns that type")
  | "fma" => expect (ins.length == 3 && ins.all (· == ins[0]!) && isFloat ins[0]! && outs == [ins[0]!]) (bad "expects three equal float tiles")
  | "cmpi" | "cmpf" =>
    match ins, outs with
    | [a, b], [r] => expect (a == b && (if n == "cmpi" then isInt a else isFloat a) && isI1 r && shapeOf r == shapeOf a)
                       (bad "expects equal operands and an i1 tile of the same shape")
    | _, _ => throw (bad "expects two operands and one result")
  | "select" =>
    match ins, outs with
    | [c, x, y], [r] => expect (isI1 c && x == y && r == x && shapeOf c == shapeOf x) (bad "expects an i1 condition and two equal value tiles of the same shape")
    | _, _ => throw (bad "expects three operands")
  | "exti" | "trunci" =>
    match ins, outs with
    | [a], [r] => expect (isInt a && isInt r && shapeOf a == shapeOf r &&
                    (if n == "exti" then widthOf r > widthOf a else widthOf r < widthOf a)) (bad "width must strictly increase (exti) or decrease (trunci)")
    | _, _ => throw (bad "expects one operand")
  | "extract" =>
    match ins, outs with
    | src :: idx, [r] =>
      let ss := (shapeOf src).getD []
      let rs := (shapeOf r).getD []
      let ok := elemOf src == elemOf r && ss.length == rs.length && idx.length == rs.length &&
        idx.all (· == .tile [] (.int 32)) && (ss.zip rs).all (fun (a, b) => b > 0 && a % b == 0)
      expect ok (bad "expects a source tile, one i32 index per dimension and a result shape dividing the source shape")
    | _, _ => throw (bad "expects a source and indices")
  | "insert" =>
    match ins, outs with
    | sub :: dst :: idx, [r] =>
      let ss := (shapeOf sub).getD []
      let ds := (shapeOf dst).getD []
      let ok := r == dst && elemOf sub == elemOf dst && ss.length == ds.length && idx.length == ds.length &&
        idx.all (· == .tile [] (.int 32)) && (ds.zip ss).all (fun (a, b) => b > 0 && a % b == 0)
      expect ok (bad "expects a subtile dividing the destination, one i32 index per dimension, and returns the destination type")
    | _, _ => throw (bad "expects a source, a destination and indices")
  | "cat" =>
    match ins, outs with
    | [x, y], [r] =>
      let ok := elemOf x == elemOf y && elemOf x == elemOf r &&
        ((shapeOf x).getD []).length == ((shapeOf r).getD []).length &&
        ((shapeOf y).getD []).length == ((shapeOf r).getD []).length
      expect ok (bad "expects two tiles of the result's element type and rank")
    | _, _ => throw (bad "expects two operands")
  | "ftof" | "itof" | "ftoi" =>
    match ins, outs with
    | [a], [r] => expect (shapeOf a == shapeOf r) (bad "conversion must preserve shape")
    | _, _ => throw (bad "expects one operand")
  | "broadcast" =>
    match ins, outs with
    | [.tile s e], [.tile s' e'] => expect (e == e' && s.length == s'.length && (s.zip s').all (fun (a, b) => a == b || a == 1)) (bad "only unit dimensions may be broadcast")
    | _, _ => throw (bad "expects tile to tile")
  | "reshape" =>
    match ins, outs with
    | [.tile s e], [.tile s' e'] => expect (e == e' && s.foldl (· * ·) 1 == s'.foldl (· * ·) 1) (bad "must preserve element type and count")
    | _, _ => throw (bad "expects tile to tile")
  | "permute" =>
    match ins, outs with
    | [.tile s e], [.tile s' e'] => expect (e == e' && s.length == s'.length && s.length ≥ 2) (bad "must preserve element type and rank (at least 2)")
    | _, _ => throw (bad "expects tile to tile")
  | "constant" | "iota" =>
    expect (ins.isEmpty && outs.length == 1 && (shapeOf outs[0]!).isSome) (bad "expects no operands and one tile result")
    -- iota: the length must not exceed the element type's capacity (Ops.td)
    if o.short == "iota" then
      expect (Sem.numel ((shapeOf outs[0]!).getD []) ≤ 2 ^ widthOf outs[0]!) (bad "length exceeds the element type's capacity")
  | "offset" =>
    match ins, outs with
    | [p, off], [r] => expect (isPtr p && isInt off && shapeOf p == shapeOf off && r == p) (bad "expects a pointer tile and an integer tile of the same shape")
    | _, _ => throw (bad "expects two operands")
  | "get_tile_block_id" | "get_num_tile_blocks" => expect (ins.isEmpty && outs == [.tile [] (.int 32), .tile [] (.int 32), .tile [] (.int 32)]) (bad "returns three tile<i32>")
  | "make_token" => expect (ins.isEmpty && outs == [.token]) (bad "returns a token")
  | "join_tokens" => expect (ins.length ≥ 2 && ins.all (· == .token) && outs == [.token]) (bad "joins at least two tokens")
  | "assume" => expect (ins.length == 1 && outs == ins) (bad "passes its operand through")
  | "atomic_cas_tko" =>
    match ins, outs with
    | p :: c :: v :: rest, [r, .token] =>
      match p with
      | .tile s (.ptr e _) =>
        expect (c == .tile s e && v == c && r == c && [ElemTy.int 32, .int 64, .float "f32", .float "f64"].contains e &&
          rest.all (fun t => t == .token || t == .tile s (.int 1)))
          (bad "pointers, cmp, val and result must agree in shape and element type (i32, i64, f32 or f64)")
      | _ => throw (bad "expects a pointer tile")
    | _, _ => throw (bad "expects pointers, cmp and val, and returns a tile and a token")
  | "atomic_rmw_tko" =>
    match ins, outs with
    | p :: x :: rest, [r, .token] =>
      match p with
      | .tile s (.ptr e _) =>
        expect (x == .tile s e && r == x && rest.all (fun t => t == .token || t == .tile s (.int 1)))
          (bad "pointers, arg and result must agree in shape and element type")
      | _ => throw (bad "expects a pointer tile")
    | _, _ => throw (bad "expects pointers and arg, and returns a tile and a token")
  | "memory_fence_alias_tko" => expect (ins == [.token] && outs == [.token]) (bad "takes and returns a token")
  | "negi" | "absi" => expect (ins.length == 1 && isInt ins[0]! && outs == ins) (bad "expects one integer tile and returns that type")
  | "mulhii" =>
    match ins with
    | [a, b] => expect (a == b && isInt a && outs == [a]) (bad "expects two equal integer tiles and returns that type")
    | _ => throw (bad "expects two operands")
  | "bitcast" =>
    match ins, outs with
    | [.tile s e], [.tile s' e'] =>
      expect (s == s' && !isPtr (.tile s e) && !isPtr (.tile s' e') && bitWidth e == bitWidth e')
        (bad "keeps the shape and the bit width, and takes no pointers")
    | _, _ => throw (bad "expects one tile")
  | "ptr_to_int" =>
    match ins, outs with
    | [.tile s (.ptr _ _)], [.tile s' (.int 64)] => expect (s == s') (bad "keeps the shape")
    | _, _ => throw (bad "takes a pointer tile and returns an i64 tile")
  | "int_to_ptr" =>
    match ins, outs with
    | [.tile s (.int 64)], [.tile s' (.ptr _ _)] => expect (s == s') (bad "keeps the shape")
    | _, _ => throw (bad "takes an i64 tile and returns a pointer tile")
  | "ptr_to_ptr" =>
    match ins, outs with
    | [.tile s (.ptr _ _)], [.tile s' (.ptr _ _)] => expect (s == s') (bad "keeps the shape")
    | _, _ => throw (bad "takes and returns a pointer tile")
  | "pack" | "unpack" =>
    match ins, outs with
    | [.tile [n] e], [.tile [m] e'] =>
      let (src, dst, ns, nd) := if o.short == "pack" then (e, e', n, m) else (e', e, m, n)
      expect (dst == .int 8 && !isPtr (.tile [] src) && byteSize src != 1 && byteSize src * ns == nd)
        (bad "converts a rank-1 numeric tile (not 8-bit) to and from its rank-1 i8 bytes")
    | _, _ => throw (bad "expects rank-1 tiles")
  | "assert" => expect (ins.length == 1 && isI1 ins[0]! && outs.isEmpty) (bad "takes an i1 tile and returns nothing")
  | "print_tko" =>
    expect (outs == [.token] && (ins.dropLast.all fun t => t != .token) && (ins.all fun t => t == .token || isTileTy t))
      (bad "takes tiles and an optional last token and returns a token")
  | "gdc_wait_tko" | "gdc_launch_dependents_tko" =>
    expect ((ins.isEmpty || ins == [.token]) && outs == [.token]) (bad "takes an optional token and returns a token")
  | "load_ptr_tko" =>
    match ins, outs with
    | p :: _, [v, .token] =>
      match p, v with
      | .tile s (.ptr e _), .tile s' e' => expect (s == s' && e == e') (bad "result must match the pointer tile's shape and pointee")
      | _, _ => throw (bad "expects a pointer tile")
    | _, _ => throw (bad "returns a value and a token")
  | "store_ptr_tko" =>
    match ins, outs with
    | p :: v :: _, [.token] =>
      match p, v with
      | .tile s (.ptr e _), .tile s' e' => expect (s == s' && e == e') (bad "value must match the pointer tile's shape and pointee")
      | _, _ => throw (bad "expects a pointer tile and a value tile")
    | _, _ => throw (bad "returns a token")
  | "make_tensor_view" =>
    match ins, outs with
    | .tile [] (.ptr e a) :: dyn, [.tensorView t] =>
      let q := (t.dims.filter (·.isNone)).length + ((t.strides.getD []).filter (·.isNone)).length
      expect (t.mc == (a.map isMcAttr).getD false) (bad "the tensor_view is multicast exactly when the base pointer is")
      expect (t.elem == e && dyn.length == q && dyn.all (fun d => isInt d && shapeOf d == some [])) (bad "element type must match the base pointer and one scalar operand is needed per dynamic size or stride")
    | _, _ => throw (bad "expects a scalar pointer and returns a tensor_view")
  | "make_partition_view" | "make_strided_view" | "make_gather_scatter_view" =>
    match ins, outs with
    | [.tensorView t], [.partitionView p] =>
      expect (p.tv == t && p.tile.length == t.dims.length &&
        (o.short == "make_strided_view") == p.steps.isSome && (o.short == "make_gather_scatter_view") == p.sparse.isSome &&
        (p.steps.getD []).length == (if p.steps.isSome then p.tile.length else 0) &&
        (p.sparse.getD 0) < p.tile.length)
        (bad "tensor_view must match the view's embedded type, and the view kind the operation")
    | _, _ => throw (bad "expects a tensor_view")
  | "multimem_load_reduce_view_tko" =>
    match ins, outs with
    | .partitionView p :: _, [.tile s e, .token] =>
      expect (p.tv.mc && p.steps.isNone && p.sparse.isNone) (bad "expects a partition_view over multicast storage")
      expect (e == p.tv.elem && s.length == p.tile.length) (bad "result tile must match the view's element type and rank")
      expect (mmKindOk true kind e) (bad s!"reduction {kind} is not defined on {e.render}")
    | _, _ => throw (bad "expects a partition_view and returns a tile and a token")
  | "multimem_store_view_tko" | "multimem_reduce_view_tko" =>
    match ins, outs with
    | .partitionView p :: .tile s e :: _, [.token] =>
      expect (p.tv.mc && p.steps.isNone && p.sparse.isNone) (bad "expects a partition_view over multicast storage")
      expect (e == p.tv.elem && s.length == p.tile.length) (bad "the tile must match the view")
      expect (n == "multimem_store_view_tko" || mmKindOk false kind e) (bad s!"reduction {kind} is not defined on {e.render}")
    | _, _ => throw (bad "expects a partition_view and a tile and returns a token")
  | "load_view_tko" =>
    match ins, outs with
    | .partitionView p :: _, [.tile s e, .token] =>
      expect (!p.tv.mc) (bad "a multicast view is accessed only by the multimem operations (MD-30)")
      expect (e == p.tv.elem && s.length == p.tile.length) (bad "result tile must match the view's element type and rank")
    | _, _ => throw (bad "expects a partition_view and returns a tile and a token")
  | "store_view_tko" =>
    match ins, outs with
    | .tile s e :: .partitionView p :: _, [.token] =>
      expect (!p.tv.mc) (bad "a multicast view is accessed only by the multimem operations (MD-30)")
      expect (e == p.tv.elem && s.length == p.tile.length) (bad "stored tile must match the view")
    | _, _ => throw (bad "expects a tile and a partition_view")
  | "atomic_red_view_tko" =>
    match ins, outs with
    | .partitionView p :: rest, [.token] =>
      expect (!p.tv.mc) (bad "a multicast view is accessed only by the multimem operations (MD-30)")
      match (rest.filter (· != .token)).getLast? with
      | some (.tile s e) => expect (e == p.tv.elem && s.length == p.tile.length) (bad "value tile must match the view")
      | _ => throw (bad "expects a value tile")
    | _, _ => throw (bad "expects a partition_view and returns a token")
  | "get_tensor_shape" | "get_index_space_shape" => expect (ins.length == 1 && outs.all (fun t => isInt t && shapeOf t == some [])) (bad "returns scalar integers")
  | "mmaf" | "mmai" | "mmaf_scaled" =>
    match ins.take 3, outs with
    | [.tile [m, k] _, .tile [k', nn] _, .tile [m', n'] _], [r] => expect (k == k' && m == m' && nn == n' && r == ins[2]!) (bad "shapes must be (M,K) x (K,N) + (M,N)")
    | [.tile (b :: m :: [k]) _, .tile (b' :: k' :: [nn]) _, .tile (b'' :: m' :: [n']) _], [r] => do
      -- the semantics executes scaled MMA on rank-2 operands only
      if o.short == "mmaf_scaled" then throw "batched cuda_tile.mmaf_scaled is outside the fragment"
      expect (b == b' && b == b'' && k == k' && m == m' && nn == n' && r == ins[2]!) (bad "batched shapes must agree")
    | _, _ => throw (bad "unexpected operand shapes")
  | _ => pure ()

mutual
  partial def checkOps (scope : Scope) (ops : List Op) (term : List String) : R Scope := do
    let mut s := scope
    let k := ops.length
    let mut i := 0
    for o in ops do
      i := i + 1
      let n := o.short
      if terminators.contains n && i != k then throw s!"terminator cuda_tile.{n} is not the last operation in its block"
      let ins ← o.operands.mapM fun v => match s.find v with
        | some t => pure t
        | none => throw s!"use of undefined value {v} in cuda_tile.{n}"
      opRule o ins
      checkRegions s o ins
      s := { vals := (resultNames o).zip o.outs ++ s.vals }
    if !term.isEmpty then
      match ops.getLast? with
      | some l => if !term.contains l.short then throw s!"block must end with one of {term}, found cuda_tile.{l.short}"
      | none => throw s!"empty block, expected terminator {term}"
    return s
  partial def checkRegions (s : Scope) (o : Op) (ins : List Ty) : R Unit := do
    match o.short with
    | "if" =>
      expect (ins.length == 1 && ins[0]! == .tile [] (.int 1)) "cuda_tile.if: condition must be tile<i1>"
      let rs := o.regions
      expect (rs.length == 1 || rs.length == 2) "cuda_tile.if: one or two regions"
      expect (o.outs.isEmpty || rs.length == 2) "cuda_tile.if: an if with results needs an else region"
      for r in rs do
        let [b] := r.blocks | throw "cuda_tile.if: regions have one block"
        -- an if without results may have an empty region (the generic printer omits the implicit yield)
        let term := if o.outs.isEmpty && b.ops.isEmpty then [] else ["yield", "return", "continue", "break"]
        let s' ← checkOps s b.ops term
        if let some l := b.ops.getLast? then
          if l.short == "yield" then
            let ts := l.operands.filterMap s'.find
            expect (ts == o.outs) "cuda_tile.if: yielded types must equal the if's result types"
    | "for" =>
      match ins with
      | lb :: ub :: st :: inits =>
        expect (lb == ub && ub == st && isInt lb && shapeOf lb == some []) "cuda_tile.for: bounds and step must be equal scalar integer tiles"
        expect (o.outs == inits) "cuda_tile.for: results must have the loop-carried types"
        let [r] := o.regions | throw "cuda_tile.for: one region"
        let [b] := r.blocks | throw "cuda_tile.for: one block"
        expect (b.args.map (·.2) == lb :: inits) "cuda_tile.for: block arguments must be the induction variable and loop-carried values"
        let s' ← checkOps { vals := b.args ++ s.vals } b.ops ["continue"]
        if let some l := b.ops.getLast? then
          let ts := l.operands.filterMap s'.find
          expect (ts == o.outs) "cuda_tile.for: continue must pass the loop-carried types"
      | _ => throw "cuda_tile.for: expects bounds, step and initial values"
    | "loop" =>
      expect (o.outs == ins) "cuda_tile.loop: results must have the loop-carried types"
      let [r] := o.regions | throw "cuda_tile.loop: one region"
      let [b] := r.blocks | throw "cuda_tile.loop: one block"
      expect (b.args.map (·.2) == ins) "cuda_tile.loop: block arguments must be the loop-carried values"
      let _ ← checkOps { vals := b.args ++ s.vals } b.ops ["continue", "break", "return"]
    | "reduce" | "scan" =>
      for r in o.regions do
        for b in r.blocks do
          let _ ← checkOps { vals := b.args ++ s.vals } b.ops ["yield"]
    | "entry" | "module" =>
      for r in o.regions do
        for b in r.blocks do
          let _ ← checkOps { vals := b.args ++ s.vals } b.ops (if o.short == "entry" then ["return"] else [])
    | _ =>
      if !o.regions.isEmpty then throw s!"cuda_tile.{o.short} has unexpected regions"
end

def typecheck (root : Op) : R Unit := do
  let e ← moduleShape root
  -- the entry's function_type attribute duplicates its block argument types and must agree
  let args := ((e.regions.head?.bind (·.blocks.head?)).map (·.args.map (·.2))).getD []
  match (e.attr? "function_type").join with
  | some ft =>
    match Parse.parseSig ft with
    | .ok (ins, outs) => expect (ins == args && outs.isEmpty) "entry function_type does not match its block arguments"
    | .error err => throw s!"entry function_type does not parse: {err}"
  | none => throw "entry has no function_type"
  let _ ← checkOps { vals := [] } [e] []
  pure ()

end TIV.Fragment
