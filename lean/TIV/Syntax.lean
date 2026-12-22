/-
TIV import AST for CUDA Tile IR 13.5 in MLIR generic form (spec §6.1).

The AST mirrors the generic form exactly: every operation is a name, results, operands, an
attribute dictionary, regions and a function type. Types are parsed into structure. Attribute
values are kept verbatim (`String`) and decoded by `TIV.Fragment`, so printing them back is
faithful by construction and all interpretation lives in one auditable module.
-/
namespace TIV

/-- Element types. Integers carry their width. Floats keep their MLIR spelling. -/
inductive ElemTy where
  | int (width : Nat)
  | float (name : String)
  | ptr (pointee : ElemTy) (attr : Option String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A dimension of a tensor view: static size or `?`. -/
abbrev Dim := Option Nat

structure TensorViewTy where
  dims : List Dim
  elem : ElemTy
  strides : Option (List Dim)
  /-- over multicast storage (`#cuda_tile.ptr_attr<multicast>`, MD-30) -/
  mc : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

structure PartitionViewTy where
  tile : List Nat
  padding : Option String
  tv : TensorViewTy
  dimMap : Option (List Nat)
  /-- `strided_view`: the traversal strides (a partition view steps by the tile shape) -/
  steps : Option (List Nat) := none
  /-- `gather_scatter_view`: the sparse dimension -/
  sparse : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Ty where
  | tile (shape : List Nat) (elem : ElemTy)
  | token
  | tensorView (t : TensorViewTy)
  | partitionView (p : PartitionViewTy)
  | other (raw : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An attribute entry `key = value`, or a unit attribute `key` (value `none`). -/
structure Attr where
  key : String
  value : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Results: base name (e.g. `%5`) and count. Uses of result `k` of a multi-result op are `%5#k`. -/
structure Results where
  name : String
  count : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
  inductive Op where
    | mk (results : Option Results) (name : String) (operands : List String)
         (attrs : Option (List Attr)) (regions : List Region) (disc : Option (List Attr))
         (ins : List Ty) (outs : List Ty)
  inductive Region where
    | mk (blocks : List Block)
  inductive Block where
    | mk (label : Option String) (args : List (String × Ty)) (ops : List Op)
end

namespace Op
def name : Op → String | .mk _ n _ _ _ _ _ _ => n
def results : Op → Option Results | .mk r _ _ _ _ _ _ _ => r
def operands : Op → List String | .mk _ _ o _ _ _ _ _ => o
def attrs : Op → List Attr | .mk _ _ _ a _ _ _ _ => a.getD []
def regions : Op → List Region | .mk _ _ _ _ r _ _ _ => r
def disc : Op → List Attr | .mk _ _ _ _ _ d _ _ => d.getD []
def ins : Op → List Ty | .mk _ _ _ _ _ _ i _ => i
def outs : Op → List Ty | .mk _ _ _ _ _ _ _ o => o
def short (op : Op) : String := (op.name.dropPrefix? "cuda_tile.").map (·.toString) |>.getD op.name
def attr? (op : Op) (k : String) : Option (Option String) :=
  (op.attrs.find? (·.key == k)).map (·.value)
end Op

def Region.blocks : Region → List Block | .mk b => b
def Block.args : Block → List (String × Ty) | .mk _ a _ => a
def Block.ops : Block → List Op | .mk _ _ o => o

/-! ### Printing types (canonical generic-form spelling) -/

partial def ElemTy.render : ElemTy → String
  | .int w => s!"i{w}"
  | .float n => n
  | .ptr p none => s!"ptr<{p.render}>"
  | .ptr p (some a) => s!"ptr<{p.render}, {a}>"

def renderDim : Dim → String
  | some n => toString n
  | none => "?"

def TensorViewTy.render (t : TensorViewTy) : String :=
  let shape := String.join (t.dims.map (fun d => renderDim d ++ "x"))
  let strides := match t.strides with
    | some s => ", strides=[" ++ ",".intercalate (s.map renderDim) ++ "]"
    | none => ""
  let mc := if t.mc then ", #cuda_tile.ptr_attr<multicast>" else ""
  s!"tensor_view<{shape}{t.elem.render}{strides}{mc}>"

def PartitionViewTy.render (p : PartitionViewTy) : String :=
  let tile := "x".intercalate (p.tile.map toString)
  let pad := match p.padding with | some v => s!", padding_value = {v}" | none => ""
  let dm := match p.dimMap with
    | some m => ", dim_map=[" ++ ", ".intercalate (m.map toString) ++ "]"
    | none => ""
  match p.sparse, p.steps with
  | some sd, _ => s!"gather_scatter_view<tile=({tile}){pad}, {p.tv.render}, sparse_dim={sd}>"
  | none, some st =>
    s!"strided_view<tile=({tile}), traversal_strides=[" ++ ",".intercalate (st.map toString) ++ s!"]{pad}, {p.tv.render}{dm}>"
  | none, none => s!"partition_view<tile=({tile}){pad}, {p.tv.render}{dm}>"

def Ty.render : Ty → String
  | .tile shape e => "!cuda_tile.tile<" ++ String.join (shape.map (fun d => toString d ++ "x")) ++ e.render ++ ">"
  | .token => "!cuda_tile.token"
  | .tensorView t => "!cuda_tile." ++ t.render
  | .partitionView p => "!cuda_tile." ++ p.render
  | .other r => r

end TIV
