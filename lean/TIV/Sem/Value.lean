/-
Runtime values for the TIV semantics (spec §5.1).

Every lane is a bit pattern (`Nat` below 2^w) or `poison` (deferred undefined behavior, MD-2).
Integers, pointers and floats share this representation, so arithmetic on the kernel side is GMP
accelerated `Nat` arithmetic. Tiles are stored row-major.
-/
import TIV.Syntax

namespace TIV.Sem

open TIV

inductive Lane where
  | v (bits : Nat)
  | poison
  deriving Repr, BEq, DecidableEq, Inhabited

def Lane.isPoison : Lane → Bool | .poison => true | _ => false
def Lane.bits : Lane → Nat | .v b => b | .poison => 0

structure Tile where
  shape : List Nat
  elem : ElemTy
  lanes : Array Lane
  deriving Repr, BEq, DecidableEq, Inhabited

structure TensorView where
  base : Nat
  elem : ElemTy
  shape : List Nat
  strides : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure PartitionView where
  tv : TensorView
  tile : List Nat
  dimMap : List Nat
  padding : Option String
  /-- `strided_view`: traversal strides (empty: a partition view, stepping by the tile shape) -/
  steps : List Nat := []
  /-- `gather_scatter_view`: the sparse dimension, indexed by a tile of element indices -/
  sparse : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A token carries the instance ids of every memory operation it (transitively) depends on. -/
inductive Val where
  | tile (t : Tile)
  | token (deps : List Nat)
  | tview (t : TensorView)
  | pview (p : PartitionView)
  deriving Repr, BEq, DecidableEq, Inhabited

def _root_.TIV.ElemTy.width : ElemTy → Nat
  | .int w => w
  | .ptr _ _ => 64
  | .float "f8E4M3FN" | .float "f8E5M2" | .float "f8E8M0FNU" | .float "f8E5M3FNU" => 8
  | .float "f4E2M1FN" => 4
  | .float "f16" | .float "bf16" => 16
  | .float "f64" => 64
  | .float _ => 32

/-- Storage size in bytes (spec §7.3.1 data layout; `i1` occupies one byte, MD-7). -/
def _root_.TIV.ElemTy.size : ElemTy → Nat
  | .int 1 | .int 8 => 1
  | .float "f8E4M3FN" | .float "f8E5M2" | .float "f8E8M0FNU" | .float "f8E5M3FNU" | .float "f4E2M1FN" => 1
  | .int 16 | .float "f16" | .float "bf16" => 2
  | .int 32 | .float "f32" | .float "tf32" => 4
  | _ => 8

def mask (w : Nat) (x : Nat) : Nat := x % 2 ^ w
def toSigned (w x : Nat) : Int := if x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x
def ofInt (w : Nat) (x : Int) : Nat := (x % (2 ^ w : Int)).toNat

def numel (shape : List Nat) : Nat := shape.foldl (· * ·) 1

/-- Row-major multi-index of flat position `i`. -/
def unflatten (shape : List Nat) (i : Nat) : List Nat :=
  (shape.foldr (fun d (acc : List Nat × Nat) => ((acc.2 % d) :: acc.1, acc.2 / d)) ([], i)).1

def flatten (shape idx : List Nat) : Nat :=
  (shape.zip idx).foldl (fun acc (d, x) => acc * d + x) 0

def Tile.scalar (t : Tile) : Lane := t.lanes[0]!
def mkTile (shape : List Nat) (elem : ElemTy) (f : Nat → Lane) : Tile :=
  { shape, elem, lanes := (Array.range (numel shape)).map f }

end TIV.Sem
