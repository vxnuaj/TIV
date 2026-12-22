import TIV.Meta.Checkpoint
import TIV.Meta.SafeCtl

/-! # Symbolic tiles (the symbolic run)

A Tier K witness that evaluates a run lane by lane does not fit in 8 GB: `cbv`'s proof of a
1024-element traversal inside a `match` grows superlinearly (`experiments/tier_k/pairs/tierk_witness`).
Here a tile is a formula in the lane index `i`, so a tile operation is one step: `LF` describes the
lanes, `LF.eval` gives lane `i`, and `STile.den` the concrete tile the semantics builds. Each
operation gets a theorem that the concrete operation on denoted tiles yields the denoted result. -/

namespace TIV.Meta

open TIV TIV.Sem

/-- Lane formulas in the lane index `i`. -/
inductive LF where
  /-- every lane equal -/
  | k (l : Lane)
  /-- `mask w (a + d * i)` -/
  | aff (a d w : Nat)
  /-- lanes below `n` follow `lo`, the rest `hi` (masks, partially active tiles) -/
  | step (n : Nat) (lo hi : LF)
  /-- the given lanes first, then `rest` (lanes read from memory) -/
  | pre (vs : List Lane) (rest : LF)
  /-- lane `i` follows lane `i % C` of the formula: a row vector broadcast down the rows of a 2-D tile
  (MoE's gather column offsets) -/
  | cols (C : Nat) (f : LF)
  deriving Repr, DecidableEq, Inhabited

def LF.eval : LF → Nat → Lane
  | .k l, _ => l
  | .aff a d w, i => .v (mask w (a + d * i))
  | .step n lo hi, i => if i < n then lo.eval i else hi.eval i
  | .pre vs rest, i => if i < vs.length then vs[i]! else rest.eval i
  | .cols C f, i => f.eval (i % C)

/-- A symbolic tile: shape, element type and lane formula. -/
structure STile where
  shape : List Nat
  elem : ElemTy
  f : LF
  deriving Repr, DecidableEq, Inhabited

/-- The concrete tile, as `mkTile` builds it. -/
def STile.den (t : STile) : Tile := mkTile t.shape t.elem t.f.eval

theorem den_lanes (t : STile) : t.den.lanes = (Array.range (numel t.shape)).map t.f.eval := rfl

/-- `iota` over `shape`: lane `i` is `i` reduced to the element width. -/
theorem iota_den (shape : List Nat) (e : ElemTy) :
    mkTile shape e (fun i => .v (mask e.width i)) = (STile.mk shape e (.aff 0 1 e.width)).den := by
  simp only [STile.den, LF.eval, Nat.zero_add, Nat.one_mul]

/-- The output tile type of result `k`. -/
def outTyOf (op : Op) (k : Nat) : List Nat × ElemTy := (op.outs.getD k (.other "?")).tileD

theorem pureStep_iota (fm : FloatModel) (op : Op) (vs : List Val) (h : op.short = "iota") :
    pureStep fm op vs =
      .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.aff 0 1 (outTyOf op 0).2.width)).den] := by
  simp only [pureStep, h, tyTile, pure_bind, outTyOf]
  rw [iota_den]; rfl

/-- `reshape` keeps the lanes: the same formula over the new shape (same element count). -/
theorem pureStep_reshape (fm : FloatModel) (op : Op) (t : STile) (h : op.short = "reshape")
    (hn : numel (outTyOf op 0).1 = numel t.shape) :
    pureStep fm op [.tile t.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 t.f).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD, outTyOf]
  simp only [outTyOf] at hn
  simp only [STile.den, mkTile]
  rw [hn]; rfl

theorem flatten_zeros : ∀ (sh : List Nat) (n : Nat), flatten sh (List.replicate n 0) = 0 := by
  intro sh n
  simp only [flatten]
  induction sh generalizing n with
  | nil => simp
  | cons d ds ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.replicate_succ, List.zip_cons_cons, List.foldl_cons, Nat.zero_mul, Nat.add_zero]
      exact ih n

theorem src_ones (c sa : List Nat) (h : sa.all (· == 1) = true) :
    (c.zip sa).map (fun (x, d) => if d == 1 then 0 else x) = List.replicate (c.zip sa).length 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < sa.length := by simp only [List.length_map, List.length_zip] at h1; omega
  simp only [List.getElem_map, List.getElem_zip, List.getElem_replicate]
  have : sa[i] = 1 := by
    have := List.all_eq_true.mp h _ (List.getElem_mem hi); simpa using this
  simp [this]

/-- `broadcast` of a single-lane tile (every dimension 1) is uniform. -/
theorem pureStep_broadcast1 (fm : FloatModel) (op : Op) (t : STile) (h : op.short = "broadcast")
    (h1 : t.shape.all (· == 1) = true) (h0 : 0 < numel t.shape) :
    pureStep fm op [.tile t.den] =
      .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k (t.f.eval 0))).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD, outTyOf]
  congr 3
  simp only [STile.den, mkTile, LF.eval]
  congr 1
  apply Array.ext (by simp)
  intro i hi1 hi2
  simp only [Array.getElem_map]
  rw [src_ones _ _ h1, flatten_zeros, getElem!_pos _ 0 (by simpa using h0)]
  simp

/-! #### `broadcast` of a uniform tile

Every source index of a `broadcast` lies inside the operand when its shape is compatible (each
dimension 1 or equal to the result's), so a tile whose lanes are all equal broadcasts to one. -/

theorem bc_foldl_mul (l : List Nat) (a : Nat) : l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih (a * x), ih (1 * x)]; simp [Nat.mul_assoc]

theorem bc_numel_cons (d : Nat) (ds : List Nat) : numel (d :: ds) = d * numel ds := by
  simp only [numel, List.foldl_cons]; rw [bc_foldl_mul]; simp

theorem bc_unflatten_fold (ds : List Nat) (i : Nat) :
    (ds.foldr (fun d (acc : List Nat × Nat) => ((acc.2 % d) :: acc.1, acc.2 / d)) ([], i)) = (unflatten ds i, i / numel ds) := by
  induction ds with
  | nil => simp [unflatten, numel]
  | cons d ds ih =>
    simp only [List.foldr_cons, unflatten] at ih ⊢
    rw [ih, bc_numel_cons, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem bc_unflatten_cons (d : Nat) (ds : List Nat) (i : Nat) :
    unflatten (d :: ds) i = (i / numel ds % d) :: unflatten ds i := by
  have := bc_unflatten_fold ds i
  simp only [unflatten, List.foldr_cons] at this ⊢
  rw [this]

/-- The fold of `flatten` stays below `(acc + 1)` times the product of the dimensions. -/
theorem bc_fold_lt : ∀ (ps : List (Nat × Nat)) (acc : Nat), (∀ p ∈ ps, p.2 < p.1) →
    ps.foldl (fun acc (p : Nat × Nat) => acc * p.1 + p.2) acc < (acc + 1) * (ps.map Prod.fst).foldl (· * ·) 1
  | [], acc, _ => by simp
  | (d, x) :: ps, acc, h => by
    simp only [List.foldl_cons, List.map_cons]
    have hx : x < d := h (d, x) List.mem_cons_self
    have ih := bc_fold_lt ps (acc * d + x) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [bc_foldl_mul _ (1 * d), Nat.one_mul]
    have : (acc * d + x + 1) ≤ (acc + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc _ < (acc * d + x + 1) * (ps.map Prod.fst).foldl (· * ·) 1 := ih
      _ ≤ (acc + 1) * d * (ps.map Prod.fst).foldl (· * ·) 1 := Nat.mul_le_mul_right _ this
      _ = (acc + 1) * (d * (ps.map Prod.fst).foldl (· * ·) 1) := by rw [Nat.mul_assoc]

theorem bc_flatten_lt (sh idx : List Nat) (hl : idx.length = sh.length)
    (h : ∀ k (hk : k < sh.length), idx[k]'(by omega) < sh[k]) : flatten sh idx < numel sh := by
  have hz : ((sh.zip idx).map Prod.fst) = sh := by
    rw [List.map_fst_zip]; omega
  have := bc_fold_lt (sh.zip idx) 0 (by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip]
    exact h k (by simp at hk; omega))
  simp only [hz, Nat.zero_add, Nat.one_mul] at this
  simpa [flatten, numel] using this

theorem bc_unflatten_length : ∀ (sh : List Nat) (i : Nat), (unflatten sh i).length = sh.length
  | [], _ => by simp [unflatten]
  | d :: ds, i => by rw [bc_unflatten_cons]; simp [bc_unflatten_length ds i]

theorem bc_unflatten_lt : ∀ (sh : List Nat) (i : Nat), (∀ d ∈ sh, 0 < d) →
    ∀ k (hk : k < (unflatten sh i).length), (unflatten sh i)[k] < sh[k]'(by rw [bc_unflatten_length] at hk; exact hk)
  | [], _, _, k, hk => by simp [unflatten] at hk
  | d :: ds, i, h, k, hk => by
    have hu := bc_unflatten_cons d ds i
    cases k with
    | zero =>
      simp only [hu, List.getElem_cons_zero]
      exact Nat.mod_lt _ (h d List.mem_cons_self)
    | succ k =>
      simp only [hu, List.getElem_cons_succ]
      exact bc_unflatten_lt ds i (fun x hx => h x (List.mem_cons_of_mem _ hx)) k (by simp [hu] at hk; omega)

theorem bc_numel_pos : ∀ (sh : List Nat) (i : Nat), i < numel sh → ∀ d ∈ sh, 0 < d
  | [], _, _, d, hd => by simp at hd
  | x :: xs, i, h, d, hd => by
    rw [bc_numel_cons] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases Nat.eq_zero_or_pos d with h0 | h0
      · simp [h0] at h
      · exact h0
    · have : 0 < numel xs := by
        rcases Nat.eq_zero_or_pos (numel xs) with h0 | h0
        · simp [h0] at h
        · exact h0
      exact bc_numel_pos xs 0 this d hd

/-- The operand shape is compatible with the result shape: same rank, each dimension 1 or equal. -/
def bcastOK (a out : List Nat) : Bool :=
  a.length == out.length && (List.range a.length).all fun k => a[k]! == 1 || a[k]! == out[k]!

theorem bc_src_lt (a out : List Nat) (hok : bcastOK a out = true) (i : Nat) (hi : i < numel out) :
    flatten a (((unflatten out i).zip a).map fun (x, d) => if d == 1 then 0 else x) < numel a := by
  simp only [bcastOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨hlen, hk⟩ := hok
  have hpos := bc_numel_pos out i hi
  have hul := bc_unflatten_length out i
  refine bc_flatten_lt _ _ (by simp [hul, hlen]) ?_
  intro k hka
  have hko : k < out.length := by omega
  simp only [List.getElem_map, List.getElem_zip]
  have hc := bc_unflatten_lt out i hpos k (by omega)
  rcases hk k hka with h1 | h1
  · rw [getElem!_pos a k hka] at h1; simp [h1]
  · rw [getElem!_pos a k hka, getElem!_pos out k hko] at h1
    by_cases ha : a[k] = 1
    · simp [ha]
    · rw [if_neg (by simpa using ha), h1]; exact hc

/-- `broadcast` of a uniform tile to a compatible shape is uniform. -/
theorem pureStep_broadcastK (fm : FloatModel) (op : Op) (t : STile) (l : Lane) (h : op.short = "broadcast")
    (hf : t.f = .k l) (hok : bcastOK t.shape (outTyOf op 0).1 = true) :
    pureStep fm op [.tile t.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k l)).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD, outTyOf]
  congr 3
  simp only [STile.den, mkTile, LF.eval]
  congr 1
  apply Array.ext (by simp)
  intro i hi1 hi2
  simp only [Array.getElem_map, Array.getElem_range]
  have hi : i < numel (outTyOf op 0).1 := by simpa [outTyOf] using hi2
  have hs := bc_src_lt _ _ hok i hi
  simp only [outTyOf] at hs
  rw [getElem!_pos _ _ (by simpa using hs)]
  simp [hf, LF.eval]

/-- `broadcast` of a row vector `[1, C]` down the rows of `[R, C]`: lane `i` is lane `i % C`. -/
theorem pureStep_broadcastRow (fm : FloatModel) (op : Op) (t : STile) (R C : Nat) (h : op.short = "broadcast")
    (ha : t.shape = [1, C]) (ho : (outTyOf op 0).1 = [R, C]) (hC : 0 < C) :
    pureStep fm op [.tile t.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.cols C t.f)).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD, outTyOf]
  simp only [outTyOf] at ho
  congr 3
  simp only [STile.den, mkTile, LF.eval]
  congr 1
  apply Array.ext (by simp)
  intro i hi1 hi2
  simp only [Array.getElem_map, Array.getElem_range]
  rw [ho, ha]
  have hu : unflatten [R, C] i = [i / C % R, i % C] := by
    rw [bc_unflatten_cons, bc_unflatten_cons]; simp [numel, unflatten]
  rw [hu]
  have hsrc : (([i / C % R, i % C].zip [1, C]).map fun (x, d) => if d == 1 then 0 else x) = [0, if C == 1 then 0 else i % C] := by
    simp
  rw [hsrc]
  have hf : flatten [1, C] [0, if C == 1 then 0 else i % C] = i % C := by
    by_cases h1 : C = 1
    · subst h1; simp [flatten, Nat.mod_one]
    · simp [flatten, h1]
  rw [hf]
  have hlt : i % C < (Array.range (numel [1, C])).size := by simp [numel]; exact Nat.mod_lt _ hC
  rw [getElem!_pos _ _ (by simpa [ha] using hlt)]
  simp [Array.getElem_map]

theorem ofInt_add_mask (w p q : Nat) : ofInt w ((mask w p : Nat) + (mask w q : Nat) : Int) = mask w (p + q) := by
  simp only [ofInt, mask]
  have : ((p % 2 ^ w : Nat) + (q % 2 ^ w : Nat) : Int) = ((p % 2 ^ w + q % 2 ^ w : Nat) : Int) := by push_cast; rfl
  rw [this, show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast, ← Nat.add_mod]
theorem ofInt_mul_mask (w p q : Nat) : ofInt w ((mask w p : Nat) * (mask w q : Nat) : Int) = mask w (p * q) := by
  simp only [ofInt, mask]
  have : ((p % 2 ^ w : Nat) * (q % 2 ^ w : Nat) : Int) = ((p % 2 ^ w * (q % 2 ^ w) : Nat) : Int) := by push_cast; rfl
  rw [this, show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast, ← Nat.mul_mod]

theorem intBin_add_none (w x y : Nat) : intBin "addi" "none" w x y = .v (ofInt w ((x : Int) + y)) := by
  simp [intBin]
theorem intBin_mul_none (w x y : Nat) : intBin "muli" "none" w x y = .v (ofInt w ((x : Int) * y)) := by
  simp [intBin]

/-- `addi` on formulas (no overflow flag), when the result stays a formula. -/
def LF.addF (w : Nat) : LF → LF → Option LF
  | .aff a1 d1 w1, .aff a2 d2 w2 => if (w1 == w && w2 == w) = true then some (.aff (a1 + a2) (d1 + d2) w) else none
  | .aff a d w1, .k (.v c) => if w1 = w then some (.aff (a + c) d w) else none
  | .k (.v c), .aff a d w1 => if w1 = w then some (.aff (c + a) d w) else none
  | .k (.v x), .k (.v y) => some (.k (.v (mask w (x + y))))
  | _, _ => none

/-- `muli` on formulas (no overflow flag): affine times a constant stays affine. -/
def LF.mulF (w : Nat) : LF → LF → Option LF
  | .aff a d w1, .k (.v c) => if w1 = w then some (.aff (a * c) (d * c) w) else none
  | .k (.v c), .aff a d w1 => if w1 = w then some (.aff (c * a) (c * d) w) else none
  | .k (.v x), .k (.v y) => some (.k (.v (mask w (x * y))))
  | _, _ => none

theorem mask_mask (w x : Nat) : mask w (mask w x) = mask w x := by simp [mask, Nat.mod_mod]

theorem ofInt_nat_add (w x y : Nat) : ofInt w ((x : Int) + y) = mask w (x + y) := by
  simp only [ofInt, mask]
  rw [show ((x : Int) + y) = ((x + y : Nat) : Int) by push_cast; rfl,
    show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem ofInt_nat_mul (w x y : Nat) : ofInt w ((x : Int) * y) = mask w (x * y) := by
  simp only [ofInt, mask]
  rw [show ((x : Int) * y) = ((x * y : Nat) : Int) by push_cast; rfl,
    show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem mask_add_l (w p q : Nat) : mask w (mask w p + q) = mask w (p + q) := by
  simp only [mask]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
theorem mask_add_r (w p q : Nat) : mask w (p + mask w q) = mask w (p + q) := by
  simp only [mask]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
theorem mask_mul_l (w p q : Nat) : mask w (mask w p * q) = mask w (p * q) := by
  simp only [mask]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
theorem mask_mul_r (w p q : Nat) : mask w (p * mask w q) = mask w (p * q) := by
  simp only [mask]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem addF_sound (w : Nat) (f g r : LF) (h : LF.addF w f g = some r) (i : Nat) :
    lift2 (intBin "addi" "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.addF at h
  split at h
  · next a1 d1 w1 a2 d2 w2 =>
    split at h
    · next hw =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨rfl, rfl⟩ := hw; simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, lift2, intBin_add_none, ofInt_nat_add, mask_add_l, mask_add_r]
      congr 2; rw [Nat.add_mul]; omega
    · cases h
  · next a d w1 c =>
    split at h
    · next hw =>
      subst hw; simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, lift2, intBin_add_none, ofInt_nat_add, mask_add_l]
      congr 2; omega
    · cases h
  · next c a d w1 =>
    split at h
    · next hw =>
      subst hw; simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, lift2, intBin_add_none, ofInt_nat_add, mask_add_r]
      congr 2; omega
    · cases h
  · next x y =>
    simp only [Option.some.injEq] at h; subst h
    simp only [LF.eval, lift2, intBin_add_none, ofInt_nat_add]
  · cases h

theorem mulF_sound (w : Nat) (f g r : LF) (h : LF.mulF w f g = some r) (i : Nat) :
    lift2 (intBin "muli" "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.mulF at h
  split at h
  · next a d w1 c =>
    split at h
    · next hw =>
      subst hw; simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, lift2, intBin_mul_none, ofInt_nat_mul, mask_mul_l]
      congr 2; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i c, ← Nat.mul_assoc]
    · cases h
  · next c a d w1 =>
    split at h
    · next hw =>
      subst hw; simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, lift2, intBin_mul_none, ofInt_nat_mul, mask_mul_r]
      congr 2; rw [Nat.mul_add, Nat.mul_assoc]
    · cases h
  · next x y =>
    simp only [Option.some.injEq] at h; subst h
    simp only [LF.eval, lift2, intBin_mul_none, ofInt_nat_mul]
  · cases h

theorem zipLanes_den (a b : STile) (hn : numel a.shape = numel b.shape) (g : Lane → Lane → Lane) :
    zipLanes a.den b.den g = (Array.range (numel a.shape)).map fun i => g (a.f.eval i) (b.f.eval i) := by
  apply Array.ext
  · simp [zipLanes, STile.den, mkTile, hn]
  · intro i h1 h2
    simp only [zipLanes, STile.den, mkTile, Array.getElem_map, Array.getElem_zip, Array.getElem_range]

/-- `andi` on formulas: constants, and 1-bit prefix masks. -/
def LF.andF (w : Nat) : LF → LF → Option LF
  | .k (.v x), .k (.v y) => some (.k (.v (mask w (x &&& y))))
  | .k (.v 1), .step n (.k (.v 1)) (.k (.v 0)) => if w = 1 then some (.step n (.k (.v 1)) (.k (.v 0))) else none
  | .step n (.k (.v 1)) (.k (.v 0)), .k (.v 1) => if w = 1 then some (.step n (.k (.v 1)) (.k (.v 0))) else none
  | .step n (.k (.v 1)) (.k (.v 0)), .step m (.k (.v 1)) (.k (.v 0)) =>
    if w = 1 then some (.step (min n m) (.k (.v 1)) (.k (.v 0))) else none
  | .k (.v x), .pre vs (.k (.v y)) =>
    if (vs.all (!·.isPoison)) = true then
      some (.pre (vs.map (lift2 (intBin "andi" "none" w) (.v x))) (.k (.v (mask w (x &&& y))))) else none
  | .pre vs (.k (.v y)), .k (.v x) =>
    if (vs.all (!·.isPoison)) = true then
      some (.pre (vs.map fun l => lift2 (intBin "andi" "none" w) l (.v x)) (.k (.v (mask w (y &&& x))))) else none
  | _, _ => none

theorem intBin_and_none (w a b : Nat) : intBin "andi" "none" w a b = .v (mask w (a &&& b)) := by
  simp only [intBin]
  simp only [show ("none" == "no_signed_wrap" || "none" == "no_wrap") = false from rfl,
    show ("none" == "no_unsigned_wrap" || "none" == "no_wrap") = false from rfl, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, if_false]
  simp only [ofInt, mask]
  rw [show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem andF_sound (w : Nat) (f g r : LF) (h : LF.andF w f g = some r) (i : Nat) :
    lift2 (intBin "andi" "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.andF at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp only [LF.eval, lift2, intBin_and_none]
  · split at h
    · next n hw => subst hw; simp only [Option.some.injEq] at h; subst h
                   simp only [LF.eval]; by_cases h1 : i < n <;> simp only [h1, if_true, if_false, lift2, intBin_and_none] <;> rfl
    · cases h
  · split at h
    · next n hw => subst hw; simp only [Option.some.injEq] at h; subst h
                   simp only [LF.eval]; by_cases h1 : i < n <;> simp only [h1, if_true, if_false, lift2, intBin_and_none] <;> rfl
    · cases h
  · split at h
    · next n m hw => subst hw; simp only [Option.some.injEq] at h; subst h
                     simp only [LF.eval, lift2, intBin_and_none]
                     by_cases h1 : i < n <;> by_cases h2 : i < m <;> simp [h1, h2, Nat.lt_min] <;> rfl
    · cases h
  · next x vs y =>
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, List.length_map]
      by_cases hi : i < vs.length
      · rw [if_pos hi, if_pos hi, getElem!_pos vs i hi, getElem!_pos _ i (by simpa using hi)]; simp
      · rw [if_neg hi, if_neg hi]; simp only [lift2, intBin_and_none]
    · cases h
  · next vs y x =>
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval, List.length_map]
      by_cases hi : i < vs.length
      · rw [if_pos hi, if_pos hi, getElem!_pos vs i hi, getElem!_pos _ i (by simpa using hi)]; simp
      · rw [if_neg hi, if_neg hi]; simp only [lift2, intBin_and_none]
    · cases h
  · cases h

/-- Formula version of the arithmetic of `pureStep` (no overflow flag): `n` is `addi` or `muli`. -/
def LF.arith0 (n : String) (w : Nat) (f g : LF) : Option LF :=
  if n = "addi" then LF.addF w f g else if n = "muli" then LF.mulF w f g
  else if n = "andi" then LF.andF w f g else none

theorem arith0_sound (n : String) (w : Nat) (f g r : LF) (h : LF.arith0 n w f g = some r) (i : Nat) :
    lift2 (intBin n "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.arith0 at h
  split at h
  · next hn => subst hn; exact addF_sound w f g r h i
  · split at h
    · next _ hn => subst hn; exact mulF_sound w f g r h i
    · split at h
      · next _ _ hn => subst hn; exact andF_sound w f g r h i
      · cases h

/-- A formula whose lanes repeat with period `C` (`cols`), or a uniform one; a uniform result collapses. -/
def colsN (C : Nat) : LF → LF
  | .k l => .k l
  | r => .cols C r

theorem colsN_eval (C : Nat) (r : LF) (i : Nat) : (colsN C r).eval i = r.eval (i % C) := by
  cases r <;> simp [colsN, LF.eval]

/-- `arith0`, also on `cols` formulas of one period (with each other or with uniform ones). -/
def LF.arithL (n : String) (w : Nat) (f g : LF) : Option LF :=
  match f, g with
  | .cols C a, .cols C' b => if C = C' then (LF.arith0 n w a b).map (colsN C) else none
  | .cols C a, .k l => (LF.arith0 n w a (.k l)).map (colsN C)
  | .k l, .cols C b => (LF.arith0 n w (.k l) b).map (colsN C)
  | _, _ => LF.arith0 n w f g

theorem arithL_sound (n : String) (w : Nat) (f g r : LF) (h : LF.arithL n w f g = some r) (i : Nat) :
    lift2 (intBin n "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.arithL at h
  split at h
  · rename_i C a C' b
    split at h
    · rename_i hC; subst hC
      cases hr : LF.arith0 n w a b with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact arith0_sound n w a b q hr (i % C)
    · cases h
  · rename_i C a l
    cases hr : LF.arith0 n w a (.k l) with
    | none => rw [hr] at h; cases h
    | some q =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [colsN_eval]; exact arith0_sound n w a (.k l) q hr (i % C)
  · rename_i l C b
    cases hr : LF.arith0 n w (.k l) b with
    | none => rw [hr] at h; cases h
    | some q =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [colsN_eval]; exact arith0_sound n w (.k l) b q hr (i % C)
  · exact arith0_sound n w f g r h i

/-- No lane of the formula is poison (decided on the formula). -/
def LF.noPoison : LF → Bool
  | .k l => !l.isPoison
  | .aff .. => true
  | .step _ lo hi => lo.noPoison && hi.noPoison
  | .pre vs rest => vs.all (!·.isPoison) && rest.noPoison
  | .cols _ f => f.noPoison

theorem eval_noPoison : ∀ (r : LF), r.noPoison = true → ∀ i, (r.eval i).isPoison = false
  | .k l, h, i => by simpa [LF.noPoison, LF.eval] using h
  | .aff .., _, i => rfl
  | .step n lo hi, h, i => by
    simp only [LF.noPoison, Bool.and_eq_true] at h
    simp only [LF.eval]; split
    · exact eval_noPoison lo h.1 i
    · exact eval_noPoison hi h.2 i
  | .pre vs rest, h, i => by
    simp only [LF.noPoison, Bool.and_eq_true, List.all_eq_true] at h
    simp only [LF.eval]; split
    · next hi =>
      have := h.1 vs[i] (List.getElem_mem hi)
      rw [getElem!_pos vs i hi]; simpa using this
    · exact eval_noPoison rest h.2 i
  | .cols C f, h, i => by
    simp only [LF.noPoison] at h
    simp only [LF.eval]; exact eval_noPoison f h (i % C)

theorem den_any_poison (t : STile) (h : t.f.noPoison = true) : t.den.lanes.any Lane.isPoison = false := by
  rw [anyP_false]
  intro i hi
  simp only [STile.den, mkTile, Array.getElem_map]
  exact eval_noPoison t.f h _

theorem addF_np (w : Nat) (f g r : LF) (h : LF.addF w f g = some r) : r.noPoison = true := by
  unfold LF.addF at h
  split at h <;> (try split at h) <;> first | (simp only [Option.some.injEq] at h; subst h; rfl) | cases h

theorem mulF_np (w : Nat) (f g r : LF) (h : LF.mulF w f g = some r) : r.noPoison = true := by
  unfold LF.mulF at h
  split at h <;> (try split at h) <;> first | (simp only [Option.some.injEq] at h; subst h; rfl) | cases h

theorem lift2_and_np (w : Nat) (a b : Lane) (ha : a.isPoison = false) (hb : b.isPoison = false) :
    (lift2 (intBin "andi" "none" w) a b).isPoison = false := by
  cases a <;> cases b <;> simp_all [lift2, intBin_and_none, Lane.isPoison]

theorem pre_and_np (w : Nat) (vs : List Lane) (r : Lane) (hr : r.isPoison = false) (F : Lane → Lane)
    (hF : ∀ l, l.isPoison = false → (F l).isPoison = false) (hv : (vs.all fun x => !x.isPoison) = true) :
    (LF.pre (vs.map F) (.k r)).noPoison = true := by
  simp only [LF.noPoison, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hv ⊢
  exact ⟨fun l hl => hF l (hv l hl), by simpa [LF.noPoison] using hr⟩

theorem andF_np (w : Nat) (f g r : LF) (h : LF.andF w f g = some r) : r.noPoison = true := by
  unfold LF.andF at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · split at h
    · next hv =>
      simp only [Option.some.injEq] at h; subst h
      exact pre_and_np w _ _ rfl _ (fun l hl => lift2_and_np w _ l rfl hl) hv
    · cases h
  · split at h
    · next hv =>
      simp only [Option.some.injEq] at h; subst h
      exact pre_and_np w _ _ rfl _ (fun l hl => lift2_and_np w l _ hl rfl) hv
    · cases h
  · cases h

theorem arithF0_noPoison (n : String) (w : Nat) (f g r : LF) (h : LF.arith0 n w f g = some r) : r.noPoison = true := by
  unfold LF.arith0 at h
  split at h
  · exact addF_np w f g r h
  · split at h
    · exact mulF_np w f g r h
    · split at h
      · exact andF_np w f g r h
      · cases h

theorem colsN_np (C : Nat) (q : LF) : (colsN C q).noPoison = q.noPoison := by
  cases q <;> rfl

theorem arithLF_noPoison (n : String) (w : Nat) (f g r : LF) (h : LF.arithL n w f g = some r) : r.noPoison = true := by
  unfold LF.arithL at h
  split at h
  · split at h
    · cases hr : LF.arith0 n w _ _ with
      | none => rw [hr] at h; cases h
      | some q => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rw [colsN_np]; exact arithF0_noPoison _ _ _ _ _ hr
    · cases h
  · cases hr : LF.arith0 n w _ _ with
    | none => rw [hr] at h; cases h
    | some q => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rw [colsN_np]; exact arithF0_noPoison _ _ _ _ _ hr
  · cases hr : LF.arith0 n w _ _ with
    | none => rw [hr] at h; cases h
    | some q => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; rw [colsN_np]; exact arithF0_noPoison _ _ _ _ _ hr
  · exact arithF0_noPoison _ _ _ _ _ h

/-- `arithL`, and `andi` with an all-zero operand (the other free of poison) is all zero (masks of
MoE's masked-out rows). -/
def LF.arith (n : String) (w : Nat) (f g : LF) : Option LF :=
  -- the result as "no lane active" (`step 0`), the form `maskK` reads
  if (decide (n = "andi") && decide (f = .k (.v 0)) && g.noPoison) = true then some (.step 0 (.k (.v 1)) (.k (.v 0)))
  else if (decide (n = "andi") && decide (g = .k (.v 0)) && f.noPoison) = true then some (.step 0 (.k (.v 1)) (.k (.v 0)))
  else LF.arithL n w f g

theorem and_zero_lane (w : Nat) (l : Lane) (hl : l.isPoison = false) :
    lift2 (intBin "andi" "none" w) (.v 0) l = .v 0 ∧ lift2 (intBin "andi" "none" w) l (.v 0) = .v 0 := by
  cases l with
  | poison => simp [Lane.isPoison] at hl
  | v y => simp [lift2, intBin_and_none, mask]

theorem arith_sound (n : String) (w : Nat) (f g r : LF) (h : LF.arith n w f g = some r) (i : Nat) :
    lift2 (intBin n "none" w) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.arith at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hc
    simp only [Option.some.injEq] at h; subst h
    simpa [LF.eval] using (and_zero_lane w _ (eval_noPoison g hg i)).1
  · split at h
    · rename_i _ hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hf⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      simpa [LF.eval] using (and_zero_lane w _ (eval_noPoison f hf i)).2
    · exact arithL_sound n w f g r h i

theorem arithF_noPoison (n : String) (w : Nat) (f g r : LF) (h : LF.arith n w f g = some r) : r.noPoison = true := by
  unfold LF.arith at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · exact arithLF_noPoison n w f g r h

/-- **Integer `addi`/`muli` without overflow flag, on symbolic tiles.** -/
theorem pureStep_arith (fm : FloatModel) (op : Op) (a b : STile) (r : LF)
    (hn : op.short = "addi" ∨ op.short = "muli" ∨ op.short = "andi") (hf : (enumV op "overflow").getD "none" = "none")
    (hs : numel a.shape = numel b.shape) (hr : LF.arith op.short a.elem.width a.f b.f = some r) :
    pureStep fm op [.tile a.den, .tile b.den] = .ok [.tile (STile.mk a.shape a.elem r).den] := by
  have hz : zipLanes a.den b.den (lift2 (intBin op.short "none" a.elem.width)) = (STile.mk a.shape a.elem r).den.lanes := by
    rw [zipLanes_den a b hs]
    simp only [STile.den, mkTile]
    congr 1; funext i; exact arith_sound op.short a.elem.width a.f b.f r hr i
  rcases hn with hn | hn | hn <;>
  · simp only [pureStep, hn, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD, hf,
      strict_none, Bool.false_eq_true, ↓reduceIte]
    have ha : (STile.den a).elem = a.elem := rfl
    rw [ha, ← hn, hz]
    rfl

/-- The range in which `interp sg w` is the identity. -/
def bound (sg : Bool) (w : Nat) : Nat := if sg then 2 ^ (w - 1) else 2 ^ w

theorem bound_le (sg : Bool) (w : Nat) : bound sg w ≤ 2 ^ w := by
  unfold bound; split
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.le_refl _

theorem interp_small (sg : Bool) (w x : Nat) (h : x < bound sg w) : interp sg w x = x := by
  cases sg
  · rfl
  · simp only [bound, if_true] at h
    simp only [interp, if_true, toSigned]
    rw [if_neg (by omega)]

theorem lt_ceil (i m d : Nat) (hd : 0 < d) (hm : 0 < m) : i < (m + d - 1) / d ↔ i * d < m := by
  rw [show i < (m + d - 1) / d ↔ i + 1 ≤ (m + d - 1) / d from Iff.rfl, Nat.le_div_iff_mul_le hd, Nat.add_mul]
  omega

/-- `less_than` of an increasing affine lane `a + d * i` against the constant `c`, on lanes below `n`:
lanes below `k` are 1, the rest 0, given no wrap at the endpoint and values in the range where
`interp` is the identity. -/
def LF.ltK0 (sg : Bool) (w n : Nat) (f g : LF) : Option LF :=
  match f, g with
  | .aff a d w1, .k (.v c) =>
    if (w1 == w && decide (0 < d) && decide (a + d * n < bound sg w) && decide (c < bound sg w)) = true then
      some (.step (if c ≤ a then 0 else (c - a + d - 1) / d) (.k (.v 1)) (.k (.v 0)))
    else none
  | .k (.v x), .k (.v y) =>
    some (.k (.v (if cmpPred "less_than" (interp sg w x) (interp sg w y) then 1 else 0)))
  | _, _ => none

theorem ltK0_sound (sg : Bool) (w n : Nat) (f g r : LF) (h : LF.ltK0 sg w n f g = some r) (i : Nat) (hi : i < n) :
    lift2 (fun x y => .v (if cmpPred "less_than" (interp sg w x) (interp sg w y) then 1 else 0)) (f.eval i) (g.eval i) =
      r.eval i := by
  unfold LF.ltK0 at h
  split at h
  · next a d w1 c =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hd⟩, hn⟩, hcb⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hlt : a + d * i < bound sg w1 := by
        have : d * i ≤ d * n := Nat.mul_le_mul_left d (by omega); omega
      have hm : mask w1 (a + d * i) = a + d * i := Nat.mod_eq_of_lt (by have := bound_le sg w1; omega)
      simp only [LF.eval, lift2, hm, interp_small sg w1 _ hlt, interp_small sg w1 _ hcb, cmpPred]
      simp only [decide_eq_true_eq, Int.ofNat_lt]
      by_cases hca : c ≤ a
      · rw [if_pos hca, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hca]
        have key := lt_ceil i (c - a) d hd (by omega)
        rw [Nat.mul_comm] at key
        by_cases hk : i < (c - a + d - 1) / d
        · rw [if_pos hk, if_pos (by have := key.mp hk; omega)]
        · rw [if_neg hk, if_neg (by intro hh; exact hk (key.mpr (by omega)))]
    · cases h
  · next x y => simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

/-- `ltK0`, also on `cols` formulas of one period (with each other or with uniform ones). -/
def LF.ltK (sg : Bool) (w n : Nat) (f g : LF) : Option LF :=
  match f, g with
  | .cols C a, .cols C' b => if C = C' ∧ 0 < C then (LF.ltK0 sg w C a b).map (colsN C) else none
  | .cols C a, .k l => if 0 < C then (LF.ltK0 sg w C a (.k l)).map (colsN C) else none
  | .k l, .cols C b => if 0 < C then (LF.ltK0 sg w C (.k l) b).map (colsN C) else none
  | _, _ => LF.ltK0 sg w n f g

theorem ltK_sound (sg : Bool) (w n : Nat) (f g r : LF) (h : LF.ltK sg w n f g = some r) (i : Nat) (hi : i < n) :
    lift2 (fun x y => .v (if cmpPred "less_than" (interp sg w x) (interp sg w y) then 1 else 0)) (f.eval i) (g.eval i) =
      r.eval i := by
  unfold LF.ltK at h
  split at h
  · rename_i C a C' b
    split at h
    · rename_i hC; obtain ⟨rfl, hC⟩ := hC
      cases hr : LF.ltK0 sg w C a b with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact ltK0_sound sg w C a b q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · rename_i C a l
    split at h
    · rename_i hC
      cases hr : LF.ltK0 sg w C a (.k l) with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact ltK0_sound sg w C a (.k l) q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · rename_i l C b
    split at h
    · rename_i hC
      cases hr : LF.ltK0 sg w C (.k l) b with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact ltK0_sound sg w C (.k l) b q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · exact ltK0_sound sg w n f g r h i hi

/-- **`cmpi less_than` on symbolic tiles** (an increasing affine lane against a constant). -/
theorem pureStep_cmpiLt (fm : FloatModel) (op : Op) (a b : STile) (r : LF) (h : op.short = "cmpi")
    (hp : (enumV op "comparison_predicate").getD "" = "less_than")
    (hs : numel a.shape = numel b.shape) (ho : numel (outTyOf op 0).1 = numel a.shape)
    (hr : LF.ltK (isSigned op) a.elem.width (numel a.shape) a.f b.f = some r) :
    pureStep fm op [.tile a.den, .tile b.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 r).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD, hp]
  simp only [outTyOf] at ho ⊢
  have ha : (STile.den a).elem = a.elem := rfl
  rw [ha, zipLanes_den a b hs]
  simp only [STile.den, mkTile]
  rw [ho]
  congr 4
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range]
  exact ltK_sound (isSigned op) a.elem.width (numel a.shape) a.f b.f r hr i (by simpa using h1)

/-- The `exti` lane function. -/
def extLane (sg : Bool) (wa we : Nat) : Lane → Lane
  | .v x => .v (ofInt we (interp sg wa x))
  | .poison => .poison

/-- `exti` on formulas, on lanes below `n`. -/
def LF.ext (sg : Bool) (wa we n : Nat) : LF → Option LF
  | .k l => some (.k (extLane sg wa we l))
  | .aff a d w1 =>
    if (w1 == wa && decide (a + d * n < bound sg wa) && decide (2 ^ wa ≤ 2 ^ we)) = true then some (.aff a d we) else none
  | .step m lo hi => match LF.ext sg wa we n lo, LF.ext sg wa we n hi with
    | some lo', some hi' => some (.step m lo' hi')
    | _, _ => none
  | .pre vs rest => (LF.ext sg wa we n rest).map (.pre (vs.map (extLane sg wa we)))
  | .cols .. => none

theorem ofInt_nat (w x : Nat) : ofInt w (x : Int) = mask w x := by
  simp only [ofInt, mask]
  rw [show ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) by push_cast; rfl, ← Int.natCast_emod, Int.toNat_natCast]

theorem ext_sound (sg : Bool) (wa we n : Nat) : ∀ (f r : LF), LF.ext sg wa we n f = some r → ∀ i, i < n →
    extLane sg wa we (f.eval i) = r.eval i
  | .k l, r, h, i, _ => by simp only [LF.ext, Option.some.injEq] at h; subst h; rfl
  | .aff a d w1, r, h, i, hi => by
    simp only [LF.ext] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hn⟩, hw⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hlt : a + d * i < bound sg w1 := by
        have : d * i ≤ d * n := Nat.mul_le_mul_left d (by omega); omega
      have hm : mask w1 (a + d * i) = a + d * i := Nat.mod_eq_of_lt (by have := bound_le sg w1; omega)
      simp only [LF.eval, extLane, hm, interp_small sg w1 _ hlt, ofInt_nat]
    · cases h
  | .step m lo hi, r, h, i, hi' => by
    simp only [LF.ext] at h
    split at h
    · next lo' hi'' h1 h2 =>
      simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval]
      split
      · exact ext_sound sg wa we n lo lo' h1 i hi'
      · exact ext_sound sg wa we n hi hi'' h2 i hi'
    · cases h
  | .pre vs rest, r, h, i, hi' => by
    simp only [LF.ext] at h
    cases hr : LF.ext sg wa we n rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [LF.eval, List.length_map]
      split
      · next hlt => rw [getElem!_pos vs i hlt, getElem!_pos _ i (by simpa using hlt)]; simp
      · exact ext_sound sg wa we n rest rest' hr i hi'

/-- **`exti` on symbolic tiles.** -/
theorem pureStep_exti (fm : FloatModel) (op : Op) (a : STile) (r : LF) (h : op.short = "exti")
    (ho : numel (outTyOf op 0).1 = numel a.shape)
    (hr : LF.ext (isSigned op) a.elem.width (outTyOf op 0).2.width (numel a.shape) a.f = some r) :
    pureStep fm op [.tile a.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 r).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD]
  simp only [outTyOf] at ho hr ⊢
  simp only [STile.den, mkTile]
  rw [ho]
  congr 4
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range]
  have := ext_sound (isSigned op) a.elem.width _ (numel a.shape) a.f r hr i (by simpa using h1)
  rw [← this]
  cases a.f.eval i <;> rfl

/-- The `offset` lane function for element size `sz` and offset width `w`. -/
def offLane (w : Nat) (sz : Int) : Lane → Lane → Lane :=
  lift2 fun a d =>
    let disp := toSigned w d * sz
    let r := (a : Int) + disp
    if r < 0 || r ≥ 2 ^ 64 || disp < -(2 ^ 63 : Int) || disp ≥ 2 ^ 63 then .poison else .v r.toNat

/-- `offset` of a uniform pointer `base` by an affine index, on lanes below `n`. -/
def LF.offK0 (w sz n : Nat) (f g : LF) : Option LF :=
  match f, g with
  | .k (.v base), .aff a d w1 =>
    if (w1 == w && decide (a + d * n < 2 ^ (w - 1)) && decide (base + (a + d * n) * sz < 2 ^ 64) &&
        decide ((a + d * n) * sz < 2 ^ 63)) = true then
      some (.aff (base + a * sz) (d * sz) 64)
    else none
  | _, _ => none

theorem offK0_sound (w sz n : Nat) (f g r : LF) (h : LF.offK0 w sz n f g = some r) (i : Nat) (hi : i < n) :
    offLane w (sz : Int) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.offK0 at h
  split at h
  · next base a d w1 =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hX : a + d * i ≤ a + d * n := by have := Nat.mul_le_mul_left d (Nat.le_of_lt hi); omega
      have hXs : (a + d * i) * sz ≤ (a + d * n) * sz := Nat.mul_le_mul_right sz hX
      have hlt : a + d * i < 2 ^ (w1 - 1) := by omega
      have hle : 2 ^ (w1 - 1) ≤ 2 ^ w1 := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : mask w1 (a + d * i) = a + d * i := Nat.mod_eq_of_lt (by omega)
      have hts : toSigned w1 (a + d * i) = ((a + d * i : Nat) : Int) := by
        simp only [toSigned]; rw [if_neg (by omega)]
      have hval : base + a * sz + d * sz * i = base + (a + d * i) * sz := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm sz i, ← Nat.mul_assoc]; omega
      simp only [LF.eval, offLane, lift2, hm, hts]
      rw [show (((a + d * i : Nat) : Int) * (sz : Int)) = (((a + d * i) * sz : Nat) : Int) by push_cast; rfl,
        show ((base : Int) + (((a + d * i) * sz : Nat) : Int)) = ((base + (a + d * i) * sz : Nat) : Int) by push_cast; rfl]
      have hb : base + (a + d * i) * sz < 2 ^ 64 := by omega
      have hd : (a + d * i) * sz < 2 ^ 63 := by omega
      have k0 : (0 : Int) ≤ ((a : Int) + d * i) * sz := by exact_mod_cast Nat.zero_le ((a + d * i) * sz)
      have k1 : ((a : Int) + d * i) * sz ≤ ((a : Int) + d * n) * sz := by exact_mod_cast hXs
      have k2 : (base : Int) + ((a : Int) + d * n) * sz < 2 ^ 64 := by exact_mod_cast h2
      have k3 : ((a : Int) + d * n) * sz < 2 ^ 63 := by exact_mod_cast h3
      rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; push_cast; omega)]
      rw [Int.toNat_natCast, hval]
      simp only [mask]; rw [Nat.mod_eq_of_lt hb]
    · cases h
  · cases h

/-- The element size `offset` scales by. -/
def szOf : ElemTy → Nat
  | .ptr q _ => q.size
  | _ => 1

theorem szOf_cast (e : ElemTy) : (match e with | .ptr q _ => (q.size : Int) | _ => 1) = ((szOf e : Nat) : Int) := by
  cases e <;> rfl


/-- `offK0`, also on `cols` formulas of one period (with each other or with uniform ones). -/
def LF.offK (w sz n : Nat) (f g : LF) : Option LF :=
  match f, g with
  | .cols C a, .cols C' b => if C = C' ∧ 0 < C then (LF.offK0 w sz C a b).map (colsN C) else none
  | .cols C a, .k l => if 0 < C then (LF.offK0 w sz C a (.k l)).map (colsN C) else none
  | .k l, .cols C b => if 0 < C then (LF.offK0 w sz C (.k l) b).map (colsN C) else none
  | _, _ => LF.offK0 w sz n f g

theorem offK_sound (w sz n : Nat) (f g r : LF) (h : LF.offK w sz n f g = some r) (i : Nat) (hi : i < n) :
    offLane w (sz : Int) (f.eval i) (g.eval i) = r.eval i := by
  unfold LF.offK at h
  split at h
  · rename_i C a C' b
    split at h
    · rename_i hC; obtain ⟨rfl, hC⟩ := hC
      cases hr : LF.offK0 w sz C a b with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact offK0_sound w sz C a b q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · rename_i C a l
    split at h
    · rename_i hC
      cases hr : LF.offK0 w sz C a (.k l) with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact offK0_sound w sz C a (.k l) q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · rename_i l C b
    split at h
    · rename_i hC
      cases hr : LF.offK0 w sz C (.k l) b with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [colsN_eval]; exact offK0_sound w sz C (.k l) b q hr (i % C) (Nat.mod_lt _ hC)
    · cases h
  · exact offK0_sound w sz n f g r h i hi

theorem offset_lanes (p off : STile) (r : LF) (sz : Nat) (hs : numel p.shape = numel off.shape)
    (hr : LF.offK off.elem.width sz (numel p.shape) p.f off.f = some r) :
    zipLanes p.den off.den (offLane off.elem.width (sz : Int)) = (STile.mk p.shape p.elem r).den.lanes := by
  rw [zipLanes_den p off hs]
  simp only [STile.den, mkTile]
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range]
  exact offK_sound off.elem.width sz (numel p.shape) p.f off.f r hr i (by simpa using h1)

/-- **`offset` on symbolic tiles** (uniform pointer, affine index). -/
theorem pureStep_offset (fm : FloatModel) (op : Op) (p off : STile) (r : LF) (h : op.short = "offset")
    (hs : numel p.shape = numel off.shape)
    (hr : LF.offK off.elem.width (szOf p.elem) (numel p.shape) p.f off.f = some r) :
    pureStep fm op [.tile p.den, .tile off.den] = .ok [.tile (STile.mk p.shape p.elem r).den] := by
  obtain ⟨psh, pe, pf⟩ := p
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  simp only at hs hr
  rw [zipLanes_den ⟨psh, pe, pf⟩ off hs]
  simp only [STile.den, mkTile]
  congr 4
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range]
  have := offK_sound off.elem.width (szOf pe) (numel psh) pf off.f r hr i (by simpa using h1)
  cases pe <;> first | exact this | simpa [offLane, szOf] using this

/-- **A splat `constant`** (one literal) is uniform. -/
theorem constStep_uniform (op : Op) (b : Nat)
    (hd : denseBits (outTyOf op 0).2 (constBody op) = some [b]) :
    constStep op = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k (.v b))).den] := by
  simp only [outTyOf] at hd ⊢
  simp only [constStep, tyTile, pure_bind, hd]
  simp only [List.length_singleton, beq_self_eq_true, if_true, List.getElem!_cons_zero, List.length_replicate,
    bne_self_eq_false, Bool.false_eq_true, if_false]
  simp only [STile.den, mkTile, LF.eval]
  congr 3
  simp only [Tile.mk.injEq, true_and]
  apply Array.ext (by simp)
  intro i h1 h2
  simp

theorem pureStep_constU (fm : FloatModel) (op : Op) (vs : List Val) (b : Nat) (h : op.short = "constant")
    (hd : denseBits (outTyOf op 0).2 (constBody op) = some [b]) :
    pureStep fm op vs = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k (.v b))).den] := by
  simp only [pureStep, h]
  exact constStep_uniform op b hd

/-! ### Pointer loads: only the active lanes are evaluated -/

theorem eff_bind_assoc' {α β γ : Type} : ∀ (t : Eff α) (f : α → Eff β) (g : β → Eff γ),
    (t.bind f).bind g = t.bind fun a => (f a).bind g
  | .ret a, f, g => rfl
  | .fail e, f, g => rfl
  | .fresh k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc' (k n) f g
  | .read a e d k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc' (k n) f g
  | .write a e v d k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc' k f g
  | .unspec k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc' (k n) f g
  | .order n k, f, g => by simp only [Eff.bind]; congr 1; funext l; exact eff_bind_assoc' (k l) f g
  | .setBlk b k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc' k f g
  | .tick k, f, g => by simp only [Eff.bind]; congr 1; funext u; exact eff_bind_assoc' (k u) f g
  | .attr a k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc' k f g

/-- One lane of `loadPtrLanes`. -/
def lpStep (pe : ElemTy) (deps : List Nat) (pl : Lane) (act : Bool) (pd : Option Lane) : M Lane :=
  if act then do
    let raw ← rd pl.bits pe deps
    pure (Lane.v (if pe == .int 1 then (if raw != 0 then 1 else 0) else raw))
  else match pd with
    | some l => pure l
    | none => do let u ← unspecValue; pure (Lane.v u)

theorem lpl_cons' (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) (i : Nat) (is : List Nat)
    (acc : Array Lane) :
    loadPtrLanes p m pad pe deps (i :: is) acc =
      (lpStep pe deps p.lanes[i]! (laneActive m i) (pad.map (·.lanes[i]!))).bind
        fun l => loadPtrLanes p m pad pe deps is (acc.push l) := by
  simp only [loadPtrLanes, lpStep]
  cases laneActive m i <;> cases pad <;> rfl

theorem lpl_append (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (xs ys : List Nat) (acc : Array Lane),
      loadPtrLanes p m pad pe deps (xs ++ ys) acc =
        (loadPtrLanes p m pad pe deps xs acc).bind fun a => loadPtrLanes p m pad pe deps ys a
  | [], ys, acc => rfl
  | x :: xs, ys, acc => by
    rw [List.cons_append, lpl_cons', lpl_cons', eff_bind_assoc']
    congr 1; funext l
    exact lpl_append p m pad pe deps xs ys (acc.push l)

theorem lpl_padded (p : Tile) (m : Option Tile) (t : Tile) (pe : ElemTy) (deps : List Nat) (l : Lane) :
    ∀ (ys : List Nat) (acc : Array Lane), (∀ i ∈ ys, laneActive m i = false) → (∀ i ∈ ys, t.lanes[i]! = l) →
      loadPtrLanes p m (some t) pe deps ys acc = .ret (acc ++ (List.replicate ys.length l).toArray)
  | [], acc, _, _ => by simp [loadPtrLanes]; rfl
  | y :: ys, acc, ha, hp => by
    rw [lpl_cons']
    simp only [lpStep, ha y (by simp), Option.map_some, hp y (by simp), Bool.false_eq_true, if_false]
    show loadPtrLanes p m (some t) pe deps ys (acc.push l) = _
    rw [lpl_padded p m t pe deps l ys (acc.push l) (fun i hi => ha i (by simp [hi])) (fun i hi => hp i (by simp [hi]))]
    congr 1
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      simp only [Array.size_push, Array.size_append, List.size_toArray, List.length_cons, List.length_replicate] at h1 h2
      rw [Array.getElem_append, Array.getElem_append]
      by_cases hi : i < acc.size
      · simp [hi, Array.getElem_push, show i < acc.size + 1 by omega]
      · by_cases he : i = acc.size
        · subst he; simp
        · simp only [hi, dite_false, Array.size_push]
          rw [dif_neg (by omega)]
          simp only [List.getElem_toArray, Array.getElem_replicate, List.getElem_cons, List.getElem_replicate]

theorem den_get (t : STile) (i : Nat) (hi : i < numel t.shape) : t.den.lanes[i]! = t.f.eval i := by
  simp only [STile.den, mkTile]
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

/-- **A masked pointer load evaluates only its active lanes**: with mask `step k 1 0` and uniform
padding `l`, the lanes from `k` on are the padding, with no effect. -/
theorem lpl_masked (p : Tile) (m pad : STile) (pe : ElemTy) (deps : List Nat) (k n : Nat) (l : Lane)
    (hk : k ≤ n) (hm : numel m.shape = n) (hp : numel pad.shape = n)
    (hmf : m.f = .step k (.k (.v 1)) (.k (.v 0))) (hpf : pad.f = .k l) :
    loadPtrLanes p (some m.den) (some pad.den) pe deps (List.range n) #[] =
      (loadPtrLanes p (some m.den) (some pad.den) pe deps (List.range k) #[]).bind
        fun a => .ret (a ++ (List.replicate (n - k) l).toArray) := by
  have hr : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hr, lpl_append]
  congr 1; funext a
  rw [lpl_padded p (some m.den) pad.den pe deps l _ a]
  · simp
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [laneActive]
    rw [den_get m (k + j) (by omega), hmf]
    simp only [LF.eval]
    rw [if_neg (by omega)]; rfl
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [den_get pad (k + j) (by omega), hpf]; rfl

/-! ### Pointer stores -/

theorem sl_append (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (xs ys : List Nat), storeLanes p v m pe deps (xs ++ ys) =
      (storeLanes p v m pe deps xs).bind fun _ => storeLanes p v m pe deps ys
  | [], ys => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, storeLanes]
    cases laneActive m x
    · simp only [Bool.false_eq_true, if_false]; exact sl_append p v m pe deps xs ys
    · simp only [if_true]
      show Eff.bind _ _ = Eff.bind (Eff.bind _ _) _
      rw [eff_bind_assoc']
      congr 1; funext u
      exact sl_append p v m pe deps xs ys

theorem sl_inactive (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (ys : List Nat), (∀ i ∈ ys, laneActive m i = false) → storeLanes p v m pe deps ys = .ret ()
  | [], _ => rfl
  | y :: ys, ha => by
    simp only [storeLanes, ha y (by simp), Bool.false_eq_true, if_false]
    exact sl_inactive p v m pe deps ys (fun i hi => ha i (by simp [hi]))

/-- **A masked pointer store writes only its active lanes.** -/
theorem sl_masked (p v : Tile) (m : STile) (pe : ElemTy) (deps : List Nat) (k n : Nat)
    (hk : k ≤ n) (hm : numel m.shape = n) (hmf : m.f = .step k (.k (.v 1)) (.k (.v 0))) :
    storeLanes p v (some m.den) pe deps (List.range n) =
      (storeLanes p v (some m.den) pe deps (List.range k)).bind fun _ => .ret () := by
  have hr : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hr, sl_append]
  congr 1; funext u
  apply sl_inactive
  intro i hi
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  simp only [laneActive]
  rw [den_get m (k + j) (by omega), hmf]
  simp only [LF.eval]
  rw [if_neg (by omega)]; rfl

/-! ### The symbolic interpreter: values and environments -/

/-- A value of the symbolic run: a symbolic tile, or a concrete (small) value. -/
inductive SVal where
  | sym (t : STile)
  | conc (v : Val)
  deriving Repr, Inhabited

def SVal.den : SVal → Val
  | .sym t => .tile t.den
  | .conc v => v

def denE (E : List (Nat × SVal)) : List (Nat × Val) := E.map fun (a, v) => (a, v.den)

/-- Lookup in symbolic bindings, falling back to the base environment. -/
def lookS (b : AEnv) : List (Nat × SVal) → Nat → SVal
  | [], x => .conc (b x)
  | (a, v) :: E, x => if x = a then v else lookS b E x

theorem lookS_den (b : AEnv) : ∀ (E : List (Nat × SVal)) (x : Nat), (lookS b E x).den = envOf b (denE E) x
  | [], x => rfl
  | (a, v) :: E, x => by
    simp only [lookS, denE, List.map_cons, envOf, AEnv.set]
    split
    · rfl
    · exact lookS_den b E x

/-- A concrete tile as a symbolic one: its lanes as a literal prefix. -/
def liftT (t : Tile) : STile := ⟨t.shape, t.elem, .pre t.lanes.toList (.k default)⟩

theorem liftT_den (t : Tile) (h : t.lanes.size = numel t.shape) : (liftT t).den = t := by
  obtain ⟨sh, e, ls⟩ := t
  simp only at h
  simp only [liftT, STile.den, mkTile, LF.eval, Array.length_toList]
  congr 1
  apply Array.ext (by simp [h])
  intro i h1 h2
  simp only [Array.getElem_map, Array.getElem_range]
  rw [if_pos (by simpa [h] using h1), getElem!_pos ls.toList i (by simpa using h2)]
  simp

/-- A symbolic tile for a value, lifting concrete tiles whose lane count matches their shape. -/
def toSym : SVal → Option STile
  | .sym t => some t
  | .conc (.tile t) => if t.lanes.size = numel t.shape then some (liftT t) else none
  | .conc _ => none

theorem toSym_den (v : SVal) (t : STile) (h : toSym v = some t) : v.den = .tile t.den := by
  cases v with
  | sym t' => simp only [toSym, Option.some.injEq] at h; subst h; rfl
  | conc w =>
    cases w with
    | tile t' =>
      simp only [toSym] at h
      split at h
      · next hs => simp only [Option.some.injEq] at h; subst h; simp only [SVal.den, liftT_den t' hs]
      · cases h
    | _ => simp [toSym] at h

/-- One-operand symbolic steps: `reshape`, single-lane `broadcast`, `broadcast` of a uniform tile or of a row vector, `exti`. -/
def sym1 (op : Op) (a : STile) : Option STile :=
  if (op.short == "reshape" && numel (outTyOf op 0).1 == numel a.shape) = true then
    some ⟨(outTyOf op 0).1, (outTyOf op 0).2, a.f⟩
  else if (op.short == "broadcast" && a.shape.all (· == 1) && decide (0 < numel a.shape)) = true then
    some ⟨(outTyOf op 0).1, (outTyOf op 0).2, .k (a.f.eval 0)⟩
  else if (op.short == "broadcast" && (match a.f with | .k _ => true | _ => false) && bcastOK a.shape (outTyOf op 0).1) = true then
    some ⟨(outTyOf op 0).1, (outTyOf op 0).2, a.f⟩
  else if (op.short == "broadcast" && (match a.shape, (outTyOf op 0).1 with
      | [1, C], [_, C'] => C == C' && decide (0 < C) | _, _ => false)) = true then
    some ⟨(outTyOf op 0).1, (outTyOf op 0).2, .cols (a.shape.getD 1 0) a.f⟩
  else if (op.short == "exti" && numel (outTyOf op 0).1 == numel a.shape) = true then
    (LF.ext (isSigned op) a.elem.width (outTyOf op 0).2.width (numel a.shape) a.f).map
      fun r => ⟨(outTyOf op 0).1, (outTyOf op 0).2, r⟩
  else none

theorem sym1_sound (fm : FloatModel) (op : Op) (a r : STile) (h : sym1 op a = some r) :
    pureStep fm op [.tile a.den] = .ok [.tile r.den] := by
  unfold sym1 at h
  by_cases c1 : op.short = "reshape" ∧ numel (outTyOf op 0).1 = numel a.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c1)] at h; simp only [Option.some.injEq] at h; subst h; exact pureStep_reshape fm op a c1.1 c1.2
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c1)] at h
  by_cases c2 : op.short = "broadcast" ∧ a.shape.all (· == 1) = true ∧ 0 < numel a.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c2)] at h; simp only [Option.some.injEq] at h; subst h
    exact pureStep_broadcast1 fm op a c2.1 c2.2.1 c2.2.2
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c2)] at h
  by_cases cb : op.short = "broadcast" ∧ (match a.f with | .k _ => true | _ => false) = true ∧
      bcastOK a.shape (outTyOf op 0).1 = true
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using cb)] at h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hb, hk, hok⟩ := cb
    cases hf : a.f with
    | k l => exact pureStep_broadcastK fm op a l hb hf hok
    | _ => rw [hf] at hk; cases hk
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using cb)] at h
  by_cases cr : op.short = "broadcast" ∧ (match a.shape, (outTyOf op 0).1 with
      | [1, C], [_, C'] => C == C' && decide (0 < C) | _, _ => false) = true
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using cr)] at h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hb, hm⟩ := cr
    split at hm
    · rename_i C R C' ha ho
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨rfl, hC⟩ := hm
      rw [ha]
      simpa [ha] using pureStep_broadcastRow fm op a R C hb ha ho hC
    · cases hm
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using cr)] at h
  by_cases c3 : op.short = "exti" ∧ numel (outTyOf op 0).1 = numel a.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c3)] at h
    cases hr : LF.ext (isSigned op) a.elem.width (outTyOf op 0).2.width (numel a.shape) a.f with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact pureStep_exti fm op a f c3.1 c3.2 hr
  · rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c3)] at h; cases h

/-- Two-operand symbolic steps: `addi`/`muli` without flag, `cmpi less_than`, `offset`. -/
def sym2 (op : Op) (a b : STile) : Option STile :=
  if ((op.short == "addi" || op.short == "muli" || op.short == "andi") && (enumV op "overflow").getD "none" == "none" &&
      numel a.shape == numel b.shape) = true then
    (LF.arith op.short a.elem.width a.f b.f).map fun r => ⟨a.shape, a.elem, r⟩
  else if (op.short == "cmpi" && (enumV op "comparison_predicate").getD "" == "less_than" &&
      numel a.shape == numel b.shape && numel (outTyOf op 0).1 == numel a.shape) = true then
    (LF.ltK (isSigned op) a.elem.width (numel a.shape) a.f b.f).map fun r => ⟨(outTyOf op 0).1, (outTyOf op 0).2, r⟩
  else if (op.short == "offset" && numel a.shape == numel b.shape) = true then
    (LF.offK b.elem.width (szOf a.elem) (numel a.shape) a.f b.f).map fun r => ⟨a.shape, a.elem, r⟩
  else none

theorem sym2_sound (fm : FloatModel) (op : Op) (a b r : STile) (h : sym2 op a b = some r) :
    pureStep fm op [.tile a.den, .tile b.den] = .ok [.tile r.den] := by
  unfold sym2 at h
  by_cases c1 : (op.short = "addi" ∨ op.short = "muli" ∨ op.short = "andi") ∧ (enumV op "overflow").getD "none" = "none" ∧
      numel a.shape = numel b.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c1)] at h
    cases hr : LF.arith op.short a.elem.width a.f b.f with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact pureStep_arith fm op a b f c1.1 c1.2.1 c1.2.2 hr
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c1)] at h
  by_cases c2 : op.short = "cmpi" ∧ (enumV op "comparison_predicate").getD "" = "less_than" ∧
      numel a.shape = numel b.shape ∧ numel (outTyOf op 0).1 = numel a.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c2)] at h
    cases hr : LF.ltK (isSigned op) a.elem.width (numel a.shape) a.f b.f with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact pureStep_cmpiLt fm op a b f c2.1 c2.2.1 c2.2.2.1 c2.2.2.2 hr
  rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c2)] at h
  by_cases c3 : op.short = "offset" ∧ numel a.shape = numel b.shape
  · rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c3)] at h
    cases hr : LF.offK b.elem.width (szOf a.elem) (numel a.shape) a.f b.f with
    | none => rw [hr] at h; cases h
    | some f =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact pureStep_offset fm op a b f c3.1 c3.2 hr
  · rw [if_neg (by simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, and_assoc, or_assoc] using c3)] at h; cases h

def SVal.isConc : SVal → Bool
  | .conc _ => true
  | .sym _ => false

/-- Concrete, or symbolic with few lanes (cheap to evaluate concretely). -/
def SVal.small : SVal → Bool
  | .conc _ => true
  | .sym t => decide (numel t.shape ≤ 64) ||
      (match t.f with | .k _ | .cols .. => decide (numel t.shape ≤ 4096) | _ => false)

/-- The symbolic result of a pure operation, when one of the symbolic rules applies. -/
def symRule (op : Op) (args : List SVal) : Option (List SVal) :=
  if op.short = "constant" then
    match denseBits (outTyOf op 0).2 (constBody op) with
    | some [b] => some [.sym ⟨(outTyOf op 0).1, (outTyOf op 0).2, .k (.v b)⟩]
    | _ => none
  else if op.short = "iota" then
    some [.sym ⟨(outTyOf op 0).1, (outTyOf op 0).2, .aff 0 1 (outTyOf op 0).2.width⟩]
  else
    match args.mapM toSym with
    | some [a] => (sym1 op a).map fun r => [.sym r]
    | some [a, b] => (sym2 op a b).map fun r => [.sym r]
    | _ => none

/-- A tile whose lanes are all equal, as a uniform symbolic tile (the same tile): a concrete tile, or a
symbolic one whose formula lists its lanes (`pre`). Keeps printed environments small and lets uniform
values stay uniform through later steps. -/
def compactV : SVal → SVal
  | .conc (.tile t) =>
    match t.lanes.toList with
    | l :: ls => if (decide (t.lanes.size = numel t.shape) && ls.all (fun x => decide (x = l))) = true then .sym ⟨t.shape, t.elem, .k l⟩ else .conc (.tile t)
    | [] => .conc (.tile t)
  | .sym ⟨sh, el, .pre (l :: ls) rest⟩ =>
    if (decide (numel sh ≤ ls.length + 1) && ls.all (fun x => decide (x = l))) = true then .sym ⟨sh, el, .k l⟩
    else .sym ⟨sh, el, .pre (l :: ls) rest⟩
  | v => v

theorem compactV_den (v : SVal) : (compactV v).den = v.den := by
  unfold compactV
  split
  · rename_i t
    split
    · rename_i l ls hl
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨hsz, hall⟩ := hc
        simp only [SVal.den, STile.den, mkTile, LF.eval]
        congr 1
        cases t with
        | mk sh el lanes =>
          simp only at hsz hl hall ⊢
          congr 1
          apply Array.ext (by simp [hsz])
          intro i h1 h2
          simp only [Array.getElem_map]
          have hli : lanes[i] ∈ lanes.toList := Array.getElem_mem_toList h2
          rw [hl] at hli
          rcases List.mem_cons.mp hli with h | h
          · exact h.symm
          · exact (hall _ h).symm
      · rfl
    · rfl
  · rename_i sh el l ls rest
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨hn, hall⟩ := hc
      simp only [SVal.den, STile.den, mkTile]
      congr 2
      apply Array.ext (by simp)
      intro i h1 h2
      simp only [Array.getElem_map, Array.getElem_range, LF.eval]
      have hi : i < numel sh := by simpa using h2
      have hlen : i < (l :: ls).length := by simp; omega
      rw [if_pos hlen, getElem!_pos (l :: ls) i hlen]
      cases i with
      | zero => rfl
      | succ i => exact (hall _ (List.getElem_mem (by simp at hlen; omega))).symm
    · rfl
  · rfl

/-- A pure operation in the symbolic run: a symbolic rule, else the concrete step on concrete values. -/
def symPure (fm : FloatModel) (op : Op) (args : List SVal) : Option (List SVal) :=
  match symRule op args with
  | some r => some r
  | none =>
    if args.all SVal.small then
      match pureStep fm op (args.map SVal.den) with
      | .ok rs => some ((rs.map .conc).map compactV)
      | .error _ => none
    else none

theorem mapM_len {α β} (f : α → Option β) : ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp only [hx, hxs, Option.bind_some, Option.some.injEq] at h; subst h
        simp [mapM_len f xs zs hxs]

theorem mapM_toSym_one (args : List SVal) (a : STile) (h : args.mapM toSym = some [a]) :
    args.map SVal.den = [.tile a.den] := by
  match args, h with
  | [v], h =>
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h
    cases hv : toSym v with
    | none => simp [hv] at h
    | some t => simp only [hv, Option.bind_some, Option.some.injEq, List.cons.injEq, and_true] at h; subst h
                simp [toSym_den v t hv]
  | [], h => simp at h
  | _ :: _ :: _, h => have := mapM_len toSym _ _ h; simp at this

theorem mapM_toSym_two (args : List SVal) (a b : STile) (h : args.mapM toSym = some [a, b]) :
    args.map SVal.den = [.tile a.den, .tile b.den] := by
  match args, h with
  | [v, w], h =>
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h
    cases hv : toSym v with
    | none => simp [hv] at h
    | some t =>
      cases hw : toSym w with
      | none => simp [hv, hw] at h
      | some u =>
        simp only [hv, hw, Option.bind_some, Option.some.injEq, List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [toSym_den v _ hv, toSym_den w _ hw]
  | [], h => simp at h
  | [_], h => have := mapM_len toSym _ _ h; simp at this
  | _ :: _ :: _ :: _, h => have := mapM_len toSym _ _ h; simp at this

/-- **Soundness of the symbolic pure step.** -/
theorem symPure_sound (fm : FloatModel) (op : Op) (args rs : List SVal) (h : symPure fm op args = some rs) :
    pureStep fm op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold symPure at h
  split at h
  · next r hr =>
    simp only [Option.some.injEq] at h; subst h
    unfold symRule at hr
    by_cases c1 : op.short = "constant"
    · rw [if_pos c1] at hr
      split at hr
      · next b hb =>
        simp only [Option.some.injEq] at hr; subst hr
        rw [pureStep_constU fm op _ b c1 hb]; rfl
      · cases hr
    rw [if_neg c1] at hr
    by_cases c2 : op.short = "iota"
    · rw [if_pos c2] at hr; simp only [Option.some.injEq] at hr; subst hr
      rw [pureStep_iota fm op _ c2]; rfl
    rw [if_neg c2] at hr
    split at hr
    · next a ha =>
      cases h1 : sym1 op a with
      | none => rw [h1] at hr; cases hr
      | some t =>
        rw [h1] at hr; simp only [Option.map_some, Option.some.injEq] at hr; subst hr
        rw [mapM_toSym_one args a ha, sym1_sound fm op a t h1]; rfl
    · next a b hab =>
      cases h2 : sym2 op a b with
      | none => rw [h2] at hr; cases hr
      | some t =>
        rw [h2] at hr; simp only [Option.map_some, Option.some.injEq] at hr; subst hr
        rw [mapM_toSym_two args a b hab, sym2_sound fm op a b t h2]; rfl
    · cases hr
  · split at h
    · split at h
      · next rs' hp =>
        simp only [Option.some.injEq] at h; subst h
        rw [hp, List.map_map, show SVal.den ∘ compactV = SVal.den from funext compactV_den]
        congr 1
        clear hp
        induction rs' with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, Function.comp, SVal.den]; rw [← ih]
      · cases h
    · cases h

/-! ### Float operations under the constant float model -/

/-- The float model with constant results (as `TierK.fmK`); witnesses run under it and transfer to
`execModel` by `defined_of_taintX`. -/
def fmZ : FloatModel where
  arith _ _ _ := 0
  cmp _ _ _ _ := false
  conv _ _ _ := 0
  ofInt _ _ := 0
  toInt _ _ := some 0
  mma _ _ m _ n _ _ _ := Array.replicate (m * n) 0

/-- **A float operation under `fmZ`** on poison-free symbolic tiles of one size is uniformly 0. -/
theorem floatLanes_Z (n : String) (t0 : STile) (ts : List STile) (hn : ∀ t ∈ ts, numel t.shape = numel t0.shape)
    (hp : ∀ t ∈ t0 :: ts, t.f.noPoison = true) :
    floatLanes fmZ n ((t0 :: ts).map STile.den) = (STile.mk t0.shape t0.elem (.k (.v 0))).den := by
  simp only [floatLanes, List.map_cons, List.getElem!_cons_zero]
  simp only [STile.den, mkTile, LF.eval]
  congr 1
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.size_map, Array.size_range] at h1
  simp only [Array.getElem_map, Array.getElem_range]
  rw [if_neg]
  · rfl
  · simp only [List.any_cons, List.any_map, Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and,
      Function.comp]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [getElem!_pos _ i (by simpa using h1)]
      simp only [Array.getElem_map, Array.getElem_range]
      simpa using eval_noPoison t0.f (hp t0 (by simp)) i
    · rw [getElem!_pos _ i (by simp only [STile.den, mkTile, Array.size_map, Array.size_range]; rw [hn t ht]; exact h1)]
      have := eval_noPoison t.f (hp t (by simp [ht])) i
      simpa [STile.den, mkTile] using this

/-- The load loop reads only the listed lanes of the pointer, mask and padding tiles. -/
theorem lpl_congr (p p' : Tile) (m m' pad pad' : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (is : List Nat) (acc : Array Lane),
      (∀ i ∈ is, p.lanes[i]! = p'.lanes[i]! ∧ laneActive m i = laneActive m' i ∧
        pad.map (·.lanes[i]!) = pad'.map (·.lanes[i]!)) →
      loadPtrLanes p m pad pe deps is acc = loadPtrLanes p' m' pad' pe deps is acc
  | [], acc, _ => rfl
  | i :: is, acc, h => by
    obtain ⟨h1, h2, h3⟩ := h i (by simp)
    rw [lpl_cons', lpl_cons', h1, h2, h3]
    congr 1; funext l
    exact lpl_congr p p' m m' pad pad' pe deps is (acc.push l) fun j hj => h j (by simp [hj])

/-- The first `k` lanes of a symbolic tile, as a concrete tile. -/
def smallOf (t : STile) (k : Nat) : Tile := { shape := [k], elem := t.elem, lanes := ((List.range k).map t.f.eval).toArray }

theorem smallOf_get (t : STile) (k i : Nat) (hi : i < k) (hk : k ≤ numel t.shape) :
    (smallOf t k).lanes[i]! = t.den.lanes[i]! := by
  rw [den_get t i (by omega), getElem!_pos _ i (by simp [smallOf, hi])]
  simp [smallOf]

theorem lpl_size (o : Oracle) (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (is : List Nat) (acc : Array Lane) (s : HS) (a : Array Lane) (s' : HS),
      handle o (loadPtrLanes p m pad pe deps is acc) s = (.ok a, s') → a.size = acc.size + is.length
  | [], acc, s, a, s', h => by simp [loadPtrLanes, handle] at h; obtain ⟨rfl, -⟩ := h; simp
  | i :: is, acc, s, a, s', h => by
    rw [lpl_cons'] at h
    rw [show ∀ (t : M Lane) (f : Lane → M (Array Lane)), Eff.bind t f = t >>= f from fun _ _ => rfl, handle_bind] at h
    split at h
    · next l s1 _ =>
      have := lpl_size o p m pad pe deps is (acc.push l) s1 a s' h
      simp at this; simp; omega
    · cases h

theorem loadPtrPre_sym (oty : Ty) (p m pad : STile) (ds : List Val) (pe : ElemTy) (attr : Option String)
    (hpe : p.elem = .ptr pe attr) (np1 : p.f.noPoison = true) (np2 : m.f.noPoison = true) (np3 : pad.f.noPoison = true) :
    loadPtrPre oty p.den [.tile m.den] [.tile pad.den] ds =
      .ok (some m.den, some pad.den, pe, tokenDeps ds, oty.tileD.1, oty.tileD.2) := by
  have h1 := den_any_poison p np1
  have h2 := den_any_poison m np2
  have h3 := den_any_poison pad np3
  have he : p.den.elem = .ptr pe attr := hpe
  simp only [loadPtrPre, noPoison, Val.tileD, h1, h2, h3, he, tyTile]
  rfl

/-- **A masked pointer load on symbolic tiles**: only the `k` active lanes are evaluated, on small
tiles; the rest of the result is the padding. -/
theorem loadPtrStep_sym (o : Oracle) (oty : Ty) (p m pad : STile) (ds : List Val) (pe : ElemTy)
    (attr : Option String) (k n : Nat) (l : Lane) (s : HS)
    (hpe : p.elem = .ptr pe attr) (hk : k ≤ n) (hpn : numel p.shape = n) (hm : numel m.shape = n)
    (hp : numel pad.shape = n) (hmf : m.f = .step k (.k (.v 1)) (.k (.v 0))) (hpf : pad.f = .k l)
    (np1 : p.f.noPoison = true) (np3 : pad.f.noPoison = true) (hsh : numel oty.tileD.1 = n) :
    handle o (loadPtrStep oty p.den [.tile m.den] [.tile pad.den] ds) s =
      match handle o (loadPtrLanes (smallOf p k) (some (smallOf m k)) (some (smallOf pad k)) pe (tokenDeps ds)
          (List.range k) #[]) s.fresh with
      | (.ok acc, s') =>
        (.ok [.tile (STile.mk oty.tileD.1 oty.tileD.2 (.pre acc.toList (.k l))).den, .token (s.next :: tokenDeps ds)], s')
      | (.error e, s') => (.error e, s') := by
  have np2 : m.f.noPoison = true := by rw [hmf]; rfl
  have hsize : (STile.den p).lanes.size = n := by simp [STile.den, mkTile, hpn]
  simp only [loadPtrStep, handle_bind, loadPtrPre_sym oty p m pad ds pe attr hpe np1 np2 np3, handle_lift]
  rw [show handle o freshInst s = (.ok s.next, s.fresh) from rfl]
  simp only
  rw [hsize, lpl_masked p.den m pad pe (tokenDeps ds) k n l hk hm hp hmf hpf]
  rw [lpl_congr p.den (smallOf p k) (some m.den) (some (smallOf m k)) (some pad.den) (some (smallOf pad k)) pe
    (tokenDeps ds) (List.range k) #[] (fun i hi => by
      simp only [List.mem_range] at hi
      refine ⟨(smallOf_get p k i hi (by omega)).symm, ?_, ?_⟩
      · simp only [laneActive]; rw [smallOf_get m k i hi (by omega)]
      · simp only [Option.map_some, smallOf_get pad k i hi (by omega)])]
  rw [show ∀ (t : M (Array Lane)) (f : Array Lane → M (Array Lane)), Eff.bind t f = t >>= f from fun _ _ => rfl,
    handle_bind]
  cases hr : handle o (loadPtrLanes (smallOf p k) (some (smallOf m k)) (some (smallOf pad k)) pe (tokenDeps ds)
      (List.range k) #[]) s.fresh with
  | mk r s1 =>
    cases r with
    | error e => rfl
    | ok acc =>
      have hsz := lpl_size o _ _ _ pe (tokenDeps ds) (List.range k) #[] s.fresh acc s1 hr
      simp only [List.size_toArray, List.length_range, List.length_nil, Nat.zero_add] at hsz
      simp only [handle, pure]
      congr 4
      simp only [STile.den, mkTile, hsh]
      simp only [Tile.mk.injEq, true_and]
      apply Array.ext
      · simp; omega
      · intro i h1 h2
        simp only [Array.getElem_map, Array.getElem_range, LF.eval, Array.length_toList, hsz]
        rw [Array.getElem_append]
        split
        · next hi => rw [if_pos (by omega), getElem!_pos acc.toList i (by simpa using hi)]; simp
        · next hi =>
          rw [if_neg (by omega)]
          simp

/-! ### Pointer stores on symbolic tiles -/

theorem sl_congr (p p' v v' : Tile) (m m' : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (is : List Nat), (∀ i ∈ is, p.lanes[i]! = p'.lanes[i]! ∧ v.lanes[i]! = v'.lanes[i]! ∧
      laneActive m i = laneActive m' i) →
      storeLanes p v m pe deps is = storeLanes p' v' m' pe deps is
  | [], _ => rfl
  | i :: is, h => by
    obtain ⟨h1, h2, h3⟩ := h i (by simp)
    simp only [storeLanes, storeLane, h1, h2, h3]
    rw [sl_congr p p' v v' m m' pe deps is fun j hj => h j (by simp [hj])]

theorem storeValOk_sym (p v m : STile) (hv : v.f.noPoison = true) (hn : numel v.shape = numel p.shape) :
    storeValOk p.den v.den (some m.den) = .ok () := by
  simp only [storeValOk]
  rw [if_neg]
  · rfl
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, not_exists, not_and]
    intro i hi _
    have hi' : i < numel p.shape := by simpa [STile.den, mkTile] using hi
    rw [den_get v i (by omega)]
    simp [eval_noPoison v.f hv i]

/-- **A masked pointer store on symbolic tiles**: only the `k` active lanes are written, from small tiles. -/
theorem storeStep_sym (o : Oracle) (p v m : STile) (ds : List Val) (pe : ElemTy) (attr : Option String)
    (k n : Nat) (s : HS) (hpe : p.elem = .ptr pe attr) (hk : k ≤ n) (hpn : numel p.shape = n)
    (hvn : numel v.shape = n) (hm : numel m.shape = n) (hmf : m.f = .step k (.k (.v 1)) (.k (.v 0)))
    (np1 : p.f.noPoison = true) (npv : v.f.noPoison = true) :
    handle o (storeStep p.den v.den [.tile m.den] ds) s =
      match handle o (storeLanes (smallOf p k) (smallOf v k) (some (smallOf m k)) pe (tokenDeps ds) (List.range k))
          s.fresh with
      | (.ok _, s') => (.ok [.token (s.next :: tokenDeps ds)], s')
      | (.error e, s') => (.error e, s') := by
  have np2 : m.f.noPoison = true := by rw [hmf]; rfl
  have hsize : (STile.den p).lanes.size = n := by simp [STile.den, mkTile, hpn]
  have hpre : storePre p.den [.tile m.den] ds = .ok (some m.den, pe, tokenDeps ds) := by
    have h1 := den_any_poison p np1
    have h2 := den_any_poison m np2
    have he : p.den.elem = .ptr pe attr := hpe
    simp only [storePre, noPoison, Val.tileD, h1, h2, he]; rfl
  simp only [storeStep, handle_bind, hpre, handle_lift, storeValOk_sym p v m npv (by omega)]
  rw [show handle o freshInst s = (.ok s.next, s.fresh) from rfl]
  simp only
  rw [hsize, sl_masked p.den v.den m pe (tokenDeps ds) k n hk hm hmf]
  rw [sl_congr p.den (smallOf p k) v.den (smallOf v k) (some m.den) (some (smallOf m k)) pe (tokenDeps ds)
    (List.range k) (fun i hi => by
      simp only [List.mem_range] at hi
      refine ⟨(smallOf_get p k i hi (by omega)).symm, (smallOf_get v k i hi (by omega)).symm, ?_⟩
      simp only [laneActive]; rw [smallOf_get m k i hi (by omega)])]
  rw [show ∀ (t : M Unit) (f : Unit → M Unit), Eff.bind t f = t >>= f from fun _ _ => rfl, handle_bind]
  cases hr : handle o (storeLanes (smallOf p k) (smallOf v k) (some (smallOf m k)) pe (tokenDeps ds) (List.range k))
      s.fresh with
  | mk r s1 => cases r <;> rfl

theorem lanes_v_bits (ls : Array Lane) (h : ls.any Lane.isPoison = false) : (ls.map Lane.bits).map Lane.v = ls := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_map]
  have : ls[i].isPoison = false := by
    rw [Array.any_eq_false] at h; exact Bool.eq_false_iff.mpr (fun hh => h i (by simpa using h2) hh)
  cases hl : ls[i] with
  | v b => rfl
  | poison => rw [hl] at this; cases this

/-- **`mmaf`/`mmai` under `fmZ`** on poison-free 2-D operands: uniformly 0 in the accumulator's type. -/
theorem pureStep_mmaZ (op : Op) (a b c : STile) (m k x nn : Nat) (h : op.short = "mmaf" ∨ op.short = "mmai")
    (ha : a.shape = [m, k]) (hb : b.shape = [x, nn]) (hc : numel c.shape = m * nn)
    (np1 : a.f.noPoison = true) (np2 : b.f.noPoison = true) (np3 : c.f.noPoison = true) :
    pureStep fmZ op [.tile a.den, .tile b.den, .tile c.den] = .ok [.tile (STile.mk c.shape c.elem (.k (.v 0))).den] := by
  have h1 := den_any_poison a np1
  have h2 := den_any_poison b np2
  have h3 := den_any_poison c np3
  have hsa : a.den.shape = [m, k] := ha
  have hsb : b.den.shape = [x, nn] := hb
  rcases h with h | h <;>
  · simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, List.any_cons,
      List.any_nil, Val.tileD]
    simp only [h1, h2, h3, Bool.or_false, Bool.false_eq_true, if_false, hsa, hsb]
    show Except.ok [Val.tile { c.den with lanes := (Array.replicate (m * nn) 0).map Lane.v }] = _
    simp only [STile.den, mkTile, LF.eval]
    congr 3
    simp only [Tile.mk.injEq, true_and]
    apply Array.ext (by simp [hc])
    intro i _ _
    simp

/-- A pure operation in the symbolic run under `fmZ`: float operations on poison-free symbolic
tiles give the uniform tile 0 (`floatLanes_Z`); everything else as `symPure`. -/
def symPureZ0 (op : Op) (args : List SVal) : Option (List SVal) :=
  if floatOpNames.contains op.short then
    match args.mapM toSym with
    | some (t0 :: ts) =>
      if (ts.all (fun t => numel t.shape == numel t0.shape) && (t0 :: ts).all (·.f.noPoison)) = true then
        some [.sym ⟨t0.shape, t0.elem, .k (.v 0)⟩]
      else symPure fmZ op args
    | _ => symPure fmZ op args
  else symPure fmZ op args

theorem mapM_toSym_den : ∀ (args : List SVal) (ts : List STile), args.mapM toSym = some ts →
    args.map SVal.den = ts.map fun t => .tile t.den
  | [], ts, h => by simp at h; subst h; rfl
  | v :: vs, ts, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hv : toSym v with
    | none => simp [hv] at h
    | some t =>
      cases hvs : vs.mapM toSym with
      | none => simp [hv, hvs] at h
      | some us =>
        simp only [hv, hvs, Option.bind_some, Option.some.injEq] at h; subst h
        simp [toSym_den v t hv, mapM_toSym_den vs us hvs]

theorem symPureZ0_sound (op : Op) (args rs : List SVal) (h : symPureZ0 op args = some rs) :
    pureStep fmZ op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold symPureZ0 at h
  split at h
  · next hf =>
    split at h
    · next t0 ts hts =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
        rw [pureStep_float fmZ op _ hf, mapM_toSym_den args _ hts]
        simp only [List.map_map, List.map_cons, List.map_nil]
        have : (Val.tileD ∘ fun t : STile => Val.tile t.den) = STile.den := by funext t; rfl
        rw [this, show (Val.tile t0.den).tileD = t0.den from rfl,
          show t0.den :: ts.map STile.den = (t0 :: ts).map STile.den from rfl, floatLanes_Z (floatKey op) t0 ts hc.1 hc.2]
        rfl
      · exact symPure_sound fmZ op args rs h
    · exact symPure_sound fmZ op args rs h
  · exact symPure_sound fmZ op args rs h

theorem den_lane_np' (t : STile) (h : t.f.noPoison = true) (j : Nat) : (t.den.lanes[j]!).isPoison = false := by
  by_cases hj : j < numel t.shape
  · rw [den_get t j hj]; exact eval_noPoison t.f h j
  · rw [getElem!_neg _ j (by simpa [STile.den, mkTile] using hj)]; rfl

/-- **`fpowi` under `fmZ`** of poison-free tiles of one size: uniformly 0. -/
theorem pureStep_fpowiZ (op : Op) (x k : STile) (h : op.short = "fpowi") (hn : numel k.shape = numel x.shape)
    (h1 : x.f.noPoison = true) (h2 : k.f.noPoison = true) :
    pureStep fmZ op [.tile x.den, .tile k.den] = .ok [.tile (STile.mk x.shape x.elem (.k (.v 0))).den] := by
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  congr 3
  simp only [STile.den, mkTile, LF.eval, zipLanes]
  simp only [Tile.mk.injEq, true_and]
  apply Array.ext (by simp [hn])
  intro i hi1 _
  simp only [Array.size_map, Array.size_zip, Array.size_range, hn, Nat.min_self] at hi1
  simp only [Array.getElem_map, Array.getElem_zip, Array.getElem_range]
  have a1 := eval_noPoison x.f h1 i
  have a2 := eval_noPoison k.f h2 i
  cases e1 : x.f.eval i with
  | poison => rw [e1] at a1; cases a1
  | v a =>
    cases e2 : k.f.eval i with
    | poison => rw [e2] at a2; cases a2
    | v b => simp [lift2, fmZ]

def fpowiZ (op : Op) (args : List SVal) : Option (List SVal) :=
  if op.short == "fpowi" then
    match args.mapM toSym with
    | some [x, k] =>
      if (numel k.shape == numel x.shape && x.f.noPoison && k.f.noPoison) = true then
        some [.sym ⟨x.shape, x.elem, .k (.v 0)⟩]
      else none
    | _ => none
  else none

theorem fpowiZ_sound (op : Op) (args rs : List SVal) (h : fpowiZ op args = some rs) :
    pureStep fmZ op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold fpowiZ at h
  split at h
  · next hop =>
    split at h
    · next x k hts =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.some.injEq] at h; subst h
        rw [mapM_toSym_den args _ hts]
        exact pureStep_fpowiZ op x k (by simpa using hop) hc.1.1 hc.1.2 hc.2
      · cases h
    · cases h
  · cases h

theorem den_get_zero (t : STile) (h : t.f = .k (.v 0)) (j : Nat) : t.den.lanes[j]! = .v 0 := by
  by_cases hj : j < numel t.shape
  · rw [den_get t j hj, h]; rfl
  · rw [getElem!_neg _ j (by simpa [STile.den, mkTile] using hj)]; rfl

/-- **`permute` of the uniform-0 tile**: uniformly 0 (out-of-range reads give the default lane, 0). -/
theorem pureStep_permuteZ (fm : FloatModel) (op : Op) (a : STile) (h : op.short = "permute") (ha : a.f = .k (.v 0)) :
    pureStep fm op [.tile a.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k (.v 0))).den] := by
  simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD]
  simp only [outTyOf]
  simp only [STile.den, mkTile, LF.eval]
  congr 4
  apply Array.map_congr_left
  intro i _
  exact den_get_zero a ha _

/-- **`select` between two uniform tiles under a literal-prefix condition** (more than one lane). -/
def selL (x y : Lane) : Lane → Lane
  | .poison => .poison
  | .v b => if b % 2 == 1 then x else y

theorem pureStep_selectPre (fm : FloatModel) (op : Op) (c x y : STile) (vs : List Lane) (r a b : Lane)
    (h : op.short = "select") (hc : c.f = .pre vs (.k r)) (hx : x.f = .k a) (hy : y.f = .k b)
    (hn1 : numel c.shape ≠ 1) (hn : numel c.shape = numel x.shape) (hny : numel y.shape = numel x.shape) :
    pureStep fm op [.tile c.den, .tile x.den, .tile y.den] =
      .ok [.tile (STile.mk x.shape x.elem (.pre (vs.map (selL a b)) (.k (selL a b r)))).den] := by
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  have hs : (STile.den c).lanes.size = numel c.shape := by simp [STile.den, mkTile]
  have hsx : (STile.den x).lanes.size = numel x.shape := by simp [STile.den, mkTile]
  rw [if_neg (by rw [hs]; exact hn1)]
  congr 3
  simp only [STile.den, mkTile] at hsx ⊢
  simp only [Tile.mk.injEq, true_and]
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.size_map, Array.size_range] at h1
  simp only [Array.getElem_map, Array.getElem_range]
  have hci : (Array.map c.f.eval (Array.range (numel c.shape)))[i]! = (LF.pre vs (.k r)).eval i := by
    rw [getElem!_pos _ i (by simp; omega)]; simp [hc]
  have hxi : (Array.map x.f.eval (Array.range (numel x.shape)))[i]! = a := by
    rw [getElem!_pos _ i (by simp; omega)]; simp [hx, LF.eval]
  have hyi : (Array.map y.f.eval (Array.range (numel y.shape)))[i]! = b := by
    rw [getElem!_pos _ i (by simp; omega)]; simp [hy, LF.eval]
  rw [hci, hxi, hyi]
  simp only [LF.eval, List.length_map]
  by_cases hi : i < vs.length
  · rw [if_pos hi, if_pos hi, getElem!_pos vs i hi, getElem!_pos _ i (by simpa using hi)]
    simp only [List.getElem_map]
    cases vs[i] <;> rfl
  · rw [if_neg hi, if_neg hi]
    cases r <;> rfl

/-- `permute` of the uniform-0 tile, and `select` between uniform tiles under a prefix condition. -/
def extraZ (op : Op) (args : List SVal) : Option (List SVal) :=
  if op.short == "permute" then
    match args.mapM toSym with
    | some [t] =>
      match t.f with
      | .k (.v 0) => some [.sym ⟨(outTyOf op 0).1, (outTyOf op 0).2, .k (.v 0)⟩]
      | _ => none
    | _ => none
  else if op.short == "select" then
    match args.mapM toSym with
    | some [c, x, y] =>
      match c.f, x.f, y.f with
      | .pre vs (.k r), .k a, .k b =>
        if (numel c.shape != 1 && numel c.shape == numel x.shape && numel y.shape == numel x.shape) = true then
          some [.sym ⟨x.shape, x.elem, .pre (vs.map (selL a b)) (.k (selL a b r))⟩]
        else none
      | _, _, _ => none
    | _ => none
  else none

theorem extraZ_sound (fm : FloatModel) (op : Op) (args rs : List SVal) (h : extraZ op args = some rs) :
    pureStep fm op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold extraZ at h
  split at h
  · next hop =>
    split at h
    · next t hts =>
      split at h
      · next ht =>
        simp only [Option.some.injEq] at h; subst h
        rw [mapM_toSym_den args _ hts]
        exact pureStep_permuteZ fm op t (by simpa using hop) ht
      · cases h
    · cases h
  · split at h
    · next _ hop =>
      split at h
      · next c x y hts =>
        split at h
        · next vs r a b hc hx hy =>
          split at h
          · next hn =>
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hn
            simp only [Option.some.injEq] at h; subst h
            rw [mapM_toSym_den args _ hts]
            exact pureStep_selectPre fm op c x y vs r a b (by simpa using hop) hc hx hy hn.1.1 hn.1.2 hn.2
          · cases h
        · cases h
      · cases h
    · cases h

/-- **`select` of two equal uniform tiles** under a poison-free condition: that tile. -/
theorem pureStep_selectU (fm : FloatModel) (op : Op) (c x : STile) (l : Lane) (h : op.short = "select")
    (hx : x.f = .k l) (hc : c.f.noPoison = true) :
    pureStep fm op [.tile c.den, .tile x.den, .tile x.den] = .ok [.tile x.den] := by
  have hcp := den_any_poison c hc
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  split
  · next h1 =>
    have hl0 : (c.den.lanes[0]!).isPoison = false := by
      rw [getElem!_pos _ 0 (by omega)]
      rw [Array.any_eq_false] at hcp
      exact Bool.eq_false_iff.mpr (fun hh => hcp 0 (by omega) hh)
    split
    · next hp => rw [hp] at hl0; cases hl0
    · next b _ => split <;> rfl
  · next h1 =>
    congr 3
    simp only [STile.den, mkTile, hx, LF.eval]
    simp only [Tile.mk.injEq, true_and]
    apply Array.ext (by simp)
    intro i h2 _
    simp only [Array.size_map, Array.size_range] at h2
    simp only [Array.getElem_map, Array.getElem_range]
    have hci : (c.den.lanes[i]!).isPoison = false := den_lane_np' c hc i
    cases hcl : c.den.lanes[i]! with
    | poison => rw [hcl] at hci; cases hci
    | v b =>
      rw [show (Array.map c.f.eval (Array.range (numel c.shape)))[i]! = Lane.v b from hcl]
      simp only
      rw [getElem!_pos _ i (by simpa using h2)]
      simp

/-- A condition formula mapped through `selL a b`. -/
def selF (a b : Lane) : LF → Option LF
  | .k l => some (.k (selL a b l))
  | .step n lo hi => match selF a b lo, selF a b hi with
    | some g1, some g2 => some (.step n g1 g2)
    | _, _ => none
  | .pre vs r => (selF a b r).map (.pre (vs.map (selL a b)))
  | .aff .. => none
  | .cols .. => none

theorem selF_eval (a b : Lane) : ∀ (f g : LF), selF a b f = some g → ∀ i, g.eval i = selL a b (f.eval i)
  | .k l, g, h, i => by simp only [selF, Option.some.injEq] at h; subst h; rfl
  | .step n lo hi, g, h, i => by
    simp only [selF] at h
    split at h
    · next g1 g2 h1 h2 =>
      simp only [Option.some.injEq] at h; subst h
      simp only [LF.eval]
      split
      · exact selF_eval a b lo g1 h1 i
      · exact selF_eval a b hi g2 h2 i
    · cases h
  | .pre vs r, g, h, i => by
    simp only [selF] at h
    cases hr : selF a b r with
    | none => rw [hr] at h; cases h
    | some g1 =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      simp only [LF.eval, List.length_map]
      split
      · next hi => rw [getElem!_pos _ i (by simpa using hi), getElem!_pos vs i hi]; simp
      · exact selF_eval a b r g1 hr i
  | .aff .., g, h, i => by simp [selF] at h

/-- **`select` between uniform tiles** (more than one lane): the condition formula mapped. -/
theorem pureStep_selectF (fm : FloatModel) (op : Op) (c x y : STile) (g : LF) (a b : Lane)
    (h : op.short = "select") (hg : selF a b c.f = some g) (hx : x.f = .k a) (hy : y.f = .k b)
    (hn1 : numel c.shape ≠ 1) (hn : numel c.shape = numel x.shape) (hny : numel y.shape = numel x.shape) :
    pureStep fm op [.tile c.den, .tile x.den, .tile y.den] = .ok [.tile (STile.mk x.shape x.elem g).den] := by
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  have hs : (STile.den c).lanes.size = numel c.shape := by simp [STile.den, mkTile]
  rw [if_neg (by rw [hs]; exact hn1)]
  congr 3
  simp only [STile.den, mkTile]
  simp only [Tile.mk.injEq, true_and]
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.size_map, Array.size_range] at h1
  simp only [Array.getElem_map, Array.getElem_range]
  have hci : (Array.map c.f.eval (Array.range (numel c.shape)))[i]! = c.f.eval i := by
    rw [getElem!_pos _ i (by simp; omega)]; simp
  have hxi : (Array.map x.f.eval (Array.range (numel x.shape)))[i]! = a := by
    rw [getElem!_pos _ i (by simp; omega)]; simp [hx, LF.eval]
  have hyi : (Array.map y.f.eval (Array.range (numel y.shape)))[i]! = b := by
    rw [getElem!_pos _ i (by simp; omega)]; simp [hy, LF.eval]
  rw [hci, hxi, hyi, selF_eval a b c.f g hg i]
  cases c.f.eval i <;> rfl

/-- **`select` under a one-lane condition**: the chosen operand. -/
theorem pureStep_selectOne (fm : FloatModel) (op : Op) (c : STile) (vx vy : Val) (bb : Nat)
    (h : op.short = "select") (hn : numel c.shape = 1) (hc : c.f.eval 0 = .v bb) :
    pureStep fm op [.tile c.den, vx, vy] = .ok [if bb % 2 == 1 then vx else vy] := by
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
  have hs : (STile.den c).lanes.size = 1 := by simp [STile.den, mkTile, hn]
  rw [if_pos hs, den_get c 0 (by omega), hc]
  rfl

/-- `select` in the symbolic run: by a one-lane condition, or between uniform tiles lane by lane. -/
def selectU (op : Op) (args : List SVal) : Option (List SVal) :=
  if op.short == "select" then
    match args with
    | [cv, xv, yv] =>
      match toSym cv with
      | some c =>
        if numel c.shape == 1 then
          match c.f.eval 0 with
          | .v bb => some [if bb % 2 == 1 then xv else yv]
          | .poison => none
        else
          match toSym xv, toSym yv with
          | some x, some y =>
            match x.f, y.f with
            | .k a, .k b =>
              if (numel c.shape == numel x.shape && numel y.shape == numel x.shape) = true then
                (selF a b c.f).map fun g => [.sym ⟨x.shape, x.elem, g⟩]
              else none
            | _, _ => none
          | _, _ => none
      | none => none
    | _ => none
  else none

theorem selectU_sound (fm : FloatModel) (op : Op) (args rs : List SVal) (h : selectU op args = some rs) :
    pureStep fm op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold selectU at h
  split at h
  · next hop =>
    have hop' : op.short = "select" := by simpa using hop
    split at h
    · next cv xv yv =>
      split at h
      · next c hc =>
        simp only [List.map_cons, List.map_nil, toSym_den cv c hc]
        split at h
        · next hn =>
          split at h
          · next bb hb =>
            simp only [Option.some.injEq] at h; subst h
            rw [pureStep_selectOne fm op c _ _ bb hop' (by simpa using hn) hb]
            split <;> rfl
          · cases h
        · next hn =>
          split at h
          · next x y hx hy =>
            split at h
            · next a b hfx hfy =>
              split at h
              · next hc2 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                cases hg : selF a b c.f with
                | none => rw [hg] at h; cases h
                | some g =>
                  rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  rw [toSym_den xv x hx, toSym_den yv y hy]
                  exact pureStep_selectF fm op c x y g a b hop' hg hfx hfy (by simpa using hn) hc2.1 hc2.2
              · cases h
            · cases h
          · cases h
      · cases h
    · cases h
  · cases h

/-- **`ftof` and `itof` under `fmZ`** on a poison-free symbolic tile: uniformly 0. -/
theorem pureStep_convZ (op : Op) (a : STile) (h : op.short = "ftof" ∨ op.short = "itof")
    (ho : numel (outTyOf op 0).1 = numel a.shape) (hnp : a.f.noPoison = true) :
    pureStep fmZ op [.tile a.den] = .ok [.tile (STile.mk (outTyOf op 0).1 (outTyOf op 0).2 (.k (.v 0))).den] := by
  rcases h with h | h <;>
  · simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD]
    simp only [outTyOf] at ho ⊢
    simp only [STile.den, mkTile]
    rw [ho]
    congr 4
    apply Array.ext (by simp)
    intro i h1 _
    simp only [Array.getElem_map, Array.getElem_range, LF.eval]
    have := eval_noPoison a.f hnp i
    cases hl : a.f.eval i with
    | v x => rfl
    | poison => rw [hl] at this; cases this

/-- `ftof`/`itof` under `fmZ`. -/
def convZ (op : Op) (args : List SVal) : Option (List SVal) :=
  if (op.short == "ftof" || op.short == "itof") = true then
    match args.mapM toSym with
    | some [a] =>
      if (numel (outTyOf op 0).1 == numel a.shape && a.f.noPoison) = true then
        some [.sym ⟨(outTyOf op 0).1, (outTyOf op 0).2, .k (.v 0)⟩]
      else none
    | _ => none
  else none

theorem convZ_sound (op : Op) (args rs : List SVal) (h : convZ op args = some rs) :
    pureStep fmZ op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold convZ at h
  split at h
  · next hop =>
    split at h
    · next a hts =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Bool.or_eq_true, beq_iff_eq] at hop
        rw [mapM_toSym_den args _ hts]
        exact pureStep_convZ op a hop hc.1 hc.2
      · cases h
    · cases h
  · cases h

/-- `mmaf`/`mmai` under `fmZ` on poison-free 2-D symbolic operands: the accumulator. -/
def mmaZ (op : Op) (args : List SVal) : Option (List SVal) :=
  if (op.short == "mmaf" || op.short == "mmai") = true then
    match args.mapM toSym with
    | some [a, b, c] =>
      match a.shape, b.shape with
      | [m, _], [_, nn] =>
        if (numel c.shape == m * nn && a.f.noPoison && b.f.noPoison && c.f.noPoison) = true then
          some [.sym ⟨c.shape, c.elem, .k (.v 0)⟩]
        else none
      | _, _ => none
    | _ => none
  else none

theorem mmaZ_sound (op : Op) (args rs : List SVal) (h : mmaZ op args = some rs) :
    pureStep fmZ op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold mmaZ at h
  split at h
  · next hop =>
    split at h
    · next a b c hts =>
      split at h
      · next m k x nn ha hb =>
        split at h
        · next hp =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          simp only [Bool.or_eq_true, beq_iff_eq] at hop
          rw [mapM_toSym_den args _ hts]
          exact pureStep_mmaZ op a b c m k x nn hop ha hb hp.1.1.1 hp.1.1.2 hp.1.2 hp.2
        · cases h
      · cases h
    · cases h
  · cases h

/-- A pure operation in the symbolic run under `fmZ`. -/
def symPureZ (op : Op) (args : List SVal) : Option (List SVal) :=
  match mmaZ op args with
  | some r => some r
  | none =>
    match convZ op args with
    | some r => some r
    | none =>
      match selectU op args with
      | some r => some r
      | none =>
        match fpowiZ op args with
        | some r => some r
        | none =>
          match extraZ op args with
          | some r => some r
          | none => symPureZ0 op args

theorem symPureZ_sound (op : Op) (args rs : List SVal) (h : symPureZ op args = some rs) :
    pureStep fmZ op (args.map SVal.den) = .ok (rs.map SVal.den) := by
  unfold symPureZ at h
  split at h
  · next r hr => simp only [Option.some.injEq] at h; subst h; exact mmaZ_sound op args r hr
  · split at h
    · next r hr => simp only [Option.some.injEq] at h; subst h; exact convZ_sound op args r hr
    · split at h
      · next r hr => simp only [Option.some.injEq] at h; subst h; exact selectU_sound fmZ op args r hr
      · split at h
        · next r hr => simp only [Option.some.injEq] at h; subst h; exact fpowiZ_sound op args r hr
        · split at h
          · next r hr => simp only [Option.some.injEq] at h; subst h; exact extraZ_sound fmZ op args r hr
          · exact symPureZ0_sound op args rs h

/-! ### The symbolic interpreter -/

/-- The prefix length `k` of a mask formula `step k 1 0`. -/
def maskK : LF → Option Nat
  | .step k (.k (.v 1)) (.k (.v 0)) => some k
  | _ => none

theorem maskK_eq (f : LF) (k : Nat) (h : maskK f = some k) : f = .step k (.k (.v 1)) (.k (.v 0)) := by
  unfold maskK at h; split at h <;> simp_all

def padK : LF → Option Lane
  | .k l => some l
  | _ => none

theorem padK_eq (f : LF) (l : Lane) (h : padK f = some l) : f = .k l := by
  unfold padK at h; split at h <;> simp_all

def ptrElem : ElemTy → Option (ElemTy × Option String)
  | .ptr pe a => some (pe, a)
  | _ => none

theorem ptrElem_eq (e pe : ElemTy) (a : Option String) (h : ptrElem e = some (pe, a)) : e = .ptr pe a := by
  unfold ptrElem at h; split at h <;> simp_all

/-- A masked pointer load in the symbolic run (operands `p`, `mask`, `pad`, tokens). -/
def symLoad (o : Oracle) (oty : Ty) (pv mv padv : SVal) (ds : List SVal) (s : HS) : Option (List SVal × HS) := do
  let p ← toSym pv
  let m ← toSym mv
  let pad ← toSym padv
  let (pe, _) ← ptrElem p.elem
  let k ← maskK m.f
  let l ← padK pad.f
  let n := numel p.shape
  if (decide (k ≤ n) && numel m.shape == n && numel pad.shape == n && p.f.noPoison && pad.f.noPoison &&
      numel oty.tileD.1 == n && ds.all SVal.isConc) = true then
    let dv := ds.map SVal.den
    match handle o (loadPtrLanes (smallOf p k) (some (smallOf m k)) (some (smallOf pad k)) pe (tokenDeps dv)
        (List.range k) #[]) s.fresh with
    | (.ok acc, s') =>
      some ([.sym ⟨oty.tileD.1, oty.tileD.2, .pre acc.toList (.k l)⟩, .conc (.token (s.next :: tokenDeps dv))], s')
    | (.error _, _) => none
  else none

/-- A masked pointer store in the symbolic run (operands `p`, value, `mask`, tokens). -/
def symStore (o : Oracle) (pv vv mv : SVal) (ds : List SVal) (s : HS) : Option (List SVal × HS) := do
  let p ← toSym pv
  let v ← toSym vv
  let m ← toSym mv
  let (pe, _) ← ptrElem p.elem
  let k ← maskK m.f
  let n := numel p.shape
  if (decide (k ≤ n) && numel m.shape == n && numel v.shape == n && p.f.noPoison && v.f.noPoison &&
      ds.all SVal.isConc) = true then
    let dv := ds.map SVal.den
    match handle o (storeLanes (smallOf p k) (smallOf v k) (some (smallOf m k)) pe (tokenDeps dv) (List.range k))
        s.fresh with
    | (.ok _, s') => some ([.conc (.token (s.next :: tokenDeps dv))], s')
    | (.error _, _) => none
  else none

/-- A memory operation in the symbolic run: a masked pointer load or store on symbolic tiles, else
the concrete step on concrete values. -/
def symMem (o : Oracle) (op : Op) (args : List SVal) (s : HS) : Option (List SVal × HS) :=
  let sym : Option (List SVal × HS) :=
    if isWeakOp op then
      match op.short, segsOf op, args with
      | "load_ptr_tko", [1, 1, 1, d], pv :: mv :: padv :: ds =>
        if d = ds.length then symLoad o (op.outs.getD 0 (.other "?")) pv mv padv ds s else none
      | "store_ptr_tko", [1, 1, 1, d], pv :: vv :: mv :: ds =>
        if d = ds.length then symStore o pv vv mv ds s else none
      | _, _, _ => none
    else none
  match sym with
  | some r => some r
  | none =>
    if args.all SVal.small then
      match handle o (memStep fmZ op (args.map SVal.den)) s with
      | (.ok rs, s') => some (rs.map .conc, s')
      | (.error _, _) => none
    else none

def bindLS (E : List (Nat × SVal)) (res : Nat) : List SVal → List (Nat × SVal)
  | [] => E
  | v :: vs => bindLS ((res, v) :: E) (res + 1) vs

/-- The symbolic run of the first `k` straight-line nodes (`pre`), from symbolic bindings `E` and a
concrete state. -/
def symPre (o : Oracle) (cx : Ctx) (b : AEnv) :
    Nat → STree → List (Nat × SVal) → HS → Option (List (Nat × SVal) × HS)
  | 0, _, E, s => some (E, s)
  | k + 1, .bid g res t, E, s => symPre o cx b k t (bindLS E res ((bidVals cx g).map .conc)) s
  | k + 1, .pure sg args res n t, E, s =>
    match symPureZ sg.toOp (args.map (lookS b E)) with
    | some rs => if rs.length = n then symPre o cx b k t (bindLS E res rs) s else none
    | none => none
  | k + 1, .mem sg args res n t, E, s =>
    match symMem o sg.toOp (args.map (lookS b E)) s with
    | some (rs, s') => if rs.length = n then symPre o cx b k t (bindLS E res rs) s' else none
    | none => none
  | k + 1, .mov srcs res t, E, s => symPre o cx b k t (bindLS E res (srcs.map (lookS b E))) s
  | _ + 1, _, E, s => some (E, s)

/-! ### Soundness of the symbolic interpreter -/

theorem splitSegs_1113 {α} (a b c : α) (ds : List α) :
    splitSegs [1, 1, 1, ds.length] (a :: b :: c :: ds) = [[a], [b], [c], ds] := by
  simp [splitSegs, List.foldl]

theorem memStep_load (fm : FloatModel) (op : Op) (vals : List Val) (h1 : op.short = "load_ptr_tko")
    (hw : isWeakOp op = true) :
    memStep fm op vals = loadPtrStep (op.outs.getD 0 (.other "?")) ((splitSegs (segsOf op) vals).getD 0 [])[0]!.tileD
      ((splitSegs (segsOf op) vals).getD 1 []) ((splitSegs (segsOf op) vals).getD 2 [])
      ((splitSegs (segsOf op) vals).getD 3 []) := by
  simp only [memStep, h1, hw, if_true]

theorem memStep_store (fm : FloatModel) (op : Op) (vals : List Val) (h1 : op.short = "store_ptr_tko")
    (hw : isWeakOp op = true) :
    memStep fm op vals = storeStep ((splitSegs (segsOf op) vals).getD 0 [])[0]!.tileD
      ((splitSegs (segsOf op) vals).getD 1 [])[0]!.tileD ((splitSegs (segsOf op) vals).getD 2 [])
      ((splitSegs (segsOf op) vals).getD 3 []) := by
  simp only [memStep, h1, hw, if_true]

theorem symLoad_sound (o : Oracle) (oty : Ty) (pv mv padv : SVal) (ds : List SVal) (s : HS) (rs : List SVal)
    (s' : HS) (h : symLoad o oty pv mv padv ds s = some (rs, s')) :
    handle o (loadPtrStep oty pv.den.tileD [mv.den] [padv.den] (ds.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symLoad at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases hp : toSym pv with
  | none => simp [hp] at h
  | some p =>
  cases hm : toSym mv with
  | none => simp [hp, hm] at h
  | some m =>
  cases hpad : toSym padv with
  | none => simp [hp, hm, hpad] at h
  | some pad =>
  cases he : ptrElem p.elem with
  | none => simp [hp, hm, hpad, he] at h
  | some pa =>
  obtain ⟨pe, attr⟩ := pa
  cases hk : maskK m.f with
  | none => simp [hp, hm, hpad, he, hk] at h
  | some k =>
  cases hl : padK pad.f with
  | none => simp [hp, hm, hpad, he, hk, hl] at h
  | some l =>
  simp only [hp, hm, hpad, he, hk, hl, Option.bind_some] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hkn, hmn⟩, hpn⟩, np1⟩, np3⟩, hon⟩, hds⟩ := hc
    rw [toSym_den pv p hp, toSym_den mv m hm, toSym_den padv pad hpad]
    rw [show (Val.tile p.den).tileD = p.den from rfl]
    rw [loadPtrStep_sym o oty p m pad _ pe attr k (numel p.shape) l s (ptrElem_eq _ pe attr he) hkn rfl hmn hpn
      (maskK_eq _ k hk) (padK_eq _ l hl) np1 np3 hon]
    split at h
    · next acc s1 hr => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · cases h

theorem symStore_sound (o : Oracle) (pv vv mv : SVal) (ds : List SVal) (s : HS) (rs : List SVal)
    (s' : HS) (h : symStore o pv vv mv ds s = some (rs, s')) :
    handle o (storeStep pv.den.tileD vv.den.tileD [mv.den] (ds.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symStore at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases hp : toSym pv with
  | none => simp [hp] at h
  | some p =>
  cases hv : toSym vv with
  | none => simp [hp, hv] at h
  | some v =>
  cases hm : toSym mv with
  | none => simp [hp, hv, hm] at h
  | some m =>
  cases he : ptrElem p.elem with
  | none => simp [hp, hv, hm, he] at h
  | some pa =>
  obtain ⟨pe, attr⟩ := pa
  cases hk : maskK m.f with
  | none => simp [hp, hv, hm, he, hk] at h
  | some k =>
  simp only [hp, hv, hm, he, hk, Option.bind_some] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hkn, hmn⟩, hvn⟩, np1⟩, npv⟩, hds⟩ := hc
    rw [toSym_den pv p hp, toSym_den vv v hv, toSym_den mv m hm]
    rw [show (Val.tile p.den).tileD = p.den from rfl, show (Val.tile v.den).tileD = v.den from rfl]
    rw [storeStep_sym o p v m _ pe attr k (numel p.shape) s (ptrElem_eq _ pe attr he) hkn rfl hvn hmn
      (maskK_eq _ k hk) np1 npv]
    split at h
    · next u s1 hr => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · cases h

/-- **Soundness of the symbolic memory step.** -/
theorem symMem_sound (o : Oracle) (op : Op) (args rs : List SVal) (s s' : HS)
    (h : symMem o op args s = some (rs, s')) :
    handle o (memStep fmZ op (args.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symMem at h
  simp only at h
  split at h
  · next r hr =>
    simp only [Option.some.injEq] at h; subst h
    split at hr
    · next hw =>
      split at hr
      · next sh d pv mv padv ds hsh hsg =>
        split at hr
        · next hd =>
          subst hd
          rw [memStep_load fmZ op _ hsh hw, hsg]
          simp only [List.map_cons]
          rw [show ds.length = (ds.map SVal.den).length by simp, splitSegs_1113]
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
          exact symLoad_sound o _ pv mv padv ds s rs s' hr
        · cases hr
      · next sh d pv vv mv ds hsh hsg =>
        split at hr
        · next hd =>
          subst hd
          rw [memStep_store fmZ op _ hsh hw, hsg]
          simp only [List.map_cons]
          rw [show ds.length = (ds.map SVal.den).length by simp, splitSegs_1113]
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
          exact symStore_sound o pv vv mv ds s rs s' hr
        · cases hr
      · cases hr
    · cases hr
  · split at h
    · split at h
      · next rs' s1 hm =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [hm, List.map_map]
        congr 2
        clear hm
        induction rs' with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, Function.comp, SVal.den]; rw [← ih]
      · cases h
    · cases h

theorem denE_bindLS : ∀ (vs : List SVal) (E : List (Nat × SVal)) (res : Nat),
    denE (bindLS E res vs) = bindL (denE E) res (vs.map SVal.den)
  | [], E, res => rfl
  | v :: vs, E, res => by
    simp only [bindLS, bindL, List.map_cons]
    rw [denE_bindLS vs ((res, v) :: E) (res + 1)]; rfl

theorem args_den (b : AEnv) (E : List (Nat × SVal)) (args : List Nat) :
    (args.map (lookS b E)).map SVal.den = args.map (envOf b (denE E)).get := by
  simp only [List.map_map]
  congr 1; funext x
  exact lookS_den b E x

/-- **Soundness of the symbolic run**: it computes `pre` under `fmZ`, with the environment's
denotation and the same concrete state. -/
theorem symPre_sound (o : Oracle) (cx : Ctx) (b : AEnv) :
    ∀ (k : Nat) (t : STree) (E : List (Nat × SVal)) (s : HS) (E' : List (Nat × SVal)) (s' : HS),
      symPre o cx b k t E s = some (E', s') →
      handle o (pre fmZ cx b k t (denE E)) s = (.ok (denE E'), s')
  | 0, t, E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | k + 1, .bid g res t, E, s, E', s', h => by
    simp only [symPre] at h
    simp only [pre]
    have := symPre_sound o cx b k t _ s E' s' h
    rw [denE_bindLS] at this
    rw [show ((bidVals cx g).map SVal.conc).map SVal.den = bidVals cx g by
      simp only [List.map_map]; exact List.map_id' _] at this
    exact this
  | k + 1, .pure sg args res n t, E, s, E', s', h => by
    simp only [symPre] at h
    simp only [pre]
    split at h
    · next rs hp =>
      have hs := symPureZ_sound sg.toOp _ rs hp
      rw [args_den] at hs
      rw [hs]
      simp only
      split at h
      · next hl =>
        rw [if_pos (by simpa using hl)]
        have := symPre_sound o cx b k t _ s E' s' h
        rwa [denE_bindLS] at this
      · cases h
    · cases h
  | k + 1, .mem sg args res n t, E, s, E', s', h => by
    simp only [symPre] at h
    simp only [pre]
    split at h
    · next rs s1 hm =>
      have hs := symMem_sound o sg.toOp _ rs s s1 hm
      rw [args_den] at hs
      rw [handle_bind, hs]
      simp only
      split at h
      · next hl =>
        rw [if_pos (by simpa using hl)]
        have := symPre_sound o cx b k t _ s1 E' s' h
        rwa [denE_bindLS] at this
      · cases h
    · cases h
  | k + 1, .mov srcs res t, E, s, E', s', h => by
    simp only [symPre] at h
    simp only [pre]
    have := symPre_sound o cx b k t _ s E' s' h
    rw [denE_bindLS, args_den] at this
    exact this
  | _ + 1, .done _ _, E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ + 1, .ite _ _ _, E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ + 1, .loop .., E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ + 1, .wloop .., E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ + 1, .red .., E, s, E', s', h => by
    simp only [symPre, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-! ### The symbolic witness check -/

/-- The number of leading straight-line nodes of a tree. -/
def nStraight : STree → Nat
  | .bid _ _ t | .pure _ _ _ _ t | .mem _ _ _ _ t | .mov _ _ t => nStraight t + 1
  | _ => 0

/-- The non-vacuity witness by the symbolic run: a one-block launch whose kernel body is
straight-line code ending in `return`, run symbolically under `fmZ`, with a race-free trace. -/
def symCheck (P : Op) (L : Launch) : Bool :=
  match elabKernel P with
  | some K =>
    if L.grid = 1 then
      match symPre Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          (nStraight K.body) K.body [] { L.initState with blk := 0 } with
      | some (_, s) =>
        match dropS (nStraight K.body) K.body with
        | .done c _ => (match c with | .ret | .next => raceFreeFast s.trace.toList | _ => false)
        | _ => false
      | none => false
    else false
  | none => false

/-- **Soundness of the symbolic witness check**: the canonical run of `P` on `L` under `fmZ`
succeeds with a race-free trace. -/
theorem symCheck_sound (P : Op) (L : Launch) (h : symCheck P L = true) :
    (match handle Oracle.canonical (program fmZ P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true := by
  unfold symCheck at h
  split at h
  · next K hK =>
    split at h
    · next hg =>
      split at h
      · next E' s' hs =>
        apply run_of_exec fmZ P L K hK hg
        have hx := exec_split Oracle.canonical fmZ { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          (nStraight K.body) K.body [] { L.initState with blk := 0 }
        have hp := symPre_sound Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          (nStraight K.body) K.body [] { L.initState with blk := 0 } E' s' hs
        rw [show denE [] = [] from rfl] at hp
        rw [show envOf (bindN (fun _ => default) 0 (paramVals K L)) [] = bindN (fun _ => default) 0 (paramVals K L)
          from rfl] at hx
        rw [hx, hp]
        simp only
        split at h
        · next c as hd =>
          rw [hd]
          simp only [exec, pure, handle]
          exact h
        · cases h
      · cases h
    · cases h
  · cases h

end TIV.Meta
