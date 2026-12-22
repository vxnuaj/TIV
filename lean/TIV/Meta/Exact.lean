import TIV.Meta.AttnRef

/-! # The exact-arithmetic layer (A.4)

A float model is *exact* when, read through a map `φ` from bit patterns to an abstract field
extended with `-∞` (`Option F`, with `none` as `-∞`), each float operation is the field operation:
`addf` adds, `mulf` multiplies, `fma` multiplies and adds, `exp2` exponentiates (`exp2 (-∞) = 0`),
`maxf` takes a maximum (`-∞` is its unit), the f32/f16 conversions are the identity, and `mma` is
the matrix product plus the accumulator. Real floats are not exact; an exact model is the
mathematics the kernel is meant to compute.

`ExField` is an abstract field with base-2 exponentiation; nothing about the reals is assumed
beyond the listed laws (no Mathlib). -/

namespace TIV.Meta.Par

open TIV.Sem

/-- A commutative field-like structure with base-2 exponentiation and a maximum. -/
structure ExField where
  F : Type
  zero : F
  add : F → F → F
  mul : F → F → F
  neg : F → F
  div : F → F → F
  exp2 : F → F
  max : F → F → F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  exp2_add : ∀ a b, exp2 (add a b) = mul (exp2 a) (exp2 b)
  exp2_ne : ∀ a, exp2 a ≠ zero
  div_mul_cancel : ∀ a b c, c ≠ zero → div (mul a c) (mul b c) = div a b
  max_comm : ∀ a b, max a b = max b a
  max_assoc : ∀ a b c, max (max a b) c = max a (max b c)

namespace ExField
variable (X : ExField)

/-- The extended operations (`none` is `-∞`). -/
def oadd : Option X.F → Option X.F → Option X.F
  | some a, some b => some (X.add a b)
  | _, _ => none
def omul : Option X.F → Option X.F → Option X.F
  | some a, some b => some (X.mul a b)
  | _, _ => none
def oneg : Option X.F → Option X.F
  | some a => some (X.neg a)
  | none => none
def odiv : Option X.F → Option X.F → Option X.F
  | some a, some b => some (X.div a b)
  | _, _ => none
def oexp2 : Option X.F → Option X.F
  | some a => some (X.exp2 a)
  | none => some X.zero
def omax : Option X.F → Option X.F → Option X.F
  | none, y => y
  | x, none => x
  | some a, some b => some (X.max a b)

/-- `Σ_{k ∈ l} f k`, left to right from zero. -/
def sum (l : List Nat) (f : Nat → X.F) : X.F := l.foldl (fun a k => X.add a (f k)) X.zero

variable {X}

theorem add_zero (a : X.F) : X.add a X.zero = a := by rw [X.add_comm]; exact X.zero_add a

theorem mul_zero (a : X.F) : X.mul a X.zero = X.zero := by rw [X.mul_comm]; exact X.zero_mul a

theorem foldl_add_start (l : List Nat) (f : Nat → X.F) (a : X.F) :
    l.foldl (fun b k => X.add b (f k)) a = X.add a (l.foldl (fun b k => X.add b (f k)) X.zero) := by
  induction l generalizing a with
  | nil => simp [add_zero]
  | cons k l ih =>
    simp only [List.foldl_cons]
    rw [ih (X.add a (f k)), ih (X.add X.zero (f k)), X.zero_add, X.add_assoc]

theorem sum_cons (k : Nat) (l : List Nat) (f : Nat → X.F) : X.sum (k :: l) f = X.add (f k) (X.sum l f) := by
  unfold sum; simp only [List.foldl_cons, X.zero_add]; exact foldl_add_start l f (f k)

theorem sum_nil (f : Nat → X.F) : X.sum [] f = X.zero := rfl

theorem sum_append (l1 l2 : List Nat) (f : Nat → X.F) : X.sum (l1 ++ l2) f = X.add (X.sum l1 f) (X.sum l2 f) := by
  unfold sum; rw [List.foldl_append]; exact foldl_add_start l2 f _

theorem sum_congr {l : List Nat} {f g : Nat → X.F} (h : ∀ k ∈ l, f k = g k) : X.sum l f = X.sum l g := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [sum_cons, sum_cons, h k (List.mem_cons_self ..), ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- A sum does not depend on the order of its terms. -/
theorem sum_perm {l1 l2 : List Nat} (h : l1.Perm l2) (f : Nat → X.F) : X.sum l1 f = X.sum l2 f := by
  induction h with
  | nil => rfl
  | cons k _ ih => rw [sum_cons, sum_cons, ih]
  | swap a b l =>
    rw [sum_cons, sum_cons, sum_cons, sum_cons, ← X.add_assoc, ← X.add_assoc, X.add_comm (f b)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sum_mul (l : List Nat) (f : Nat → X.F) (w : X.F) :
    X.mul (X.sum l f) w = X.sum l fun k => X.mul (f k) w := by
  induction l with
  | nil => exact X.zero_mul w
  | cons k l ih => rw [sum_cons, sum_cons, X.add_mul, ih]

theorem sum_zero (l : List Nat) : X.sum l (fun _ => X.zero) = X.zero := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [sum_cons, ih, X.zero_add]

/-- Terms past `r` that are zero drop out. -/
theorem sum_range_if (n r : Nat) (hr : r < n) (f : Nat → X.F) :
    X.sum (List.range n) (fun s => if s ≤ r then f s else X.zero) = X.sum (List.range (r + 1)) f := by
  have e : List.range n = List.range (r + 1) ++ (List.range (n - (r + 1))).map (r + 1 + ·) := by
    rw [show n = (r + 1) + (n - (r + 1)) by omega, List.range_add]; simp
  rw [e, sum_append]
  have h1 : X.sum (List.range (r + 1)) (fun s => if s ≤ r then f s else X.zero) = X.sum (List.range (r + 1)) f :=
    sum_congr fun k hk => by rw [if_pos (by have := List.mem_range.mp hk; omega)]
  have h2 : X.sum ((List.range (n - (r + 1))).map (r + 1 + ·)) (fun s => if s ≤ r then f s else X.zero) = X.zero := by
    rw [sum_congr (g := fun _ => X.zero) fun k hk => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; rw [if_neg (by omega)], sum_zero]
  rw [h1, h2, add_zero]

/-- The extended sum of finite terms is finite. -/
theorem ofold_some (l : List Nat) (g : Nat → X.F) (a : X.F) :
    l.foldl (fun acc k => X.oadd acc (some (g k))) (some a) = some (l.foldl (fun b k => X.add b (g k)) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons, oadd]; exact ih _

/-- A maximum fold from `-∞` with a finite term is finite. -/
theorem omax_fold_some (l : List (Option X.F)) (a : Option X.F) (h : a.isSome ∨ ∃ x ∈ l, x.isSome) :
    (l.foldl X.omax a).isSome := by
  induction l generalizing a with
  | nil => simpa using h
  | cons x l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hys⟩
    · left; cases a <;> cases x <;> simp_all [omax]
    · rcases List.mem_cons.mp hy with rfl | hy
      · left; cases a <;> cases y <;> simp_all [omax]
      · right; exact ⟨y, hy, hys⟩

theorem omax_comm (a b : Option X.F) : X.omax a b = X.omax b a := by
  cases a <;> cases b <;> simp [omax, X.max_comm]

theorem omax_assoc (a b c : Option X.F) : X.omax (X.omax a b) c = X.omax a (X.omax b c) := by
  cases a <;> cases b <;> cases c <;> simp [omax, X.max_assoc]

/-- A left fold of a right-commutative step does not depend on the order. -/
theorem foldl_perm {α β : Type} (f : β → α → β) (hf : ∀ b x y, f (f b x) y = f (f b y) x) {l1 l2 : List α}
    (h : l1.Perm l2) (b : β) : l1.foldl f b = l2.foldl f b := by
  induction h generalizing b with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y l => simp only [List.foldl_cons]; rw [hf]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem omax_fold_perm {l1 l2 : List (Option X.F)} (h : l1.Perm l2) (a : Option X.F) :
    l1.foldl X.omax a = l2.foldl X.omax a :=
  foldl_perm _ (fun b x y => by rw [omax_assoc, omax_comm x, ← omax_assoc]) h a

end ExField

abbrev f16E : ElemTy := TIV.Meta.Attn.ef16
abbrev f32E : ElemTy := TIV.Meta.Attn.ef32

/-- An exact reading of a float model on the operations attention uses. -/
structure ExactM (fm : FloatModel) (X : ExField) where
  φ : Nat → Option X.F
  addf : ∀ a b, φ (fm.arith "addf" f32E [a, b]) = X.oadd (φ a) (φ b)
  mulf : ∀ a b, φ (fm.arith "mulf" f32E [a, b]) = X.omul (φ a) (φ b)
  fma : ∀ a b c, φ (fm.arith "fma" f32E [a, b, c]) = X.oadd (X.omul (φ a) (φ b)) (φ c)
  negf : ∀ a, φ (fm.arith "negf" f32E [a]) = X.oneg (φ a)
  subf : ∀ a b, φ (fm.arith "subf" f32E [a, b]) = X.oadd (φ a) (X.oneg (φ b))
  divf : ∀ a b, φ (fm.arith "divf+#cuda_tile.rounding<approx>+ftz" f32E [a, b]) = X.odiv (φ a) (φ b)
  exp2 : ∀ a, φ (fm.arith "exp2+ftz" f32E [a]) = X.oexp2 (φ a)
  maxf : ∀ a b, φ (fm.arith "maxf" f32E [a, b]) = X.omax (φ a) (φ b)
  to16 : ∀ a, φ (fm.conv f32E f16E a) = φ a
  to32 : ∀ a, φ (fm.conv f16E f32E a) = φ a
  mma : ∀ (A B C : Array Nat), A.size = 4096 → B.size = 4096 → C.size = 4096 → ∀ j, j < 4096 →
    φ ((fm.mma f16E f32E 64 64 64 A B C)[j]!) =
      X.oadd ((List.range 64).foldl (fun acc k => X.oadd acc (X.omul (φ A[(j / 64) * 64 + k]!) (φ B[k * 64 + j % 64]!)))
        (some X.zero)) (φ C[j]!)
  zero : φ 0 = some X.zero
  ninf : φ 0xFF800000 = none

end TIV.Meta.Par

/-! ### Attention under an exact model -/

namespace TIV.Meta.Attn

open TIV.Sem TIV.Meta.Par

theorem f2_at {α β : Type} [Inhabited α] [Inhabited β] {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : F2 R xs ys) : xs.length = ys.length ∧ ∀ i, i < xs.length → R xs[i]! ys[i]! := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨by simp [ih.1], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih.2 i (by simpa using hi)

theorem arr_get {A : Array Nat} {i : Nat} : A[i]! = A.toList[i]! := by
  by_cases hi : i < A.size
  · rw [getElem!_pos A i hi, getElem!_pos A.toList i (by simpa using hi)]; simp
  · rw [getElem!_neg A i hi, getElem!_neg A.toList i (by simpa using hi)]

theorem map_range_get {f : Nat → Ex} {n i : Nat} (hi : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp

theorem D_len : D.length = 4226 := by simp [D]

theorem D_get_1 {r : Nat} (hr : r < 64) : D.getD (1 + r) default = mE r := by
  simp only [D, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega), List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega),
    List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega), List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega)]
  simp [List.getElem?_range (show r < 64 by omega), Nat.add_sub_cancel_left]

theorem D_get_p {i : Nat} (hi : i < 4096) : D.getD (65 + i) default = pE (i / 64) (i % 64) := by
  simp only [D, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega), List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega)]
  have : 65 + i - ([Ex.mmd ef16 ef32 64 64 64 sA sB sC] ++ List.map mE (List.range 64)).length = i := by simp <;> omega
  rw [this]; simp [List.getElem?_range hi]

theorem D_get_l {r : Nat} (hr : r < 64) : D.getD (4161 + r) default = lE r := by
  simp only [D, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega), List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega)]
  have : 4161 + r - ([Ex.mmd ef16 ef32 64 64 64 sA sB sC] ++ List.map mE (List.range 64) ++
      List.map (fun q => pE (q / 64) (q % 64)) (List.range 4096)).length = r := by simp <;> omega
  rw [this]; simp [List.getElem?_range hr]

theorem D_get_pv : D.getD 4225 default = .mmd ef16 ef32 64 64 64 pA pB pC := by
  simp only [D, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega)]
  simp

theorem D_get_0 : D.getD 0 default = .mmd ef16 ef32 64 64 64 sA sB sC := rfl

theorem ev_inp {fm : FloatModel} {c : Nat → Nat → Nat} {D : List Ex} {j i y : Nat} (h : Ev fm c D (.inp j i) y) :
    y = c j i := by cases h; rfl

theorem ev_lit {fm : FloatModel} {c : Nat → Nat → Nat} {D : List Ex} {b y : Nat} (h : Ev fm c D (.lit b) y) :
    y = b := by cases h; rfl

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} {l : List α} (h : ∀ b, ∀ x ∈ l, f b x = g b x) (b : β) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h b x (List.mem_cons_self ..)]
    exact ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy)) _

variable {fm : FloatModel} {X : ExField} (E : ExactM fm X) {c : Nat → Nat → Nat}

/-- The exact value of input element `(j, i)`. -/
def qv (j i : Nat) : X.F := (E.φ (c j i)).getD X.zero

/-- The exact score `S[r][s] = Σ_k Q[r][k] K[s][k]`. -/
def Sv (r s : Nat) : X.F := X.sum (List.range 64) fun k => X.mul (qv E (c := c) 0 (r * 64 + k)) (qv E (c := c) 1 (s * 64 + k))

variable (hin : ∀ j i, j < 3 → (E.φ (c j i)).isSome)
include hin

theorem phi_in {j i : Nat} (hj : j < 3) : E.φ (c j i) = some (qv E (c := c) j i) := by
  have := hin j i hj
  unfold qv
  cases h : E.φ (c j i) with
  | none => rw [h] at this; cases this
  | some x => rfl

omit hin in
theorem phi_foldR (n : String) (g : Option X.F → Option X.F → Option X.F)
    (hg : ∀ a b, E.φ (fm.arith n f32E [a, b]) = g (E.φ a) (E.φ b)) (init : Nat) (ys σ : List Nat) :
    E.φ (foldR fm n f32E init ys σ) = (σ.map fun k => E.φ (ys.getD k 0)).foldl g (E.φ init) := by
  unfold foldR
  rw [show (σ.map fun k => E.φ (ys.getD k 0)) = (σ.map fun k => ys.getD k 0).map E.φ by simp]
  generalize σ.map (fun k => ys.getD k 0) = l
  induction l generalizing init with
  | nil => rfl
  | cons y l ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, hg]

/-- A lane of the scores. -/
theorem S_lane {j y : Nat} (hj : j < 4096) (h : Ev fm c D (.mo 0 j) y) :
    E.φ y = some (Sv E (c := c) (j / 64) (j % 64)) := by
  cases h with
  | mo hDd hA hB hC =>
    rename_i A2 B2 C2
    rw [D_get_0] at hDd
    simp only [Ex.mmd.injEq] at hDd
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDd
    obtain ⟨lA, hA⟩ := f2_at hA
    obtain ⟨lB, hB⟩ := f2_at hB
    obtain ⟨lC, hC⟩ := f2_at hC
    simp only [sA, sB, sC, List.length_map, List.length_range, Array.length_toList] at lA lB lC
    rw [E.mma A2 B2 C2 lA.symm lB.symm lC.symm j hj]
    have tA : ∀ i, i < 4096 → E.φ A2[i]! = some (qv E (c := c) 0 i) := by
      intro i hi
      have := hA i (by simp [sA]; exact hi)
      simp only [sA] at this
      rw [map_range_get hi, ← arr_get] at this
      rw [ev_inp this]; exact phi_in E hin (by decide)
    have tB : ∀ i, i < 4096 → E.φ B2[i]! = some (qv E (c := c) 1 ((i % 64) * 64 + i / 64)) := by
      intro i hi
      have := hB i (by simp [sB]; exact hi)
      simp only [sB] at this
      rw [map_range_get hi, ← arr_get] at this
      rw [ev_inp this]; exact phi_in E hin (by decide)
    have tC : E.φ C2[j]! = some X.zero := by
      have := hC j (by simp [sC]; exact hj)
      simp only [sC] at this
      rw [map_range_get hj, ← arr_get] at this
      rw [ev_lit this]; exact E.zero
    rw [tC, foldl_congr_mem (g := fun acc k => X.oadd acc (some (X.mul (qv E (c := c) 0 ((j / 64) * 64 + k))
        (qv E (c := c) 1 ((j % 64) * 64 + k))))) (fun b k hk => by
      have hk' := List.mem_range.mp hk
      rw [tA _ (by omega), tB _ (by omega)]
      have e1 : (k * 64 + j % 64) % 64 = j % 64 := by omega
      have e2 : (k * 64 + j % 64) / 64 = k := by omega
      rw [e1, e2]; rfl), ExField.ofold_some]
    simp only [ExField.oadd, Sv, ExField.sum, ExField.add_zero]

omit hin in
/-- The exact masked score: finite on and below the diagonal, `-∞` above it. -/
def gs (r s : Nat) : Option X.F := if s ≤ r then some (Sv E (c := c) r s) else none

omit hin in
theorem getD_get {ys : List Nat} {k : Nat} : ys.getD k 0 = ys[k]! := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < ys.length
  · rw [List.getElem?_eq_getElem hk, getElem!_pos ys k hk]; rfl
  · rw [List.getElem?_eq_none (by omega), getElem!_neg ys k hk]; rfl

theorem sE_val {r s y : Nat} (hr : r < 64) (hs : s < 64) (h : Ev fm c D (sE r s) y) : E.φ y = gs E (c := c) r s := by
  unfold sE at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf with
      | cons h2 hf =>
        cases hf
        rw [E.addf, S_lane E hin (by omega) h1]
        have e1 : (r * 64 + s) / 64 = r := by omega
        have e2 : (r * 64 + s) % 64 = s := by omega
        rw [e1, e2]
        unfold maskE at h2
        rw [ev_lit h2]
        unfold gs
        by_cases hsr : s ≤ r
        · rw [if_pos hsr, if_pos hsr, E.zero]; simp [ExField.oadd, ExField.add_zero]
        · rw [if_neg hsr, if_neg hsr]; show X.oadd _ (E.φ 0xFF800000) = none; rw [E.ninf]; rfl

variable (sc lg : X.F) (hsc : E.φ SCALE = some sc) (hlg : E.φ LOG2E = some lg)

omit hin in
theorem QS_val {y : Nat} (hsc : E.φ SCALE = some sc) (hlg : E.φ LOG2E = some lg) (h : Ev fm c D QS y) :
    E.φ y = some (X.mul sc lg) := by
  unfold QS at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf with
      | cons h2 hf =>
        cases hf
        rw [E.mulf, ev_lit h1, ev_lit h2, hsc, hlg]; rfl

omit hin in
/-- The exact scaled row maximum (`-∞` folded with the masked scores, in any order). -/
def mv (r : Nat) : Option X.F :=
  X.omax none (X.omul (((List.range 64).map (gs E (c := c) r)).foldl X.omax none) (some (X.mul sc lg)))

include hsc hlg

theorem m_val {r y : Nat} (hr : r < 64) (h : Ev fm c D (mE r) y) : E.φ y = mv E (c := c) sc lg r := by
  unfold mE at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf with
      | cons h2 hf =>
        cases hf
        rw [E.maxf, ev_lit h1]
        show X.omax (E.φ 0xFF800000) _ = _
        rw [E.ninf]
        cases h2 with
        | ar hf =>
          cases hf with
          | cons h3 hf =>
            cases hf with
            | cons h4 hf =>
              cases hf
              rw [E.mulf, QS_val E sc lg hsc hlg h4]
              cases h3 with
              | sum hf hσ =>
                rename_i ys σ
                rw [phi_foldR E "maxf" X.omax E.maxf]
                obtain ⟨hl, hy⟩ := f2_at hf
                simp only [List.length_map, List.length_range] at hl hσ
                have hm : (σ.map fun k => E.φ (ys.getD k 0)) = σ.map (gs E (c := c) r) := by
                  apply List.map_congr_left
                  intro k hk
                  have hk' : k < 64 := List.mem_range.mp (hσ.mem_iff.mp hk)
                  rw [getD_get]
                  have := hy k (by simpa using hk')
                  rw [map_range_get hk'] at this
                  exact sE_val E hin hr hk' this
                show X.omax none (X.omul ((σ.map fun k => E.φ (ys.getD k 0)).foldl X.omax (E.φ 0xFF800000)) _) = _
                rw [hm, E.ninf, ExField.omax_fold_perm (hσ.map _)]
                rfl

theorem mv_some {r : Nat} (hr : r < 64) : ∃ μ, mv E (c := c) sc lg r = some μ := by
  have hs : (((List.range 64).map (gs E (c := c) r)).foldl X.omax none).isSome :=
    ExField.omax_fold_some _ _ (Or.inr ⟨gs E (c := c) r 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩,
      by simp [gs]⟩)
  unfold mv
  cases h : ((List.range 64).map (gs E (c := c) r)).foldl X.omax none with
  | none => rw [h] at hs; cases hs
  | some M => exact ⟨_, rfl⟩

omit hin hsc hlg in
/-- The exact unnormalized probability. -/
def pv (r s : Nat) : X.F :=
  if s ≤ r then X.exp2 (X.add (X.mul (Sv E (c := c) r s) (X.mul sc lg)) (X.neg ((mv E (c := c) sc lg r).getD X.zero)))
  else X.zero

theorem p_val {r s y : Nat} (hr : r < 64) (hs : s < 64) (h : Ev fm c D (pE r s) y) :
    E.φ y = some (pv E (c := c) sc lg r s) := by
  unfold pE at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf
      rw [E.exp2]
      cases h1 with
      | ar hf =>
        cases hf with
        | cons h2 hf =>
          cases hf with
          | cons h3 hf =>
            cases hf with
            | cons h4 hf =>
              cases hf
              rw [E.fma, sE_val E hin hr hs h2, QS_val E sc lg hsc hlg h3]
              cases h4 with
              | ar hf =>
                cases hf with
                | cons h5 hf =>
                  cases hf
                  rw [E.negf]
                  cases h5 with
                  | ref h6 =>
                    rw [D_get_1 hr] at h6
                    rw [m_val E hin sc lg hsc hlg hr h6]
                    obtain ⟨μ, hμ⟩ := mv_some E hin sc lg hsc hlg hr
                    unfold pv gs
                    rw [hμ]
                    by_cases hsr : s ≤ r
                    · rw [if_pos hsr, if_pos hsr]; rfl
                    · rw [if_neg hsr, if_neg hsr]; rfl

omit hsc hlg in
theorem alpha_val {r y : Nat} (h : Ev fm c D (alphaE r) y) : E.φ y = some X.zero := by
  unfold alphaE at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf
      rw [E.exp2]
      cases h1 with
      | ar hf =>
        cases hf with
        | cons h2 hf =>
          cases hf with
          | cons h3 hf =>
            cases hf
            rw [E.subf, ev_lit h2]
            show X.oexp2 (X.oadd (E.φ 0xFF800000) _) = _
            rw [E.ninf]; rfl

theorem l_val {r y : Nat} (hr : r < 64) (h : Ev fm c D (lE r) y) :
    E.φ y = some (X.sum (List.range 64) (pv E (c := c) sc lg r)) := by
  unfold lE at h
  cases h with
  | ar hf =>
    cases hf with
    | cons h1 hf =>
      cases hf with
      | cons h2 hf =>
        cases hf with
        | cons h3 hf =>
          cases hf
          rw [E.fma, ev_lit h1, E.zero, alpha_val E hin h2]
          cases h3 with
          | sum hf hσ =>
            rename_i ys σ
            rw [phi_foldR E "addf" X.oadd E.addf, E.zero]
            obtain ⟨hl, hy⟩ := f2_at hf
            simp only [List.length_map, List.length_range] at hl hσ
            have hm : (σ.map fun k => E.φ (ys.getD k 0)) = σ.map (fun k => some (pv E (c := c) sc lg r k)) := by
              apply List.map_congr_left
              intro k hk
              have hk' : k < 64 := List.mem_range.mp (hσ.mem_iff.mp hk)
              rw [getD_get]
              have := hy k (by simpa using hk')
              rw [map_range_get hk'] at this
              cases this with
              | ref h4 =>
                rw [show 65 + r * 64 + k = 65 + (r * 64 + k) by omega, D_get_p (by omega)] at h4
                have e1 : (r * 64 + k) / 64 = r := by omega
                have e2 : (r * 64 + k) % 64 = k := by omega
                rw [e1, e2] at h4
                exact p_val E hin sc lg hsc hlg hr hk' h4
            rw [hm, List.foldl_map, ExField.ofold_some]
            have hp : X.sum σ (pv E (c := c) sc lg r) = X.sum (List.range 64) (pv E (c := c) sc lg r) :=
              ExField.sum_perm hσ _
            unfold ExField.sum at hp
            rw [hp]
            simp only [ExField.oadd, ExField.omul, X.zero_mul, X.zero_add]
            rfl

/-- A lane of `acc = f16(P) V + 0 · alpha`. -/
theorem acc_lane {q y : Nat} (hq : q < 4096) (h : Ev fm c D (.mo 4225 q) y) :
    E.φ y = some (X.sum (List.range 64) fun k =>
      X.mul (pv E (c := c) sc lg (q / 64) k) (qv E (c := c) 2 (k * 64 + q % 64))) := by
  cases h with
  | mo hDd hA hB hC =>
    rename_i A2 B2 C2
    rw [D_get_pv] at hDd
    simp only [Ex.mmd.injEq] at hDd
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hDd
    obtain ⟨lA, hA⟩ := f2_at hA
    obtain ⟨lB, hB⟩ := f2_at hB
    obtain ⟨lC, hC⟩ := f2_at hC
    simp only [pA, pB, pC, List.length_map, List.length_range, Array.length_toList] at lA lB lC
    rw [E.mma A2 B2 C2 lA.symm lB.symm lC.symm q hq]
    have tA : ∀ i, i < 4096 → E.φ A2[i]! = some (pv E (c := c) sc lg (i / 64) (i % 64)) := by
      intro i hi
      have := hA i (by simp [pA]; exact hi)
      simp only [pA] at this
      rw [map_range_get hi] at this
      rw [arr_get]
      generalize A2.toList[i]! = v at this ⊢
      cases this with
      | cv h1 =>
        rw [E.to16]
        cases h1 with
        | ref h2 =>
          rw [D_get_p hi] at h2
          exact p_val E hin sc lg hsc hlg (by omega) (by omega) h2
    have tB : ∀ i, i < 4096 → E.φ B2[i]! = some (qv E (c := c) 2 i) := by
      intro i hi
      have := hB i (by simp [pB]; exact hi)
      simp only [pB] at this
      rw [map_range_get hi, ← arr_get] at this
      rw [ev_inp this]; exact phi_in E hin (by decide)
    have tC : E.φ C2[q]! = some X.zero := by
      have := hC q (by simp [pC]; exact hq)
      simp only [pC] at this
      rw [map_range_get hq] at this
      rw [arr_get]
      generalize C2.toList[q]! = v at this ⊢
      cases this with
      | ar hf =>
        cases hf with
        | cons h1 hf =>
          cases hf with
          | cons h2 hf =>
            cases hf
            rw [E.mulf, ev_lit h1, E.zero, alpha_val E hin h2]
            simp [ExField.omul, X.zero_mul]
    rw [tC, foldl_congr_mem (g := fun acc k => X.oadd acc (some (X.mul (pv E (c := c) sc lg (q / 64) k)
        (qv E (c := c) 2 (k * 64 + q % 64))))) (fun b k hk => by
      have hk' := List.mem_range.mp hk
      rw [tA _ (by omega), tB _ (by omega)]
      have e1 : ((q / 64) * 64 + k) / 64 = q / 64 := by omega
      have e2 : ((q / 64) * 64 + k) % 64 = k := by omega
      rw [e1, e2]; rfl), ExField.ofold_some]
    simp only [ExField.oadd, ExField.sum, ExField.add_zero]

/-- **Attention under exact arithmetic.** For an exact float model and finite inputs, output
element `(r, d)` of head 0 is causal softmax attention in base 2 with scale `qs = scale · log2 e`:
`O[r][d] = Σ_{s ≤ r} 2^(qs S[r][s]) V[s][d] / Σ_{s ≤ r} 2^(qs S[r][s])`, `S = Q Kᵀ`. The row
maximum the kernel subtracts cancels, and the masked terms vanish. -/
theorem attention_exact {q y : Nat} (hq : q < 4096) (h : Ev fm c D (oE q) y) :
    E.φ y = some (X.div
      (X.sum (List.range (q / 64 + 1)) fun s =>
        X.mul (X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg))) (qv E (c := c) 2 (s * 64 + q % 64)))
      (X.sum (List.range (q / 64 + 1)) fun s => X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg)))) := by
  have hr : q / 64 < 64 := by omega
  unfold oE at h
  cases h with
  | cv h1 =>
    rw [E.to16]
    cases h1 with
    | ar hf =>
      cases hf with
      | cons h2 hf =>
        cases hf with
        | cons h3 hf =>
          cases hf
          rw [E.divf, acc_lane E hin sc lg hsc hlg hq h2]
          cases h3 with
          | ref h4 =>
            rw [D_get_l hr] at h4
            rw [l_val E hin sc lg hsc hlg hr h4]
            obtain ⟨μ, hμ⟩ := mv_some E hin sc lg hsc hlg (r := q / 64) hr
            -- every probability is the exponential of the scaled score times 2^(-μ), or zero
            have hp : ∀ s, pv E (c := c) sc lg (q / 64) s = if s ≤ q / 64 then
                X.mul (X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg))) (X.exp2 (X.neg μ)) else X.zero := by
              intro s; unfold pv; rw [hμ]; simp only [Option.getD_some]
              split
              · rw [X.exp2_add]
              · rfl
            have num : X.sum (List.range 64) (fun k => X.mul (pv E (c := c) sc lg (q / 64) k) (qv E (c := c) 2 (k * 64 + q % 64))) =
                X.mul (X.sum (List.range (q / 64 + 1)) fun s =>
                  X.mul (X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg))) (qv E (c := c) 2 (s * 64 + q % 64)))
                  (X.exp2 (X.neg μ)) := by
              rw [ExField.sum_mul, ← ExField.sum_range_if 64 (q / 64) hr]
              apply ExField.sum_congr
              intro k _
              rw [hp]
              split
              · rw [X.mul_assoc, X.mul_comm (X.exp2 (X.neg μ)), ← X.mul_assoc]
              · exact X.zero_mul _
            have den : X.sum (List.range 64) (pv E (c := c) sc lg (q / 64)) =
                X.mul (X.sum (List.range (q / 64 + 1)) fun s => X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg)))
                  (X.exp2 (X.neg μ)) := by
              rw [ExField.sum_mul, ← ExField.sum_range_if 64 (q / 64) hr]
              apply ExField.sum_congr
              intro k _
              rw [hp]
            rw [num, den]
            simp only [ExField.odiv]
            rw [X.div_mul_cancel _ _ _ (X.exp2_ne _)]

/-- **Attention under exact arithmetic, on a whole memory:** a final memory that is a value of the
reference has O (allocation 3) equal to causal softmax attention on head 0. -/
theorem attention_mem_exact {m : List (List Nat)} (h : F2 (F2 (Ev fm c D)) REF m) {q : Nat} (hq : q < 4096) :
    E.φ ((m.getD 3 [])[q]!) = some (X.div
      (X.sum (List.range (q / 64 + 1)) fun s =>
        X.mul (X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg))) (qv E (c := c) 2 (s * 64 + q % 64)))
      (X.sum (List.range (q / 64 + 1)) fun s => X.exp2 (X.mul (Sv E (c := c) (q / 64) s) (X.mul sc lg)))) := by
  obtain ⟨hl, hm⟩ := f2_at h
  have h3 := hm 3 (by simp [REF])
  have hl4 : m.length = 4 := by rw [← hl]; simp [REF]
  have eg : m.getD 3 [] = m[3]! := by
    match m, hl4 with
    | [_, _, _, _], _ => rfl
  rw [eg]
  obtain ⟨_, hm3⟩ := f2_at h3
  have := hm3 q (by simp [REF]; omega)
  have e : (REF[3]!)[q]! = oE q := by
    simp only [REF, List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [map_range_get (by omega), if_pos hq]
  rw [e] at this
  exact attention_exact E hin sc lg hsc hlg hq this

end TIV.Meta.Attn
