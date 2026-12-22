/-
Parametricity. A kernel that only moves content-dependent values, passes them to the float
model, and stores them (never inspecting them: no addresses, conditions or integer arithmetic on
them) computes its final memory as a function of the initial contents and the float model. One run
under a *term* float model, on launch contents that are symbolic atoms, determines that function:
every real run (any float model, any contents, any oracle with canonical reads) ends in a memory
related to the term run's by `Den`.

Part 1 (this section): the encodings, the term float model and the denotation relation.
-/
import TIV.Meta.Spec

namespace TIV.Meta.Par

open TIV TIV.Sem TIV.Meta

/-! ### Encodings

Values below `LIT` are literals (every real bit pattern the semantics builds from constants and
padding is far below it). Encodings live above it:
* `atom j i` (allocation `j < 2^32`, element `i < 2^64`): the initial content of that element;
* `J`, junk: a value whose denotation is unknown (unspecified lanes, calls outside the table);
* `enc i j`: lane `j` of entry `i` of the term run's call table. Arguments of calls are values
  themselves, so float expressions of any depth stay small. -/

def LIT : Nat := 2 ^ 500

def atom (j i : Nat) : Nat := LIT + j * 2 ^ 200 + i
def J : Nat := 2 ^ 505

deriving instance Hashable for ElemTy

/-- An `mma` call: element types, shape and the three operand arrays. -/
structure MmaCall where
  ea : ElemTy
  ec : ElemTy
  m : Nat
  k : Nat
  n : Nat
  A : Array Nat
  B : Array Nat
  C : Array Nat
  deriving DecidableEq, Hashable

/-- A float-model call of the term run, on term values. -/
inductive Call where
  | arith (n : String) (e : ElemTy) (xs : List Nat)
  | conv (e1 e2 : ElemTy) (x : Nat)
  | mma (c : MmaCall)
  | ofInt (e : ElemTy) (i : Int)
  deriving DecidableEq, Hashable

/-- Lane `j` of entry `i` of the call table. -/
def enc (i j : Nat) : Nat := if i < 2 ^ 64 ∧ j < 2 ^ 64 then 2 ^ 600 + i * 2 ^ 64 + j else J

/-- The call table as a map from calls to their positions. -/
def look (τ : List Call) : Std.HashMap Call Nat := Std.HashMap.ofList τ.zipIdx

/-- The term model's elementwise call: the entry's lane when the call is in the table and no argument
is junk, else junk (so a chain with a junk link stays junk). -/
def tArith (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (xs : List Nat) : Nat :=
  if xs.contains J then J else match H[Call.arith n e xs]? with | some i => enc i 0 | none => J

/-- The term float model for a call table: a call in the table returns its entry's lanes, any other
call returns junk. -/
def termModel (sub : Bool) (τ : List Call) : FloatModel :=
  let H := look τ
  { arith := tArith H
    cmp := fun _ _ _ _ => false
    conv := fun e1 e2 x => if x == J then J else match H[Call.conv e1 e2 x]? with | some i => enc i 0 | none => J
    ofInt := fun e i => match H[Call.ofInt e i]? with | some k => enc k 0 | none => J
    toInt := fun _ _ => none
    strictUB := sub
    mma := fun ea ec m k n A B C => match H[Call.mma ⟨ea, ec, m, k, n, A, B, C⟩]? with
      | some i => (Array.range (m * n)).map (enc i)
      | none => Array.replicate (m * n) J
    mmaS := fun _ _ m _ n _ _ _ _ _ _ => Array.replicate (m * n) J }

/-- A reduction in the term run: the canonical left fold of one elementwise call. -/
def foldT (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (init : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a x => tArith H n e [a, x]) init

/-- A reduction in the real run: the left fold of the real call in the order `σ` (a permutation). -/
def foldR (fm : FloatModel) (n : String) (e : ElemTy) (init : Nat) (ys σ : List Nat) : Nat :=
  (σ.map fun k => ys.getD k 0).foldl (fun a y => fm.arith n e [a, y]) init

/-- Two lists related elementwise. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a b as bs} : R a b → F2 R as bs → F2 R (a :: as) (b :: bs)

/-- **Denotation.** `Den fm c τ x y`: the term value `x` denotes the real value `y`, for the real
float model `fm`, initial contents `c j i` (allocation `j`, element `i`) and call table `τ`. -/
inductive Den (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) : Nat → Nat → Prop
  | lit {n} : n < LIT → Den fm c τ n n
  | atom {j i} : j < 2 ^ 32 → i < 2 ^ 64 → Den fm c τ (atom j i) (c j i)
  | junk {y} : Den fm c τ J y
  | arith {i n e xs ys} : τ[i]? = some (.arith n e xs) → F2 (Den fm c τ) xs ys → Den fm c τ (enc i 0) (fm.arith n e ys)
  | conv {i e1 e2 x y} : τ[i]? = some (.conv e1 e2 x) → Den fm c τ x y → Den fm c τ (enc i 0) (fm.conv e1 e2 y)
  | mma {i j : Nat} {t : MmaCall} {A2 B2 C2 : Array Nat} : τ[i]? = some (.mma t) → j < t.m * t.n →
      F2 (Den fm c τ) t.A.toList A2.toList → F2 (Den fm c τ) t.B.toList B2.toList → F2 (Den fm c τ) t.C.toList C2.toList →
      Den fm c τ (enc i j) ((fm.mma t.ea t.ec t.m t.k t.n A2 B2 C2)[j]!)
  | ofInt {i e v} : τ[i]? = some (.ofInt e v) → Den fm c τ (enc i 0) (fm.ofInt e v)
  | fold {n e init xs ys σ} : init < LIT → F2 (Den fm c τ) xs ys → σ.Perm (List.range xs.length) →
      Den fm c τ (foldT (look τ) n e init xs) (foldR fm n e init ys σ)

/-! ### Separation of the encodings -/

theorem LIT_pos : 0 < LIT := by unfold LIT; exact Nat.two_pow_pos _

theorem atom_lt {j i : Nat} (hj : j < 2 ^ 32) (hi : i < 2 ^ 64) : atom j i < 2 ^ 501 := by
  unfold atom LIT; omega

theorem atom_ge (j i : Nat) : LIT ≤ atom j i := by unfold atom; omega

theorem LIT_le_J : LIT ≤ J := by
  unfold LIT J; exact Nat.pow_le_pow_right (by decide) (by decide)

theorem pow501_le_J : 2 ^ 501 ≤ J := by unfold J; exact Nat.pow_le_pow_right (by decide) (by decide)

theorem J_lt_600 : J < 2 ^ 600 := by unfold J; exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem LIT_lt_600 : LIT < 2 ^ 600 := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- `enc` is junk or at least `2 ^ 600`. -/
theorem enc_cases (i j : Nat) : enc i j = J ∨ 2 ^ 600 ≤ enc i j := by
  unfold enc; split
  · exact Or.inr (by omega)
  · exact Or.inl rfl

theorem enc_eq {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : enc i j = 2 ^ 600 + i * 2 ^ 64 + j := by
  unfold enc; exact if_pos ⟨hi, hj⟩

theorem enc_ne_J {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : enc i j ≠ J := by
  rw [enc_eq hi hj]; have := J_lt_600; omega

theorem enc_inj {i j i' j' : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : enc i j = enc i' j') : i = i' ∧ j = j' := by
  rw [enc_eq hi hj] at h
  unfold enc at h
  split at h
  · rename_i h'
    obtain ⟨hi', hj'⟩ := h'
    have e : 2 ^ 64 * i + j = 2 ^ 64 * i' + j' := by simp only [Nat.mul_comm] at h ⊢; omega
    have hm := congrArg (· % 2 ^ 64) e
    have hd := congrArg (· / 2 ^ 64) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at hm
    simp only [Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at hd
    exact ⟨by omega, hm⟩
  · have := J_lt_600; omega

theorem atom_inj {j i j' i' : Nat} (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64) (h : atom j i = atom j' i') :
    j = j' ∧ i = i' := by
  unfold atom at h
  have k : 2 ^ 64 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by decide)
  have e : 2 ^ 200 * j + i = 2 ^ 200 * j' + i' := by simp only [Nat.mul_comm] at h ⊢; omega
  have hm := congrArg (· % 2 ^ 200) e
  have hd := congrArg (· / 2 ^ 200) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show i < 2 ^ 200 by omega), Nat.mod_eq_of_lt (show i' < 2 ^ 200 by omega)] at hm
  simp only [Nat.mul_add_div (Nat.two_pow_pos 200), Nat.div_eq_of_lt (show i < 2 ^ 200 by omega),
    Nat.div_eq_of_lt (show i' < 2 ^ 200 by omega)] at hd
  exact ⟨by omega, hm⟩

/-! ### The call table -/

theorem look_sound {τ : List Call} {k : Call} {i : Nat} (h : (look τ)[k]? = some i) : τ[i]? = some k := by
  unfold look at h
  rw [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list, Std.HashMap.getElem?_empty,
    Option.or_none] at h
  rw [List.findSomeRev?_eq_findSome?_reverse] at h
  obtain ⟨⟨a, b⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only at hf
  split at hf
  · rename_i hab
    simp only [Option.some.injEq] at hf
    subst hf
    have hab' : a = k := by simpa using hab
    subst hab'
    exact List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp hm)
  · cases hf

theorem foldT_nil (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (init : Nat) : foldT H n e init [] = init := rfl

theorem foldT_concat (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (init : Nat) (pre : List Nat) (x : Nat) :
    foldT H n e init (pre ++ [x]) = tArith H n e [foldT H n e init pre, x] := by
  simp [foldT, List.foldl_append]

theorem tArith_cases (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (xs : List Nat) :
    tArith H n e xs = J ∨ ∃ i, H[Call.arith n e xs]? = some i ∧ tArith H n e xs = enc i 0 ∧ xs.contains J = false := by
  unfold tArith
  split
  · exact Or.inl rfl
  · rename_i hJ
    split
    · next i hk => exact Or.inr ⟨i, hk, rfl, by simpa using hJ⟩
    · exact Or.inl rfl

/-- A term fold is its start value (no elements), junk, or the lane of the table entry of its last step. -/
theorem foldT_cases (H : Std.HashMap Call Nat) (n : String) (e : ElemTy) (init : Nat) (xs : List Nat) :
    (xs = [] ∧ foldT H n e init xs = init) ∨ foldT H n e init xs = J ∨
      ∃ i pre x, xs = pre ++ [x] ∧ H[Call.arith n e [foldT H n e init pre, x]]? = some i ∧ foldT H n e init xs = enc i 0 := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨pre, x, hx⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.concat_eq_append] at hx
    subst hx
    rw [foldT_concat]
    rcases tArith_cases H n e [foldT H n e init pre, x] with h | ⟨i, hk, he, _⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, pre, x, rfl, hk, he⟩)

theorem enc_lt_64 {i j : Nat} (h : enc i j ≠ J) : i < 2 ^ 64 ∧ j < 2 ^ 64 := by
  unfold enc at h; split at h
  · assumption
  · exact absurd rfl h

theorem foldR_nil (fm : FloatModel) (n : String) (e : ElemTy) (init : Nat) (ys : List Nat) :
    foldR fm n e init ys [] = init := rfl

theorem perm_range_zero {σ : List Nat} (h : σ.Perm (List.range 0)) : σ = [] := by
  simpa using h.length_eq

variable {fm : FloatModel} {c : Nat → Nat → Nat} {τ : List Call}

theorem f2_nil_left {ys : List Nat} (h : F2 (Den fm c τ) [] ys) : ys = [] := by cases h; rfl

/-- A literal denotes itself. -/
theorem den_lit_inv {x y : Nat} (h : Den fm c τ x y) (hx : x < LIT) : y = x := by
  have big : ∀ i j, LIT ≤ enc i j := fun i j => by
    rcases enc_cases i j with h | h
    · rw [h]; exact LIT_le_J
    · have := LIT_lt_600; omega
  cases h with
  | lit _ => rfl
  | @atom j i _ _ => have := atom_ge j i; omega
  | junk => have := LIT_le_J; omega
  | @arith i _ _ _ _ _ _ => have := big i 0; omega
  | @conv i _ _ _ _ _ _ => have := big i 0; omega
  | @mma i j _ _ _ _ _ _ _ _ _ => have := big i j; omega
  | @ofInt i _ _ _ => have := big i 0; omega
  | @fold n e init xs ys σ hi hf hσ =>
    rcases foldT_cases (look τ) n e init xs with ⟨rfl, he⟩ | he | ⟨i, pre, x', rfl, _, he⟩
    · rw [he]; rw [f2_nil_left hf] at *; rw [perm_range_zero hσ]; rfl
    · rw [he] at hx; have := LIT_le_J; omega
    · rw [he] at hx; have := big i 0; omega

/-- An atom denotes the initial content it names. -/
theorem den_atom_inv {j i y : Nat} (h : Den fm c τ (atom j i) y) (hj : j < 2 ^ 32) (hi : i < 2 ^ 64) : y = c j i := by
  generalize hx : atom j i = x at h
  have hlt := atom_lt hj hi
  have big : ∀ a b, 2 ^ 501 ≤ enc a b := fun a b => by
    rcases enc_cases a b with h | h
    · rw [h]; exact pow501_le_J
    · have : (2 : Nat) ^ 501 < 2 ^ 600 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
  cases h with
  | lit h' => have := atom_ge j i; omega
  | @atom j' i' _ hi' => obtain ⟨rfl, rfl⟩ := atom_inj hi hi' hx; rfl
  | junk => have := pow501_le_J; omega
  | @arith a _ _ _ _ _ _ => have := big a 0; omega
  | @conv a _ _ _ _ _ _ => have := big a 0; omega
  | @mma a b _ _ _ _ _ _ _ _ _ => have := big a b; omega
  | @ofInt a _ _ _ => have := big a 0; omega
  | @fold n e init xs ys σ hi hf hσ =>
    rcases foldT_cases (look τ) n e init xs with ⟨rfl, he⟩ | he | ⟨i', pre, x', rfl, _, he⟩
    · rw [he] at hx; have := atom_ge j i; omega
    · rw [he] at hx; have := pow501_le_J; omega
    · rw [he] at hx; have := big i' 0; omega

/-- What a table lane denotes, by the kind of its entry. -/
theorem den_enc_inv {i j y : Nat} (h : Den fm c τ (enc i j) y) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (∃ n e xs ys, τ[i]? = some (.arith n e xs) ∧ j = 0 ∧ F2 (Den fm c τ) xs ys ∧ y = fm.arith n e ys) ∨
    (∃ e1 e2 x y', τ[i]? = some (.conv e1 e2 x) ∧ j = 0 ∧ Den fm c τ x y' ∧ y = fm.conv e1 e2 y') ∨
    (∃ t A2 B2 C2, τ[i]? = some (.mma t) ∧ F2 (Den fm c τ) t.A.toList A2.toList ∧ F2 (Den fm c τ) t.B.toList B2.toList ∧
      F2 (Den fm c τ) t.C.toList C2.toList ∧ y = (fm.mma t.ea t.ec t.m t.k t.n A2 B2 C2)[j]!) ∨
    (∃ n e init pre x ys σ, τ[i]? = some (.arith n e [foldT (look τ) n e init pre, x]) ∧ j = 0 ∧ init < LIT ∧
      enc i j = foldT (look τ) n e init (pre ++ [x]) ∧
      F2 (Den fm c τ) (pre ++ [x]) ys ∧ σ.Perm (List.range (pre ++ [x]).length) ∧ y = foldR fm n e init ys σ) ∨
    (∃ e v, τ[i]? = some (.ofInt e v) ∧ j = 0 ∧ y = fm.ofInt e v) := by
  have hge := enc_eq hi hj
  generalize hx : enc i j = x at h
  cases h with
  | lit h' => have := LIT_lt_600; omega
  | atom hj' hi' => have := atom_lt hj' hi'; have : (2 : Nat) ^ 501 < 2 ^ 600 := Nat.pow_lt_pow_right (by decide) (by decide)
                    omega
  | junk => exact absurd hx (enc_ne_J hi hj)
  | @arith i' n e xs ys hτ hf =>
    obtain ⟨rfl, rfl⟩ := enc_inj hi hj hx
    exact Or.inl ⟨n, e, xs, ys, hτ, rfl, hf, rfl⟩
  | @conv i' e1 e2 x' y' hτ hd =>
    obtain ⟨rfl, rfl⟩ := enc_inj hi hj hx
    exact Or.inr (Or.inl ⟨e1, e2, x', y', hτ, rfl, hd, rfl⟩)
  | @mma i' j' t A2 B2 C2 hτ _ hA hB hC =>
    obtain ⟨rfl, rfl⟩ := enc_inj hi hj hx
    exact Or.inr (Or.inr (Or.inl ⟨t, A2, B2, C2, hτ, hA, hB, hC, rfl⟩))
  | @fold n e init xs ys σ hin hf hσ =>
    rcases foldT_cases (look τ) n e init xs with ⟨rfl, he⟩ | he | ⟨i', pre, x', rfl, hk, he⟩
    · rw [he] at hx; have := LIT_lt_600; omega
    · rw [he] at hx; exact absurd hx (enc_ne_J hi hj)
    · rw [he] at hx
      obtain ⟨rfl, rfl⟩ := enc_inj hi hj hx
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, e, init, pre, x', ys, σ, look_sound hk, rfl, hin, rfl, hf, hσ, rfl⟩)))
  | @ofInt i' e v hτ =>
    obtain ⟨rfl, rfl⟩ := enc_inj hi hj hx
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, v, hτ, rfl, rfl⟩)))

/-- An input atom is not a term fold. -/
theorem atom_not_fold {j k : Nat} (hj : j < 2 ^ 32) (hk : k < 2 ^ 64) (n : String) (e : ElemTy) (init : Nat) (pre : List Nat)
    (hin : init < LIT) : atom j k ≠ foldT (look τ) n e init pre := by
  have ha := atom_lt hj hk
  have hg := atom_ge j k
  intro h
  rcases foldT_cases (look τ) n e init pre with ⟨_, he⟩ | he | ⟨i, _, _, _, _, he⟩ <;> rw [he] at h
  · omega
  · have := pow501_le_J; omega
  · rcases enc_cases i 0 with h' | h'
    · rw [h'] at h; have := pow501_le_J; omega
    · have : (2 : Nat) ^ 501 < 2 ^ 600 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega

/-- An elementwise entry denotes the real call, when its first argument is not itself a reduction of
the same operation (`hnf`; for example, an input atom). -/
theorem den_arith_inv {i y : Nat} {n : String} {e : ElemTy} {xs : List Nat} (hτ : τ[i]? = some (.arith n e xs))
    (hi : i < 2 ^ 64) (hnf : ∀ init pre, init < LIT → xs.head? ≠ some (foldT (look τ) n e init pre))
    (h : Den fm c τ (enc i 0) y) : ∃ ys, F2 (Den fm c τ) xs ys ∧ y = fm.arith n e ys := by
  rcases den_enc_inv h hi (by decide) with ⟨n', e', xs', ys, h', _, hf, rfl⟩ | ⟨_, _, _, _, h', _⟩ |
      ⟨_, _, _, _, h', _⟩ | ⟨n', e', init, pre, x, ys, σ, h', _, hin, _⟩ |
      ⟨_, _, h', _⟩ <;>
    rw [hτ] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq, Call.conv.injEq, Call.mma.injEq] at h'
  · obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨ys, hf, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h'
    exact absurd rfl (hnf init pre hin)

theorem den_conv_inv {i x y : Nat} {e1 e2 : ElemTy} (hτ : τ[i]? = some (.conv e1 e2 x)) (hi : i < 2 ^ 64)
    (h : Den fm c τ (enc i 0) y) : ∃ y', Den fm c τ x y' ∧ y = fm.conv e1 e2 y' := by
  rcases den_enc_inv h hi (by decide) with ⟨_, _, _, _, h', _⟩ | ⟨e1', e2', x', y', h', _, hd, rfl⟩ | ⟨_, _, _, _, h', _⟩ |
      ⟨_, _, _, _, _, _, _, h', _⟩ |
      ⟨_, _, h', _⟩ <;>
    rw [hτ] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq, Call.conv.injEq, Call.mma.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact ⟨y', hd, rfl⟩

theorem den_mma_inv {i j y : Nat} {t : MmaCall} (hτ : τ[i]? = some (.mma t)) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : Den fm c τ (enc i j) y) :
    ∃ A2 B2 C2, F2 (Den fm c τ) t.A.toList A2.toList ∧ F2 (Den fm c τ) t.B.toList B2.toList ∧
      F2 (Den fm c τ) t.C.toList C2.toList ∧ y = (fm.mma t.ea t.ec t.m t.k t.n A2 B2 C2)[j]! := by
  rcases den_enc_inv h hi hj with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ | ⟨t', A2, B2, C2, h', hA, hB, hC, rfl⟩ |
      ⟨_, _, _, _, _, _, _, h', _⟩ |
      ⟨_, _, h', _⟩ <;>
    rw [hτ] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq, Call.conv.injEq, Call.mma.injEq] at h'
  subst h'
  exact ⟨A2, B2, C2, hA, hB, hC, rfl⟩

/-! ### Inverting reductions -/

theorem tArith_arg_ne_J {H : Std.HashMap Call Nat} {n : String} {e : ElemTy} {a x : Nat} (h : tArith H n e [a, x] ≠ J) :
    a ≠ J ∧ x ≠ J := by
  unfold tArith at h
  split at h
  · exact absurd rfl h
  · rename_i hJ
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, not_or] at hJ
    exact ⟨fun h' => hJ.1 h'.symm, fun h' => hJ.2 h'.symm⟩

theorem foldT_concat_ne_J {H : Std.HashMap Call Nat} {n : String} {e : ElemTy} {init x : Nat} {pre : List Nat}
    (h : foldT H n e init (pre ++ [x]) ≠ J) : foldT H n e init pre ≠ J := by
  rw [foldT_concat] at h; exact (tArith_arg_ne_J h).1

theorem enc_ge_LIT (i j : Nat) : LIT ≤ enc i j := by
  rcases enc_cases i j with h | h
  · rw [h]; exact LIT_le_J
  · have := LIT_lt_600; omega

/-- A call whose first argument is a literal (as `addf` of a constant accumulator and a lane):
the fold reading of the same table entry gives the same value. -/
theorem den_lead_inv {i b x y : Nat} {n : String} {e : ElemTy} (hτ : τ[i]? = some (.arith n e [b, x]))
    (hi : i < 2 ^ 64) (hb : b < LIT) (h : Den fm c τ (enc i 0) y) :
    ∃ y1, Den fm c τ x y1 ∧ y = fm.arith n e [b, y1] := by
  rcases den_enc_inv h hi (by decide) with ⟨n', e', xs', ys, h', _, hf, rfl⟩ | ⟨_, _, _, _, h', _⟩ |
      ⟨_, _, _, _, h', _⟩ | ⟨n', e', init, pre, x', ys, σ, h', _, hin, _, hf, hσ, rfl⟩ |
      ⟨_, _, h', _⟩ <;>
    rw [hτ] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq, Call.conv.injEq, Call.mma.injEq] at h'
  · obtain ⟨rfl, rfl, rfl⟩ := h'
    cases hf with
    | cons h0 hf => cases hf with
      | cons h1 hf =>
        cases hf
        rw [den_lit_inv h0 hb]
        exact ⟨_, h1, rfl⟩
  · obtain ⟨rfl, rfl, hbx⟩ := h'
    simp only [List.cons.injEq, and_true] at hbx
    obtain ⟨hb', rfl⟩ := hbx
    rcases foldT_cases (look τ) n e init pre with ⟨rfl, he⟩ | he | ⟨k, pre', x'', _, _, he⟩
    · rw [he] at hb'; subst hb'
      simp only [List.nil_append, List.length_singleton] at hf hσ
      have hσ1 : σ = [0] := List.perm_singleton.mp hσ
      subst hσ1
      cases hf with
      | cons h1 hf =>
        cases hf
        exact ⟨_, h1, rfl⟩
    · rw [he] at hb'; have := LIT_le_J; omega
    · rw [he] at hb'; have := enc_ge_LIT k 0; omega

/-- Term folds are injective: the same non-junk value means the same elements and start value. -/
theorem foldT_inj {n : String} {e : ElemTy} :
    ∀ (k : Nat) (l l' : List Nat) (a a' : Nat), l.length + l'.length ≤ k → a < LIT → a' < LIT →
      foldT (look τ) n e a l = foldT (look τ) n e a' l' → foldT (look τ) n e a l ≠ J → l = l' ∧ a = a' := by
  intro k
  induction k with
  | zero =>
    intro l l' a a' hk _ _ h _
    have h1 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; exact ⟨rfl, h⟩
  | succ k ih =>
    intro l l' a a' hk ha ha' h hv
    rcases foldT_cases (look τ) n e a l with ⟨rfl, he⟩ | he | ⟨i, pre, x, rfl, hl, he⟩
    · rcases foldT_cases (look τ) n e a' l' with ⟨rfl, he'⟩ | he' | ⟨i', pre', x', rfl, hl', he'⟩
      · rw [he, he'] at h; exact ⟨rfl, h⟩
      · rw [he, he'] at h; have := LIT_le_J; omega
      · rw [he, he'] at h; have := enc_ge_LIT i' 0; omega
    · exact absurd he hv
    · rcases foldT_cases (look τ) n e a' l' with ⟨rfl, he'⟩ | he' | ⟨i', pre', x', rfl, hl', he'⟩
      · rw [he, he'] at h; have := enc_ge_LIT i 0; omega
      · rw [he'] at h; exact absurd h hv
      · rw [he, he'] at h
        have hne : enc i 0 ≠ J := by rw [← he]; exact hv
        obtain ⟨hi, _⟩ := enc_lt_64 hne
        obtain ⟨rfl, -⟩ := enc_inj hi (by decide) h
        have t1 := look_sound hl
        have t2 := look_sound hl'
        rw [t1, Option.some.injEq, Call.arith.injEq] at t2
        obtain ⟨-, -, hxs⟩ := t2
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨hf, rfl⟩ := hxs
        obtain ⟨rfl, rfl⟩ := ih pre pre' a a' (by simp at hk; omega) ha ha' hf (foldT_concat_ne_J hv)
        exact ⟨rfl, rfl⟩

theorem f2_append {xs xs' ys ys' : List Nat} (h : F2 (Den fm c τ) xs ys) (h' : F2 (Den fm c τ) xs' ys') :
    F2 (Den fm c τ) (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

theorem f2_length {xs ys : List Nat} (h : F2 (Den fm c τ) xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem foldR_snoc (fm : FloatModel) (n : String) (e : ElemTy) (init : Nat) (ys : List Nat) (y : Nat) (σ : List Nat)
    (hσ : ∀ k ∈ σ, k < ys.length) :
    foldR fm n e init (ys ++ [y]) (σ ++ [ys.length]) = fm.arith n e [foldR fm n e init ys σ, y] := by
  unfold foldR
  have hm : σ.map (fun k => (ys ++ [y]).getD k 0) = σ.map fun k => ys.getD k 0 := by
    apply List.map_congr_left; intro k hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hσ k hk)]
  rw [List.map_append, hm, List.foldl_append]
  simp [List.getD_eq_getElem?_getD]

/-- **A reduction denotes the real fold in some order.** A non-junk canonical term fold of one
elementwise call denotes the real call's fold, in some order, over values its elements denote. -/
theorem den_fold_inv {n : String} {e : ElemTy} {init : Nat} (hin : init < LIT) :
    ∀ (xs : List Nat) (y : Nat), Den fm c τ (foldT (look τ) n e init xs) y → foldT (look τ) n e init xs ≠ J →
      ∃ ys σ, F2 (Den fm c τ) xs ys ∧ σ.Perm (List.range xs.length) ∧ y = foldR fm n e init ys σ := by
  suffices H : ∀ (k : Nat) (xs : List Nat), xs.length = k → ∀ (y : Nat), Den fm c τ (foldT (look τ) n e init xs) y →
      foldT (look τ) n e init xs ≠ J →
      ∃ ys σ, F2 (Den fm c τ) xs ys ∧ σ.Perm (List.range xs.length) ∧ y = foldR fm n e init ys σ from
    fun xs => H _ xs rfl
  intro k
  induction k with
  | zero =>
    intro xs hl y h _
    have := List.eq_nil_of_length_eq_zero hl; subst this
    rw [foldT_nil] at h
    exact ⟨[], [], .nil, List.Perm.refl _, by rw [den_lit_inv h hin]; rfl⟩
  | succ k ihk =>
    intro xs hl y h hv
    rcases List.eq_nil_or_concat xs with rfl | ⟨pre, x, hxs⟩
    · simp at hl
    simp only [List.concat_eq_append] at hxs
    subst hxs
    have ih := ihk pre (by simp at hl; omega)
    rcases foldT_cases (look τ) n e init (pre ++ [x]) with ⟨hn, _⟩ | he | ⟨i, pre', x', hpx, hl, he⟩
    · simp at hn
    · exact absurd he hv
    · have hpx' := List.append_inj' hpx rfl
      obtain ⟨rfl, hx⟩ := hpx'
      simp only [List.cons.injEq, and_true] at hx; subst hx
      have hne : enc i 0 ≠ J := by rw [← he]; exact hv
      obtain ⟨hi, _⟩ := enc_lt_64 hne
      have hτ := look_sound hl
      rw [he] at h
      rcases den_enc_inv h hi (by decide) with ⟨n', e', xs'', ys'', h', _, hf, rfl⟩ | ⟨_, _, _, _, h', _⟩ |
          ⟨_, _, _, _, h', _⟩ | ⟨n', e', init', pre'', x'', ys, σ, h', _, hin', hfe, hf, hσ, rfl⟩ |
      ⟨_, _, h', _⟩ <;>
        rw [hτ] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq] at h'
      · obtain ⟨rfl, rfl, rfl⟩ := h'
        cases hf with
        | cons ha hf =>
          cases hf with
          | cons hx hf =>
            cases hf
            obtain ⟨ysp, σp, hfp, hσp, rfl⟩ := ih _ ha (foldT_concat_ne_J hv)
            refine ⟨ysp ++ [_], σp ++ [pre.length], f2_append hfp (.cons hx .nil), ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton, List.range_succ]
              exact List.Perm.append_right _ hσp
            · rw [f2_length hfp]
              exact (foldR_snoc fm n e init ysp _ σp fun k hk => by
                rw [← f2_length hfp]; exact List.mem_range.mp (hσp.mem_iff.mp hk)).symm
      · obtain ⟨rfl, rfl, hxs⟩ := h'
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨hf0, rfl⟩ := hxs
        obtain ⟨rfl, rfl⟩ := foldT_inj _ pre pre'' init init' (Nat.le_refl _) hin hin' hf0 (foldT_concat_ne_J hv)
        exact ⟨ys, σ, hf, hσ, rfl⟩

/-! ### Part 2: two runs related by `Den`

`RelP fm c τ o1 o2 R t1 t2`: whenever `t1` completes under `o1` (the term run) from a state, `t2`
completes under `o2` (the real run) from any related state, with `R`-related results. States are
related when they agree on everything but values (`HSR`) and every address's current value in the
term run denotes the real run's (`MR`). -/

/-- No allocation holds `i1` elements. A pointer store keeps only the low bit of an `i1` lane, which
relates a term value to nothing; with no `i1` allocation every such store fails (`access_bool`). -/
def NoBool (allocs : Array Alloc) : Prop := ∀ a ∈ allocs.toList, (a.elem == .int 1) = false

def noBoolB (L : Launch) : Bool := (layout L.allocs).toList.all fun a => !(a.elem == .int 1)

theorem noBool_of {L : Launch} (h : noBoolB L = true) : NoBool L.initState.allocs := by
  intro a ha
  simp only [noBoolB, List.all_eq_true, Bool.not_eq_true'] at h
  exact h a ha

/-- Current values denote each other at every address, and the term run has no `i1` allocation. -/
def MR (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (s1 s2 : HS) : Prop :=
  (∀ x, Den fm c τ (s1.mem.getD x (s1.init x)) (s2.mem.getD x (s2.init x))) ∧ NoBool s1.allocs

def RelP (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (o1 o2 : Oracle) (R : α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, HSR s1 s2 → MR fm c τ s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') →
    ∃ a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ R a1 a2 ∧ HSR s1' s2' ∧ MR fm c τ s1' s2'

variable {o1 o2 : Oracle}

theorem relP_pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) : RelP fm c τ o1 o2 R (pure a) (pure b) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [pure, handle] at h1; cases h1
  exact ⟨b, s2, rfl, h, hs, hm⟩

theorem relP_bind {R : α → β → Prop} {S : γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelP fm c τ o1 o2 R t1 t2)
    (hf : ∀ a b, R a b → RelP fm c τ o1 o2 S (f1 a) (f2 b)) : RelP fm c τ o1 o2 S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs hm c1 s1' h1
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hm1
    obtain ⟨b, s2m, h2, hab, hs', hm'⟩ := h s1 s2 hs hm a s1m hm1
    obtain ⟨c2, s2', h3, hc, hs'', hm''⟩ := hf a b hab s1m s2m hs' hm' c1 s1' h1
    exact ⟨c2, s2', by rw [handle_bind, h2]; exact h3, hc, hs'', hm''⟩
  · cases h1

theorem relP_lift {R : α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R a b) : RelP fm c τ o1 o2 R (liftM x1) (liftM x2) := by
  intro s1 s2 hs hm a1 s1' h1
  rw [handle_lift] at h1
  cases hx : x1 with
  | ok a =>
    rw [hx] at h1; cases h1
    obtain ⟨b, hb, hr⟩ := h _ hx
    exact ⟨b, s2, by rw [handle_lift, hb], hr, hs, hm⟩
  | error e => rw [hx] at h1; cases h1

theorem relP_liftEq {x : PM α} : RelP fm c τ o1 o2 (· = ·) (liftM x) (liftM x) :=
  relP_lift fun a h => ⟨a, h, rfl⟩

theorem relP_fail {R : α → β → Prop} {e : Fail} {t2 : Eff β} : RelP fm c τ o1 o2 R (.fail e) t2 := by
  intro s1 s2 _ _ a1 s1' h1; simp [handle] at h1

theorem relP_ub {R : α → β → Prop} {m : String} {t2 : Eff β} : RelP fm c τ o1 o2 R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ _ a1 s1' h1
  rw [handle_lift] at h1; simp [ub] at h1

theorem relP_mono {R R' : α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelP fm c τ o1 o2 R t1 t2)
    (hR : ∀ a b, R a b → R' a b) : RelP fm c τ o1 o2 R' t1 t2 := by
  intro s1 s2 hs hm a1 s1' h1
  obtain ⟨a2, s2', h2, hr, hs', hm'⟩ := h s1 s2 hs hm a1 s1' h1
  exact ⟨a2, s2', h2, hR _ _ hr, hs', hm'⟩

theorem relP_bind_eq {S : γ → δ → Prop} {t1 t2 : Eff α} {f1 : α → Eff γ} {f2 : α → Eff δ}
    (h : RelP fm c τ o1 o2 (· = ·) t1 t2) (hf : ∀ a, RelP fm c τ o1 o2 S (f1 a) (f2 a)) :
    RelP fm c τ o1 o2 S (t1 >>= f1) (t2 >>= f2) :=
  relP_bind h fun a b hab => by subst hab; exact hf a

theorem relP_fresh {R : α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : ∀ n, RelP fm c τ o1 o2 R (k1 n) (k2 n)) : RelP fm c τ o1 o2 R (.fresh k1) (.fresh k2) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← hs.next]
  exact h s1.next s1.fresh s2.fresh ⟨hs.allocs, hs.blk, hs.next, by simp [HS.fresh, hs.next], hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩
    ⟨fun x => hm.1 x, hm.2⟩ a1 s1' h1

theorem relP_freshInst : RelP fm c τ o1 o2 (· = ·) freshInst freshInst :=
  relP_fresh fun _ => relP_pure rfl

theorem relP_setBlk {R : α → β → Prop} {b : Nat} {k1 : Eff α} {k2 : Eff β} (h : RelP fm c τ o1 o2 R k1 k2) :
    RelP fm c τ o1 o2 R (.setBlk b k1) (.setBlk b k2) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h { s1 with blk := b } { s2 with blk := b } ⟨hs.allocs, rfl, hs.cur, hs.next, hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩
    ⟨fun x => hm.1 x, hm.2⟩ a1 s1' h1

theorem relP_tick {R : α → β → Prop} {k1 : Unit → Eff α} {k2 : Unit → Eff β}
    (h : RelP fm c τ o1 o2 R (k1 ()) (k2 ())) : RelP fm c τ o1 o2 R (.tick k1) (.tick k2) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h _ _ hs hm a1 s1' h1

/-- The term run's unspecified lanes are junk, which denotes anything. -/
theorem relP_unspecValue (hu : ∀ k, o1.unspec k = J) : RelP fm c τ o1 o2 (Den fm c τ) unspecValue unspecValue := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [unspecValue, handle] at h1 ⊢
  cases h1
  refine ⟨_, _, rfl, by rw [hu]; exact .junk, ⟨hs.allocs, hs.blk, hs.cur, hs.next, by simp [hs.nunspec], hs.nreduce, hs.tr, hs.attr⟩,
    ⟨fun x => hm.1 x, hm.2⟩⟩

/-- A canonical read returns related values. -/
theorem relP_rd (h1r : o1.read = none) (h2r : o2.read = none) {addr : Nat} {e : ElemTy} {deps : List Nat} :
    RelP fm c τ o1 o2 (Den fm c τ) (rd addr e deps) (rd addr e deps) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [rd] at h1 ⊢
  rw [handle] at h1; rw [handle, ← access_congr hs.allocs]
  cases hacc : access s1.allocs addr e false with
  | some err => rw [hacc] at h1; cases h1
  | none =>
    rw [hacc] at h1
    simp only [handle, Oracle.answer, h1r, h2r, HS.readEv, HS.event] at h1 ⊢
    cases h1
    refine ⟨_, _, rfl, hm.1 addr, ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩, ⟨fun x => hm.1 x, hm.2⟩⟩
    simp [HS.pushRead, strip, hs.tr, hs.blk, hs.cur, hs.attr]

/-- A write of related values keeps the memories related. -/
theorem relP_wr {addr : Nat} {e : ElemTy} {x1 x2 : Nat} {deps : List Nat} (hx : Den fm c τ x1 x2) :
    RelP fm c τ o1 o2 (fun _ _ => True) (wr addr e x1 deps) (wr addr e x2 deps) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [wr] at h1 ⊢
  rw [handle] at h1; rw [handle, ← access_congr hs.allocs]
  cases hacc : access s1.allocs addr e true with
  | some err => rw [hacc] at h1; cases h1
  | none =>
    rw [hacc] at h1
    simp only [handle] at h1 ⊢
    cases h1
    refine ⟨_, _, rfl, trivial, ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩, ⟨fun x => ?_, hm.2⟩⟩
    · simp [HS.pushWrite, strip, HS.event, hs.tr, hs.blk, hs.cur, hs.attr]
    · simp only [HS.pushWrite, HS.init, Std.HashMap.getD_insert]
      split
      · exact hx
      · exact hm.1 x

theorem beq_int1 {e : ElemTy} (h : (e == ElemTy.int 1) = true) : e = .int 1 := by
  cases e with
  | int w => simp_all [BEq.beq, instBEqElemTy.beq]
  | float s => simp [BEq.beq, instBEqElemTy.beq] at h
  | ptr p a => simp [BEq.beq, instBEqElemTy.beq] at h

/-- With no `i1` allocation, an `i1` access fails. -/
theorem access_bool {allocs : Array Alloc} (h : NoBool allocs) (addr : Nat) (w : Bool) :
    access allocs addr (.int 1) w ≠ none := by
  unfold access
  unfold NoBool at h
  generalize allocs.toList = l at h ⊢
  induction l with
  | nil => simp [accessL]
  | cons a as ih =>
    simp only [accessL]
    split
    · have ha : (a.elem == ElemTy.int 1) = false := h a (by simp)
      simp [bne, ha]
    · exact ih fun b hb => h b (by simp [hb])

/-- An `i1` write never completes in the term run, so it needs no relation. -/
theorem relP_wr_bool {addr : Nat} {x1 x2 : Nat} {deps : List Nat} :
    RelP fm c τ o1 o2 (fun _ _ => True) (wr addr (.int 1) x1 deps) (wr addr (.int 1) x2 deps) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [wr] at h1
  rw [handle] at h1
  cases hacc : access s1.allocs addr (.int 1) true with
  | some err => rw [hacc] at h1; cases h1
  | none => exact absurd hacc (access_bool hm.2 addr true)

/-- An `i1` read never completes in the term run, so it needs no relation, whatever follows. -/
theorem relP_rd_bool_bind {S : α → β → Prop} {addr : Nat} {deps : List Nat} {f : Nat → Eff α} {g : Nat → Eff β} :
    RelP fm c τ o1 o2 S (rd addr (.int 1) deps >>= f) (rd addr (.int 1) deps >>= g) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [rd, bind, Eff.bind] at h1
  rw [handle] at h1
  cases hacc : access s1.allocs addr (.int 1) false with
  | some err => rw [hacc] at h1; cases h1
  | none => exact absurd hacc (access_bool hm.2 addr false)

/-! ### Padding values are literals -/

theorem rne_le (y : Float) : rne y ≤ 2 ^ 64 := by
  unfold rne
  have := y.floor.toUInt64.toNat_lt
  simp only
  split <;> (try split) <;> (try split) <;> omega

theorem floatToF16_lt (x : Float) : floatToF16 x < 2 ^ 66 := by
  unfold floatToF16
  have hq := fun y => rne_le y
  simp only
  split
  · decide
  · split
    · split <;> decide
    · split
      · have := hq ((x.abs) * pow2 24); split <;> omega
      · split
        · rename_i hq1024
          split
          · split <;> decide
          · rename_i hex
            have : (((x.abs.frExp).2 - 1 + 1 + 15 : Int)).toNat ≤ 31 := by omega
            split <;> omega
        · rename_i hq1024
          have := hq (((x.abs.frExp).1 * 2.0 - 1.0) * 1024.0)
          split
          · split <;> decide
          · rename_i hex
            have : (((x.abs.frExp).2 - 1 + 15 : Int)).toNat ≤ 30 := by omega
            split <;> omega

theorem foldl_best_lt (f : Mini) (x : Float) (N : Nat) : ∀ (cs : List Nat) (acc : Option (Nat × Float)),
    (∀ c ∈ cs, c < N) → (∀ p, acc = some p → p.1 < N) →
    ∀ p, cs.foldl (fun (acc : Option (Nat × Float)) c =>
      let d := (f.decode c - x).abs
      match acc with
      | none => some (c, d)
      | some (c0, d0) => if d < d0 || (d == d0 && c % 2 == 0 && c0 % 2 == 1) then some (c, d) else acc) acc = some p → p.1 < N := by
  intro cs
  induction cs with
  | nil => intro acc _ ha p hp; exact ha p hp
  | cons c cs ih =>
    intro acc hc ha
    apply ih _ (fun c' h => hc c' (List.mem_cons_of_mem _ h))
    intro p hp
    have hc0 := hc c (List.mem_cons_self ..)
    cases acc with
    | none => simp only [Option.some.injEq] at hp; subst hp; exact hc0
    | some q =>
      simp only at hp
      split at hp
      · simp only [Option.some.injEq] at hp; subst hp; exact hc0
      · exact ha p hp

theorem mini_encode_lt (f : Mini) (x : Float) : f.encode x < 2 ^ f.width + 2 ^ (f.eb + f.mb + 1) := by
  unfold Mini.encode
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos f.width)) (Nat.le_add_right _ _)

theorem miniOf_small {n : String} {f : Mini} : miniOf n = some f → f.width ≤ 9 ∧ f.eb + f.mb ≤ 8 := by
  unfold miniOf
  split <;> intro h <;> first | (cases h; decide) | cases h

theorem encode_lt (e : ElemTy) (x : Float) : encode e x < LIT := by
  have hL : 2 ^ 66 < LIT := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have std : ∀ e, encode.encodeStd e x < 2 ^ 66 := by
    intro e
    unfold encode.encodeStd
    split
    · have := x.toBits.toNat_lt; omega
    · exact floatToF16_lt x
    · dsimp only
      split
      · decide
      · have := Nat.div_le_self ((roundBits32 x.toFloat32.toBits.toNat 16 % 2 ^ 32)) 65536
        have := Nat.mod_lt (roundBits32 x.toFloat32.toBits.toNat 16) (show 2 ^ 32 > 0 by decide); omega
    · have := Nat.mod_lt (roundBits32 x.toFloat32.toBits.toNat 13) (show 2 ^ 32 > 0 by decide); omega
    · have := x.toFloat32.toBits.toNat_lt; omega
  unfold encode
  split
  · split
    · rename_i f hf
      obtain ⟨hw, he⟩ := miniOf_small hf
      have := mini_encode_lt f x
      have : 2 ^ f.width ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hw
      have : 2 ^ (f.eb + f.mb + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ 9 + 2 ^ 9 < LIT := by
        have : 2 ^ 10 < LIT := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      omega
    · exact Nat.lt_trans (std _) hL
  · exact Nat.lt_trans (std _) hL

theorem paddingBits_lt {p : Option String} {e : ElemTy} {b : Nat} (h : paddingBits p e = some b) : b < LIT := by
  unfold paddingBits at h
  have h64 : (2 : Nat) ^ 64 < LIT := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)
  cases hr : paddingRaw p e with
  | none => rw [hr] at h; cases h
  | some v =>
    rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 64)) h64

/-! ### Part 3: related values

Every atom carries a level: 0 for index values (equal in both runs, freely inspected), 1 for small
constant tiles (equal, every lane a literal), 2 for data (tiles whose lanes are related by `Den`). -/

/-- Related lanes: both poison, or bit patterns related by `Den`. -/
def LD (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (l1 l2 : Lane) : Prop :=
  (l1 = .poison ∧ l2 = .poison) ∨ ∃ x y, l1 = .v x ∧ l2 = .v y ∧ Den fm c τ x y

/-- Related lane arrays. -/
def LA (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (a b : Array Lane) : Prop :=
  a.size = b.size ∧ ∀ (i : Nat), LD fm c τ a[i]! b[i]!

/-- Related tiles: same shape and element type, related lanes. -/
def TD (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (t1 t2 : Tile) : Prop :=
  t1.shape = t2.shape ∧ t1.elem = t2.elem ∧ LA fm c τ t1.lanes t2.lanes

/-- Every lane is poison or a literal. -/
def SmallT (t : Tile) : Prop := ∀ (i x : Nat), t.lanes[i]! = Lane.v x → x < LIT

def VL (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) : Nat → Val → Val → Prop
  | 0, v1, v2 => v1 = v2
  | 1, v1, v2 => v1 = v2 ∧ ∃ t, v1 = .tile t ∧ SmallT t
  | _ + 2, v1, v2 => ∃ t1 t2, v1 = .tile t1 ∧ v2 = .tile t2 ∧ TD fm c τ t1 t2

/-- Related environments at the given levels. -/
def ER (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (L : Nat → Nat) (ν1 ν2 : AEnv) : Prop := ∀ a, VL fm c τ (L a) (ν1 a) (ν2 a)


theorem ld_lit {l : Lane} (h : ∀ x, l = .v x → x < LIT) : LD fm c τ l l := by
  cases l with
  | v x => exact Or.inr ⟨x, x, rfl, rfl, .lit (h x rfl)⟩
  | poison => exact Or.inl ⟨rfl, rfl⟩

theorem td_small {t : Tile} (h : SmallT t) : TD fm c τ t t := ⟨rfl, rfl, rfl, fun i => ld_lit (h i)⟩

theorem vl_data {lv : Nat} {v1 v2 : Val} (h : VL fm c τ lv v1 v2) (hl : 1 ≤ lv) :
    ∃ t1 t2, v1 = .tile t1 ∧ v2 = .tile t2 ∧ TD fm c τ t1 t2 := by
  rcases lv with _ | _ | lv
  · omega
  · obtain ⟨rfl, t, rfl, hs⟩ := h; exact ⟨t, t, rfl, rfl, td_small hs⟩
  · exact h

theorem ld_isPoison {l1 l2 : Lane} (h : LD fm c τ l1 l2) : l1.isPoison = l2.isPoison := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, _⟩ <;> rfl

theorem getElem!_push_lane (a : Array Lane) (l : Lane) (i : Nat) :
    (a.push l)[i]! = if i < a.size then a[i]! else if i = a.size then l else default := by
  by_cases h1 : i < a.size
  · rw [if_pos h1, getElem!_pos (a.push l) i (by simp; omega), getElem!_pos a i h1, Array.getElem_push_lt h1]
  · rw [if_neg h1]
    by_cases h2 : i = a.size
    · subst h2; rw [if_pos rfl, getElem!_pos (a.push l) a.size (by simp), Array.getElem_push_eq]
    · rw [if_neg h2, getElem!_neg (a.push l) i (by simp; omega)]

theorem ld_default : LD fm c τ (default : Lane) default := Or.inr ⟨0, 0, rfl, rfl, .lit LIT_pos⟩

theorem la_push {a b : Array Lane} {l1 l2 : Lane} (h : LA fm c τ a b) (hl : LD fm c τ l1 l2) :
    LA fm c τ (a.push l1) (b.push l2) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [getElem!_push_lane, getElem!_push_lane, ← h.1]
  by_cases h1 : i < a.size
  · simp only [h1, if_true]; exact h.2 i
  · by_cases h2 : i = a.size
    · subst h2; rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact hl
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; exact ld_default

/-! #### View loads and stores -/

theorem loadViewLanes_relP (h1r : o1.read = none) (h2r : o2.read = none) (hu : ∀ k, o1.unspec k = J)
    (e : ElemTy) (pad : Option Nat) (hpad : ∀ b, pad = some b → b < LIT) (deps : List Nat) :
    ∀ (as : List (Option Nat)) (acc1 acc2 : Array Lane), LA fm c τ acc1 acc2 →
      RelP fm c τ o1 o2 (LA fm c τ) (loadViewLanes e pad deps as acc1) (loadViewLanes e pad deps as acc2) := by
  intro as
  induction as with
  | nil => intro acc1 acc2 h; exact relP_pure h
  | cons a as ih =>
    intro acc1 acc2 h
    have step : ∀ l1 l2 : Lane, LD fm c τ l1 l2 →
        RelP fm c τ o1 o2 (LA fm c τ) (loadViewLanes e pad deps as (acc1.push l1)) (loadViewLanes e pad deps as (acc2.push l2)) :=
      fun l1 l2 hl => ih _ _ (la_push h hl)
    cases a with
    | some ad =>
      simp only [loadViewLanes]
      cases he : e == .int 1
      · simp only [i1Read_ne e _ he]
        exact relP_bind (relP_rd h1r h2r) fun x y hxy =>
          relP_bind (relP_pure (R := LD fm c τ) (Or.inr ⟨x, y, rfl, rfl, hxy⟩)) step
      · rw [beq_int1 he]; exact relP_rd_bool_bind
    | none =>
      cases pad with
      | some b =>
        simp only [loadViewLanes]
        exact relP_bind (relP_pure (R := LD fm c τ) (Or.inr ⟨b, b, rfl, rfl, .lit (hpad b rfl)⟩)) step
      | none =>
        simp only [loadViewLanes]
        exact relP_bind (relP_unspecValue hu) fun x y hxy =>
          relP_bind (relP_pure (R := LD fm c τ) (Or.inr ⟨x, y, rfl, rfl, hxy⟩)) step

/-- A view load: the same token, and related lanes. -/
def LoadR (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (r1 r2 : List Val) : Prop :=
  ∃ t1 t2 tok, r1 = [.tile t1, tok] ∧ r2 = [.tile t2, tok] ∧ TD fm c τ t1 t2

theorem loadViewStep_relP (h1r : o1.read = none) (h2r : o2.read = none) (hu : ∀ k, o1.unspec k = J)
    (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) :
    RelP fm c τ o1 o2 (LoadR fm c τ) (loadViewStep oty inb vs idxs ds) (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep
  refine relP_bind_eq relP_liftEq fun ⟨pv, addrs, deps, shape, e⟩ => ?_
  refine relP_bind_eq relP_freshInst fun inst => ?_
  exact relP_bind (loadViewLanes_relP h1r h2r hu _ _ (fun b hb => paddingBits_lt hb) deps _ _ _ ⟨rfl, fun _ => ld_lit
      (fun x hx => by rw [getElem!_neg #[] _ (by simp)] at hx; cases hx; exact LIT_pos)⟩)
    fun l1 l2 h => relP_pure ⟨_, _, _, rfl, rfl, rfl, rfl, h⟩

theorem storeViewLanes_relP (v1 v2 : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat)
    (hv : LA fm c τ v1.lanes v2.lanes) :
    ∀ is, RelP fm c τ o1 o2 (fun _ _ => True) (storeViewLanes v1 addrs e deps is) (storeViewLanes v2 addrs e deps is) := by
  intro is
  induction is with
  | nil => exact relP_pure trivial
  | cons i is ih =>
    simp only [storeViewLanes]
    split
    · rcases hv.2 i with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2, hx⟩
      · rw [h1, h2]; exact relP_bind (R := fun _ _ : Unit => True) relP_ub fun _ _ _ => ih
      · rw [h1, h2]; exact relP_bind (relP_wr hx) fun _ _ _ => ih
    · first
      | exact ih
      | exact relP_bind (relP_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

theorem viewValOk_LA (v1 v2 : Tile) (addrs : Array (Option Nat)) (h : LA fm c τ v1.lanes v2.lanes) :
    viewValOk v1 addrs = viewValOk v2 addrs := by
  unfold viewValOk
  simp only [ld_isPoison (h.2 _)]

theorem storeViewStep_relP (inb : Nat → List Bool) (v1 v2 : Tile) (vs idxs ds : List Val) (hv : LA fm c τ v1.lanes v2.lanes) :
    RelP fm c τ o1 o2 (· = ·) (storeViewStep inb v1 vs idxs ds) (storeViewStep inb v2 vs idxs ds) := by
  unfold storeViewStep
  refine relP_bind_eq relP_liftEq fun ⟨pv, addrs, deps⟩ => ?_
  simp only
  rw [viewValOk_LA v1 v2 addrs hv]
  refine relP_bind_eq relP_liftEq fun _ => ?_
  refine relP_bind_eq relP_freshInst fun inst => ?_
  exact relP_bind (storeViewLanes_relP v1 v2 addrs _ deps hv _) fun _ _ _ => relP_pure rfl

theorem storeValOk_LA (p v1 v2 : Tile) (m : Option Tile) (h : LA fm c τ v1.lanes v2.lanes) :
    storeValOk p v1 m = storeValOk p v2 m := by
  unfold storeValOk
  simp only [ld_isPoison (h.2 _)]

/-- The lanes of a pointer store: related values written to the same addresses. An `i1` pointee keeps
only the low bit, which needs no relation because such a write fails in the term run (`relP_wr_bool`). -/
theorem storeLanes_relP (p v1 v2 : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat)
    (hv : LA fm c τ v1.lanes v2.lanes) :
    ∀ is, RelP fm c τ o1 o2 (fun _ _ => True) (storeLanes p v1 m pe deps is) (storeLanes p v2 m pe deps is) := by
  intro is
  induction is with
  | nil => exact relP_pure trivial
  | cons i is ih =>
    simp only [storeLanes]
    split
    · refine relP_bind (R := fun _ _ : Unit => True) ?_ fun _ _ _ => ih
      simp only [storeLane]
      rcases hv.2 i with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2, hx⟩
      · rw [h1, h2]; exact relP_ub
      · rw [h1, h2]
        cases hb : pe == .int 1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact relP_wr hx
        · rw [beq_int1 hb]; exact relP_wr_bool
    · first
      | exact ih
      | exact relP_bind (relP_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

theorem storeStep_relP (p v1 v2 : Tile) (ms ds : List Val) (hv : LA fm c τ v1.lanes v2.lanes) :
    RelP fm c τ o1 o2 (· = ·) (storeStep p v1 ms ds) (storeStep p v2 ms ds) := by
  unfold storeStep
  refine relP_bind_eq relP_liftEq fun ⟨m, pe, deps⟩ => ?_
  simp only
  rw [storeValOk_LA p v1 v2 m hv]
  refine relP_bind_eq relP_liftEq fun _ => ?_
  refine relP_bind_eq relP_freshInst fun inst => ?_
  exact relP_bind (storeLanes_relP p v1 v2 m pe deps hv _) fun _ _ _ => relP_pure rfl

/-! #### Pure operations -/

/-- Operations that do not use the float model (except its `strictUB` flag). -/
def irrOps : List String := ["constant", "iota", "broadcast", "reshape", "permute", "select", "addi", "subi", "muli",
  "andi", "ori", "xori", "mini", "maxi", "divi", "remi", "cmpi", "exti", "trunci", "offset", "assume", "make_token",
  "join_tokens", "make_tensor_view", "make_partition_view", "make_strided_view", "make_gather_scatter_view",
  "get_tensor_shape", "get_index_space_shape", "shli", "shri", "extract", "insert", "cat", "negi", "absi", "mulhii",
  "bitcast", "ptr_to_int", "int_to_ptr", "ptr_to_ptr"]
set_option maxHeartbeats 4000000 in
theorem pureStep_irrel (fmA fmB : FloatModel) (hs : fmA.strictUB = fmB.strictUB) (op : Op) (vals : List Val)
    (h : op.short ∈ irrOps) : pureStep fmA op vals = pureStep fmB op vals := by
  simp only [irrOps, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold pureStep
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (simp only [h] <;> first | rfl | simp only [hs])

theorem la_range_map {n : Nat} {f g : Nat → Lane} (h : ∀ i, LD fm c τ (f i) (g i)) :
    LA fm c τ ((Array.range n).map f) ((Array.range n).map g) := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < n
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa using hi)]
    simp only [Array.getElem_map, Array.getElem_range]
    exact h i
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa using hi)]; exact ld_default

def moveOps : List String := ["reshape", "broadcast", "permute"]

/-- Moves rearrange related lanes. -/
theorem move_rel (fmA fmB : FloatModel) (op : Op) (hop : op.short ∈ moveOps) (t1 t2 : Tile) (ht : TD fm c τ t1 t2)
    (rs1 : List Val) (hr : pureStep fmA op [.tile t1] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fmB op [.tile t2] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  obtain ⟨hsh, hel, hla⟩ := ht
  simp only [moveOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h <;>
    simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq, Val.tileD] at hr ⊢ <;>
    subst hr <;> refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
  · exact hla
  · simp only [mkTile]; rw [hsh]; exact la_range_map fun i => hla.2 _
  · simp only [mkTile]; rw [hsh]; exact la_range_map fun i => hla.2 _

/-- `select` between constant tiles is a constant tile. -/
theorem select_small (fmA : FloatModel) (op : Op) (hop : op.short = "select") (cv : Val) (x y : Tile) (hx : SmallT x)
    (hy : SmallT y) (rs : List Val) (hr : pureStep fmA op [cv, .tile x, .tile y] = .ok rs) : ∃ u, rs = [.tile u] ∧ SmallT u := by
  have hd : ∀ x, (default : Lane) = .v x → x < LIT := by intro x hx; cases hx; exact LIT_pos
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, pure, Except.pure,
    bind, Except.bind, tileD_tile] at hr
  by_cases h1 : cv.tileD.lanes.size = 1
  · rw [if_pos h1] at hr
    cases hl : cv.tileD.lanes[0]! with
    | poison =>
      rw [hl] at hr; dsimp only at hr
      simp only [Except.ok.injEq] at hr; subst hr
      refine ⟨_, rfl, fun i v hv => ?_⟩
      by_cases hi : i < x.lanes.size
      · rw [getElem!_pos _ i (by simpa using hi)] at hv; simp at hv
      · rw [getElem!_neg _ i (by simpa using hi)] at hv; exact hd v hv
    | v b =>
      rw [hl] at hr; dsimp only at hr
      simp only [Except.ok.injEq] at hr; subst hr
      by_cases hbit : (b % 2 == 1) = true
      · simp only [hbit, if_true]; exact ⟨_, rfl, hx⟩
      · simp only [hbit, Bool.false_eq_true, if_false]; exact ⟨_, rfl, hy⟩
  · rw [if_neg h1] at hr
    simp only [Except.ok.injEq] at hr; subst hr
    refine ⟨_, rfl, fun i v hv => ?_⟩
    by_cases hi : i < x.lanes.size
    · rw [getElem!_pos _ i (by simpa using hi)] at hv
      simp only [Array.getElem_map, Array.getElem_range] at hv
      revert hv
      cases cv.tileD.lanes[i]! with
      | poison => intro hv; cases hv
      | v b =>
        by_cases hbit : (b % 2 == 1) = true
        · simp only [hbit, if_true]; exact hx i v
        · simp only [hbit, Bool.false_eq_true, if_false]; exact hy i v
    · rw [getElem!_neg _ i (by simpa using hi)] at hv; exact hd v hv

/-- A move of a constant tile is a constant tile. -/
theorem move_small (fmA : FloatModel) (op : Op) (hop : op.short ∈ moveOps) (t : Tile) (ht : SmallT t)
    (rs : List Val) (hr : pureStep fmA op [.tile t] = .ok rs) : ∃ u, rs = [.tile u] ∧ SmallT u := by
  simp only [moveOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  have hd : ∀ x, (default : Lane) = .v x → x < LIT := by intro x hx; cases hx; exact LIT_pos
  rcases hop with h | h | h <;>
    simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq, Val.tileD] at hr <;>
    subst hr <;> refine ⟨_, rfl, fun i x hx => ?_⟩
  · exact ht i x hx
  all_goals
    simp only [mkTile] at hx
    by_cases hi : i < numel (op.outs.getD 0 (Ty.other "?")).tileD.1
    · rw [getElem!_pos _ i (by simpa using hi)] at hx
      simp only [Array.getElem_map, Array.getElem_range] at hx
      exact ht _ x hx
    · rw [getElem!_neg _ i (by simpa using hi)] at hx; exact hd x hx

/-- Related lane lists: equal poison flags, and related bits when no lane is poison. -/
theorem f2_ld_any {ls1 ls2 : List Lane} (h : F2 (LD fm c τ) ls1 ls2) : ls1.any Lane.isPoison = ls2.any Lane.isPoison := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.any_cons, ld_isPoison hab, ih]

theorem f2_ld_bits {ls1 ls2 : List Lane} (h : F2 (LD fm c τ) ls1 ls2) (hp : ls1.any Lane.isPoison = false) :
    F2 (Den fm c τ) (ls1.map Lane.bits) (ls2.map Lane.bits) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hp
    rcases hab with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hxy⟩
    · simp [Lane.isPoison] at hp
    · exact .cons hxy (ih hp.2)

theorem f2_map_lanes {ts1 ts2 : List Tile} (h : F2 (TD fm c τ) ts1 ts2) (i : Nat) :
    F2 (LD fm c τ) (ts1.map (·.lanes[i]!)) (ts2.map (·.lanes[i]!)) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hab.2.2.2 i) ih

theorem f2_head {ts1 ts2 : List Tile} (h : F2 (TD fm c τ) ts1 ts2) : TD fm c τ ts1[0]! ts2[0]! := by
  cases h with
  | nil => exact ⟨rfl, rfl, rfl, fun i => by
    have : ([] : List Tile)[0]!.lanes[i]! = (default : Lane) := getElem!_neg _ _ (Nat.not_lt.mpr (Nat.zero_le _))
    rw [this]; exact ld_default⟩
  | cons hab _ => exact hab

/-- A term-model call denotes the real call: through its table entry, or as junk. -/
theorem tarith_den (sub : Bool) (n : String) (e : ElemTy) {xs ys : List Nat}
    (h : F2 (Den fm c τ) xs ys) : Den fm c τ ((termModel sub τ).arith n e xs) (fm.arith n e ys) := by
  simp only [termModel, tArith]
  split
  · exact .junk
  · split
    · next i hk => exact .arith (look_sound hk) h
    · exact .junk

theorem tconv_den (sub : Bool) (e1 e2 : ElemTy) {x y : Nat} (h : Den fm c τ x y) :
    Den fm c τ ((termModel sub τ).conv e1 e2 x) (fm.conv e1 e2 y) := by
  simp only [termModel]
  split
  · exact .junk
  · split
    · next i hk => exact .conv (look_sound hk) h
    · exact .junk

/-- Elementwise float operations take related operands to related results. -/
theorem floatLanes_td (sub : Bool) (n : String) {ts1 ts2 : List Tile} (h : F2 (TD fm c τ) ts1 ts2) :
    TD fm c τ (floatLanes (termModel sub τ) n ts1) (floatLanes fm n ts2) := by
  obtain ⟨hsh, hel, hsz, _⟩ := f2_head h
  refine ⟨hsh, hel, ?_⟩
  simp only [floatLanes]
  rw [hsz]
  refine la_range_map fun i => ?_
  have hl := f2_map_lanes h i
  rw [← f2_ld_any hl]
  cases hp : (ts1.map (·.lanes[i]!)).any Lane.isPoison
  · simp only [Bool.false_eq_true, if_false]
    rw [← hel]
    exact Or.inr ⟨_, _, rfl, rfl, tarith_den sub _ _ (f2_ld_bits hl hp)⟩
  · simp only [if_true]; exact Or.inl ⟨rfl, rfl⟩

/-! #### Conversions and matrix products -/

theorem ftof_rel (sub : Bool) (op : Op) (hop : op.short = "ftof") (t1 t2 : Tile)
    (ht : TD fm c τ t1 t2) (rs1 : List Val) (hr : pureStep (termModel sub τ) op [.tile t1] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fm op [.tile t2] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  obtain ⟨hsh, hel, hla⟩ := ht
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
    Except.ok.injEq, Val.tileD] at hr ⊢
  subst hr
  refine ⟨_, _, rfl, rfl, rfl, rfl, by simp [hla.1], fun i => ?_⟩
  by_cases hi : i < t1.lanes.size
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa [← hla.1] using hi)]
    simp only [Array.getElem_map]
    have h := hla.2 i
    rw [getElem!_pos _ i hi, getElem!_pos _ i (by rw [← hla.1]; exact hi)] at h
    rcases h with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hxy⟩
    · rw [h1, h2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2, hel]; exact Or.inr ⟨_, _, rfl, rfl, tconv_den sub _ _ hxy⟩
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa [← hla.1] using hi)]; exact ld_default

/-- The float model's `mma` returns `m * n` results. -/
def MmaN (fm : FloatModel) : Prop := ∀ ea ec m k n (A B C : Array Nat), (fm.mma ea ec m k n A B C).size = m * n

theorem execModel_mmaN : MmaN execModel := by
  intro ea ec m k n A B C; simp [execModel, execMma]

theorem tMma_size (sub : Bool) (τ : List Call) (ea ec : ElemTy) (m k n : Nat) (A B C : Array Nat) :
    ((termModel sub τ).mma ea ec m k n A B C).size = m * n := by
  simp only [termModel]; split <;> simp

theorem nat_getElem!_eq {a : Array Nat} {i : Nat} (h : i < a.size) : a[i]! = a[i] := getElem!_pos a i h

/-- One `mma` call on related operands: related lanes. -/
theorem mma_lanes (hn : MmaN fm) (sub : Bool) (ea ec : ElemTy) (m k nn : Nat) (A1 A2 B1 B2 C1 C2 : Array Nat)
    (hA : F2 (Den fm c τ) A1.toList A2.toList) (hB : F2 (Den fm c τ) B1.toList B2.toList)
    (hC : F2 (Den fm c τ) C1.toList C2.toList) :
    LA fm c τ (((termModel sub τ).mma ea ec m k nn A1 B1 C1).map Lane.v) ((fm.mma ea ec m k nn A2 B2 C2).map Lane.v) := by
  have s2 := hn ea ec m k nn A2 B2 C2
  have hlane : ∀ j, j < m * nn → ∃ x, ((termModel sub τ).mma ea ec m k nn A1 B1 C1)[j]! = x ∧
      Den fm c τ x (fm.mma ea ec m k nn A2 B2 C2)[j]! := by
    intro j hj
    simp only [termModel]
    split
    · next i hk =>
      refine ⟨enc i j, by rw [getElem!_pos _ j (by simp [hj])]; simp, ?_⟩
      exact Den.mma (t := ⟨ea, ec, m, k, nn, A1, B1, C1⟩) (look_sound hk) hj hA hB hC
    · exact ⟨J, by rw [getElem!_pos _ j (by simp [hj])]; simp, .junk⟩
  have s1 := tMma_size sub τ ea ec m k nn A1 B1 C1
  refine ⟨by simp [s1, s2], fun j => ?_⟩
  by_cases hj : j < m * nn
  · rw [getElem!_pos _ j (by simp [s1, hj]), getElem!_pos _ j (by simp [s2, hj])]
    simp only [Array.getElem_map]
    obtain ⟨x, hx, hd⟩ := hlane j hj
    rw [← nat_getElem!_eq (by rw [s1]; exact hj), ← nat_getElem!_eq (by rw [s2]; exact hj), hx]
    exact Or.inr ⟨_, _, rfl, rfl, hd⟩
  · rw [getElem!_neg _ j (by simp [s1, hj]), getElem!_neg _ j (by simp [s2, hj])]; exact ld_default

theorem f2_of_getElem! {l1 l2 : List Nat} (hl : l1.length = l2.length)
    (h : ∀ i, i < l1.length → Den fm c τ (l1.getD i 0) (l2.getD i 0)) : F2 (Den fm c τ) l1 l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hl
    | cons y ys =>
      refine .cons (by simpa using h 0 (by simp)) (ih (by simpa using hl) fun i hi => ?_)
      simpa using h (i + 1) (by simp; omega)

/-- Related lanes without poison give related bit patterns. -/
theorem f2_bits {a1 a2 : Array Lane} (h : LA fm c τ a1 a2) (hp : a1.any Lane.isPoison = false) :
    F2 (Den fm c τ) (a1.map Lane.bits).toList (a2.map Lane.bits).toList := by
  refine f2_of_getElem! (by simp [h.1]) fun i hi => ?_
  have hi1 : i < a1.size := by simpa using hi
  have hi2 : i < a2.size := by rw [← h.1]; exact hi1
  simp only [Array.toList_map, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2, Option.map_some, Option.getD_some]
  have hl := h.2 i
  rw [getElem!_pos _ i hi1, getElem!_pos _ i hi2] at hl
  rcases hl with ⟨h1, -⟩ | ⟨x, y, h1, h2, hxy⟩
  · exfalso
    have := Array.any_eq_false.mp hp i hi1
    rw [h1] at this; simp [Lane.isPoison] at this
  · rw [h1, h2]; exact hxy

theorem la_extract {a1 a2 : Array Lane} (h : LA fm c τ a1 a2) (st en : Nat) :
    LA fm c τ (a1.extract st en) (a2.extract st en) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  by_cases hi : i < (a1.extract st en).size
  · have hi2 : i < (a2.extract st en).size := by simp [Array.size_extract, ← h.1] at hi ⊢; omega
    rw [getElem!_pos _ i hi, getElem!_pos _ i hi2, Array.getElem_extract, Array.getElem_extract]
    have := h.2 (st + i)
    rwa [getElem!_pos _ _ (by simp [Array.size_extract] at hi; omega),
      getElem!_pos _ _ (by simp [Array.size_extract] at hi2; omega)] at this
  · rw [getElem!_neg _ i hi, getElem!_neg _ i (by simp [Array.size_extract, ← h.1] at hi ⊢; omega)]; exact ld_default

theorem any_extract_false {a : Array Lane} (h : a.any Lane.isPoison = false) (st en : Nat) :
    (a.extract st en).any Lane.isPoison = false := by
  rw [Array.any_eq_false] at h ⊢
  intro i hi
  rw [Array.getElem_extract]
  exact h _ (by simp [Array.size_extract] at hi; omega)

theorem la_append {x1 x2 y1 y2 : Array Lane} (hx : LA fm c τ x1 x2) (hy : LA fm c τ y1 y2) :
    LA fm c τ (x1 ++ y1) (x2 ++ y2) := by
  refine ⟨by simp [hx.1, hy.1], fun i => ?_⟩
  by_cases hi : i < x1.size
  · rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp [← hx.1, ← hy.1]; omega),
      Array.getElem_append_left hi, Array.getElem_append_left (by rw [← hx.1]; exact hi)]
    have := hx.2 i
    rwa [getElem!_pos _ i hi, getElem!_pos _ i (by rw [← hx.1]; exact hi)] at this
  · by_cases hi' : i < x1.size + y1.size
    · have hlt1 : i - x1.size < y1.size := by omega
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp [← hx.1, ← hy.1]; omega),
        Array.getElem_append_right (by omega), Array.getElem_append_right (by rw [← hx.1]; omega)]
      have := hy.2 (i - x1.size)
      rw [getElem!_pos y1 (i - x1.size) hlt1, getElem!_pos y2 (i - x1.size) (by rw [← hy.1]; exact hlt1)] at this
      have e : i - x2.size = i - x1.size := by rw [hx.1]
      simp only [e]; exact this
    · rw [getElem!_neg _ i (by simp; omega), getElem!_neg _ i (by simp [← hx.1, ← hy.1]; omega)]; exact ld_default

theorem mma_fold_LA (hn : MmaN fm) (sub : Bool) (ea ec : ElemTy) (m k nn : Nat) (a1 a2 b1 b2 c1 c2 : Array Lane)
    (ha : LA fm c τ a1 a2) (hb : LA fm c τ b1 b2) (hc : LA fm c τ c1 c2)
    (pa : a1.any Lane.isPoison = false) (pb : b1.any Lane.isPoison = false) (pc : c1.any Lane.isPoison = false) :
    ∀ (qs : List Nat) (o1 o2 : Array Lane), LA fm c τ o1 o2 →
      LA fm c τ (qs.foldl (fun (out : Array Lane) q =>
        out ++ ((termModel sub τ).mma ea ec m k nn ((a1.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b1.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c1.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)).map Lane.v) o1)
      (qs.foldl (fun (out : Array Lane) q =>
        out ++ (fm.mma ea ec m k nn ((a2.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b2.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c2.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)).map Lane.v) o2) := by
  intro qs
  induction qs with
  | nil => intro o1 o2 h; exact h
  | cons q qs ih =>
    intro o1 o2 h
    simp only [List.foldl_cons]
    exact ih _ _ (la_append h (mma_lanes hn sub _ _ _ _ _ _ _ _ _ _ _
      (f2_bits (la_extract ha _ _) (any_extract_false pa _ _))
      (f2_bits (la_extract hb _ _) (any_extract_false pb _ _))
      (f2_bits (la_extract hc _ _) (any_extract_false pc _ _))))

theorem la_any {a1 a2 : Array Lane} (h : LA fm c τ a1 a2) : a1.any Lane.isPoison = a2.any Lane.isPoison := by
  cases h1 : a1.any Lane.isPoison <;> cases h2 : a2.any Lane.isPoison <;> try rfl
  · exfalso
    obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp h2
    have := Array.any_eq_false.mp h1 i (by rw [h.1]; exact hi)
    have hl := h.2 i
    rw [getElem!_pos _ i (by rw [h.1]; exact hi), getElem!_pos _ i hi] at hl
    rw [ld_isPoison hl] at this; exact this hp
  · exfalso
    obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp h1
    have := Array.any_eq_false.mp h2 i (by rw [← h.1]; exact hi)
    have hl := h.2 i
    rw [getElem!_pos _ i hi, getElem!_pos _ i (by rw [← h.1]; exact hi)] at hl
    rw [← ld_isPoison hl] at this; exact this hp

/-- `mmaf` on related operands: related results (for float models whose `mma` returns `m * n`). -/
theorem mma_relP (hn : MmaN fm) (sub : Bool) (op : Op) (hop : op.short = "mmaf") (a1 b1 c1 a2 b2 c2 : Tile)
    (ha : TD fm c τ a1 a2) (hb : TD fm c τ b1 b2) (hc : TD fm c τ c1 c2) (rs1 : List Val)
    (hr : pureStep (termModel sub τ) op [.tile a1, .tile b1, .tile c1] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fm op [.tile a2, .tile b2, .tile c2] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  have hpa := la_any ha.2.2
  have hpb := la_any hb.2.2
  have hpc := la_any hc.2.2
  simp only [pureStep, hop, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, List.any_cons,
    List.any_nil, Bool.or_false, Val.tileD] at hr ⊢
  rw [← hpa, ← hpb, ← hpc, ← ha.1, ← hb.1, ← ha.2.1, ← hc.2.1]
  by_cases hp : (a1.lanes.any Lane.isPoison || (b1.lanes.any Lane.isPoison || c1.lanes.any Lane.isPoison)) = true
  · rw [if_pos hp] at hr; rw [if_pos hp]
    simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    refine ⟨_, _, rfl, rfl, hc.1, rfl, by simp [hc.2.2.1], fun i => ?_⟩
    by_cases hi : i < c1.lanes.size
    · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa [← hc.2.2.1] using hi)]
      simp only [Array.getElem_map]; exact Or.inl ⟨rfl, rfl⟩
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa [← hc.2.2.1] using hi)]; exact ld_default
  · rw [if_neg hp] at hr; rw [if_neg hp]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
    obtain ⟨pa, pb, pc⟩ := hp
    split
    next m k _ nn h1 h2 =>
      rw [h1, h2] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      exact ⟨_, _, rfl, rfl, hc.1, rfl, mma_lanes hn sub _ _ _ _ _ _ _ _ _ _ _ (f2_bits ha.2.2 pa) (f2_bits hb.2.2 pb)
        (f2_bits hc.2.2 pc)⟩
    next bt m k _ _ nn h1 h2 =>
      rw [h1, h2] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      exact ⟨_, _, rfl, rfl, hc.1, rfl, mma_fold_LA hn sub _ _ _ _ _ _ _ _ _ _ _ ha.2.2 hb.2.2 hc.2.2 pa pb pc _ _ _
        ⟨rfl, fun _ => by first | exact ld_default | (rw [getElem!_neg _ _ (by simp), getElem!_neg _ _ (by simp)]; exact ld_default)⟩⟩
    next h1 h2 =>
      exfalso
      split at hr
      · next _ _ _ _ e1 e2 => exact h1 _ _ _ _ e1 e2
      · next _ _ _ _ _ _ e1 e2 => exact h2 _ _ _ _ _ _ e1 e2
      · simp [unsup] at hr

theorem tofInt_den (sub : Bool) (e : ElemTy) (v : Int) : Den fm c τ ((termModel sub τ).ofInt e v) (fm.ofInt e v) := by
  simp only [termModel]
  split
  · next k hk => exact .ofInt (look_sound hk)
  · exact .junk

/-- `itof` of an index value (equal in both runs): the term and real conversions are related. -/
theorem itof_rel (sub : Bool) (op : Op) (hop : op.short = "itof") (av : Val) (rs1 : List Val)
    (hr : pureStep (termModel sub τ) op [av] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fm op [av] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
    Except.ok.injEq] at hr ⊢
  subst hr
  refine ⟨_, _, rfl, rfl, rfl, rfl, by simp, fun i => ?_⟩
  by_cases hi : i < av.tileD.lanes.size
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa using hi)]
    simp only [Array.getElem_map]
    cases av.tileD.lanes[i] with
    | v x => exact Or.inr ⟨_, _, rfl, rfl, tofInt_den sub _ _⟩
    | poison => exact Or.inl ⟨rfl, rfl⟩
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa using hi)]; exact ld_default

theorem ofInt64_lt (x : Int) : ofInt 64 x < LIT := by
  have h : ofInt 64 x < 2 ^ 64 := by
    unfold ofInt
    have h1 : x % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
    have h2 : 0 ≤ x % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    omega
  have : (2 : Nat) ^ 64 < LIT := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)
  omega

/-- `fpowi` of data by an index exponent (equal in both runs). -/
theorem fpowi_relP (sub : Bool) (op : Op) (hop : op.short = "fpowi") (x1 x2 : Tile) (hx : TD fm c τ x1 x2) (kv : Val)
    (rs1 : List Val) (hr : pureStep (termModel sub τ) op [.tile x1, kv] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fm op [.tile x2, kv] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  obtain ⟨hxs, hxe, hxl⟩ := hx
  simp only [pureStep, hop, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, pure, Except.pure,
    bind, Except.bind, Except.ok.injEq, tileD_tile] at hr ⊢
  subst hr
  refine ⟨_, _, rfl, rfl, hxs, hxe, by simp [zipLanes, hxl.1], fun i => ?_⟩
  by_cases hi : i < min x1.lanes.size kv.tileD.lanes.size
  · have hi2 : i < min x2.lanes.size kv.tileD.lanes.size := by rw [← hxl.1]; exact hi
    rw [getElem!_pos _ i (by simpa [zipLanes] using hi), getElem!_pos _ i (by simpa [zipLanes] using hi2)]
    simp only [zipLanes, Array.getElem_map, Array.getElem_zip]
    have hl := hxl.2 i
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by rw [← hxl.1]; omega)] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨a1, a2, h1, h2, ha⟩
    · rw [h1, h2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [h1, h2, ← hxe]
      cases kv.tileD.lanes[i] with
      | poison => exact Or.inl ⟨rfl, rfl⟩
      | v b =>
        exact Or.inr ⟨_, _, rfl, rfl, tarith_den sub _ _ (.cons ha (.cons (.lit (ofInt64_lt _)) .nil))⟩
  · rw [getElem!_neg _ i (by simpa [zipLanes] using hi), getElem!_neg _ i (by simpa [zipLanes, ← hxl.1] using hi)]
    exact ld_default

/-- `select` on data: an index condition (equal in both runs) picks lanes of related operands. -/
theorem select_rel (sub : Bool) (hsub : sub = fm.strictUB) (op : Op) (hop : op.short = "select") (cv : Val)
    (x1 x2 y1 y2 : Tile) (hx : TD fm c τ x1 x2) (hy : TD fm c τ y1 y2) (rs1 : List Val)
    (hr : pureStep (termModel sub τ) op [cv, .tile x1, .tile y1] = .ok rs1) :
    ∃ u1 u2, rs1 = [.tile u1] ∧ pureStep fm op [cv, .tile x2, .tile y2] = .ok [.tile u2] ∧ TD fm c τ u1 u2 := by
  have hirr : op.short ∈ irrOps := by rw [hop]; simp [irrOps]
  rw [pureStep_irrel _ fm (by rw [hsub]; rfl) _ _ hirr] at hr
  obtain ⟨hxs, hxe, hxl⟩ := hx
  obtain ⟨hys, hye, hyl⟩ := hy
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, pure, Except.pure,
    bind, Except.bind, tileD_tile] at hr ⊢
  by_cases h1 : cv.tileD.lanes.size = 1
  · rw [if_pos h1] at hr ⊢
    cases hl : cv.tileD.lanes[0]! with
    | poison =>
      rw [hl] at hr
      dsimp only at hr ⊢
      simp only [Except.ok.injEq] at hr; subst hr
      refine ⟨_, _, rfl, rfl, hxs, hxe, by simp [hxl.1], fun i => ?_⟩
      by_cases hi : i < x1.lanes.size
      · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa [← hxl.1] using hi)]
        simp only [Array.getElem_map]; exact Or.inl ⟨rfl, rfl⟩
      · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa [← hxl.1] using hi)]; exact ld_default
    | v b =>
      rw [hl] at hr
      dsimp only at hr ⊢
      simp only [Except.ok.injEq] at hr; subst hr
      by_cases hbit : (b % 2 == 1) = true
      · simp only [hbit, if_true]; exact ⟨_, _, rfl, rfl, hxs, hxe, hxl⟩
      · simp only [hbit, Bool.false_eq_true, if_false]; exact ⟨_, _, rfl, rfl, hys, hye, hyl⟩
  · rw [if_neg h1] at hr ⊢
    simp only [Except.ok.injEq] at hr; subst hr
    refine ⟨_, _, rfl, rfl, hxs, hxe, by simp [hxl.1], fun i => ?_⟩
    by_cases hi : i < x1.lanes.size
    · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa [← hxl.1] using hi)]
      simp only [Array.getElem_map, Array.getElem_range]
      cases hc : cv.tileD.lanes[i]! with
      | poison => exact Or.inl ⟨rfl, rfl⟩
      | v b =>
        by_cases hbit : (b % 2 == 1) = true
        · simp only [hbit, if_true]; exact hxl.2 i
        · simp only [hbit, Bool.false_eq_true, if_false]; exact hyl.2 i
    · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa [← hxl.1] using hi)]; exact ld_default

/-- A constant whose lanes are literals (checked by evaluation). -/
def smallConst (s : Sig) : Bool :=
  match constStep s.toOp with
  | .ok [.tile t] => (List.range t.lanes.size).all fun i => decide (t.lanes[i]!.bits < LIT)
  | _ => false

theorem smallConst_sound (fm : FloatModel) (s : Sig) (hc : s.toOp.short = "constant") (h : smallConst s = true) :
    ∃ t, pureStep fm s.toOp [] = .ok [.tile t] ∧ SmallT t := by
  unfold smallConst at h
  split at h
  · rename_i t ht
    refine ⟨t, by simp only [pureStep, hc]; exact ht, fun i x hx => ?_⟩
    by_cases hi : i < t.lanes.size
    · have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
      rw [hx] at this; exact of_decide_eq_true this
    · rw [getElem!_neg _ i hi] at hx; cases hx; exact LIT_pos
  · cases h

/-! #### Reductions -/

/-- A hex literal digit. -/
def hexc (c : Char) : Bool := c.isDigit || (c ≥ 'a' && c ≤ 'f') || (c ≥ 'A' && c ≤ 'F')

/-- A hex literal of at most 16 digits (such as `0xFF800000`, an f32 -inf identity). -/
def hexOK (t : String) : Bool :=
  (t.startsWith "0x" || t.startsWith "0X") && decide ((t.drop 2).toString.toList.length ≤ 16) &&
    (t.drop 2).toString.toList.all hexc

/-- An identity literal whose bit pattern is a literal (below `LIT`) for every element type. -/
def idOK (t : String) : Bool :=
  hexOK t ||
  !(t.startsWith "0x" || t.startsWith "0X") && (match t.toInt? with | none => true | some v => decide (0 ≤ v ∧ v < 2 ^ 60))

def hexStep (acc : Nat) (c : Char) : Nat :=
  acc * 16 + (if c.isDigit then c.toNat - '0'.toNat else if c ≥ 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else c.toNat - 'A'.toNat + 10)

theorem char_le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  show a.val ≤ b.val ↔ _
  rw [UInt32.le_iff_toNat_le]; rfl

theorem hexStep_digit {c : Char} (h : hexc c = true) :
    (if c.isDigit then c.toNat - '0'.toNat else if c ≥ 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else c.toNat - 'A'.toNat + 10) < 16 := by
  have e0 : ('0' : Char).toNat = 48 := rfl
  have e9 : ('9' : Char).toNat = 57 := rfl
  have ea : ('a' : Char).toNat = 97 := rfl
  have ef : ('f' : Char).toNat = 102 := rfl
  have eA : ('A' : Char).toNat = 65 := rfl
  have eF : ('F' : Char).toNat = 70 := rfl
  have v0 : ('0' : Char).val.toNat = 48 := rfl
  have v9 : ('9' : Char).val.toNat = 57 := rfl
  have hv : c.toNat = c.val.toNat := rfl
  simp only [hexc, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, char_le,
    UInt32.le_iff_toNat_le] at h
  by_cases hd : c.isDigit = true
  · rw [if_pos hd]
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hd
    omega
  · rw [if_neg hd]
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, not_and, Nat.not_le] at hd
    by_cases ha : (c ≥ 'a' && c ≤ 'f') = true
    · rw [if_pos ha]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, char_le] at ha
      omega
    · rw [if_neg ha]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, char_le, not_and, Nat.not_le] at ha
      omega

theorem hex_fold_lt : ∀ (l : List Char) (acc : Nat), l.all hexc = true →
    l.foldl hexStep acc < (acc + 1) * 16 ^ l.length
  | [], acc, _ => by simp
  | c :: l, acc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hd := hexStep_digit h.1
    have ih := hex_fold_lt l (hexStep acc c) h.2
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    refine Nat.lt_of_lt_of_le ih ?_
    have : hexStep acc c + 1 ≤ (acc + 1) * 16 := by unfold hexStep; omega
    calc (hexStep acc c + 1) * 16 ^ l.length ≤ ((acc + 1) * 16) * 16 ^ l.length := Nat.mul_le_mul_right _ this
      _ = (acc + 1) * (16 ^ l.length * 16) := by rw [Nat.mul_assoc, Nat.mul_comm 16]

/-- Every decoded literal is below `2 ^ 64`, hence a literal. -/
theorem literalBits_lt' (e : ElemTy) (t : String) : (literalBits e t).getD 0 < LIT := by
  have h64 : (2 : Nat) ^ 64 < LIT := by unfold LIT; exact Nat.pow_lt_pow_right (by decide) (by decide)
  unfold literalBits
  cases literalRaw e t with
  | none => simp; exact LIT_pos
  | some v => simp only [Option.map_some, Option.getD_some]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 64)) h64

theorem hex_lt (e : ElemTy) (t : String) (_h : hexOK t = true) : (literalBits e t).getD 0 < LIT :=
  literalBits_lt' e t

theorem literalBits_lt (e : ElemTy) (t : String) (_h : idOK t = true) : (literalBits e t).getD 0 < LIT :=
  literalBits_lt' e t

theorem relP_order_canon {R : α → β → Prop} {n : Nat} {k1 : List Nat → Eff α} {k2 : List Nat → Eff β}
    (ho : ∀ k m, o1.orderOf k m = List.range m)
    (h : ∀ l2, l2.Perm (List.range n) → RelP fm c τ o1 o2 R (k1 (List.range n)) (k2 l2)) :
    RelP fm c τ o1 o2 R (.order n k1) (.order n k2) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [ho] at h1
  exact h (o2.orderOf s2.nreduce n) (orderOf_perm _ _ _) { s1 with nreduce := s1.nreduce + 1 } { s2 with nreduce := s2.nreduce + 1 }
    ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, by simp [hs.nreduce], hs.tr, hs.attr⟩ ⟨fun x => hm.1 x, hm.2⟩ a1 s1' h1

/-- The lane a single-operand float reduction leaves: poison when any lane was, else the left fold
of the float call over the bits, in the order of the elements. -/
theorem fold_lane_gen (fm' : FloatModel) (n : String) :
    ∀ (es : List (List Val)) (l : Lane) (e : ElemTy),
      laneOf [es.foldl (redStep fm' n) (.tile ⟨[], e, #[l]⟩)][0]? =
        if (l.isPoison || es.any fun x => (x[0]!).tileD.lanes[0]!.isPoison) then .poison
        else .v ((es.map fun x => (x[0]!).tileD.lanes[0]!.bits).foldl (fun a y => fm'.arith n e [a, y]) l.bits) := by
  intro es
  induction es with
  | nil =>
    intro l e
    cases l <;> simp [laneOf, Lane.isPoison, Lane.bits]
  | cons x es ih =>
    intro l e
    simp only [List.foldl_cons]
    have hstep : redStep fm' n (.tile ⟨[], e, #[l]⟩) x = .tile ⟨[], e, #[if (l.isPoison || (x[0]!).tileD.lanes[0]!.isPoison) then .poison
        else .v (fm'.arith n e [l.bits, (x[0]!).tileD.lanes[0]!.bits])]⟩ := by
      simp only [redStep, floatLanes, tileD_tile, List.getElem!_cons_zero]
      congr 2
      simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
      apply Array.ext (by simp)
      intro i h1 h2
      have : i = 0 := by simp at h1; omega
      subst this
      simp
    rw [hstep, ih]
    simp only [List.any_cons, List.map_cons, List.foldl_cons]
    cases l with
    | poison => simp [Lane.isPoison]
    | v b =>
      cases hx : (x[0]!).tileD.lanes[0]! with
      | poison => simp [Lane.isPoison]
      | v bx => simp [Lane.isPoison, Lane.bits]

theorem relP_order_bind {R : α → β → Prop} {n : Nat} {f1 : List Nat → Eff α} {f2 : List Nat → Eff β}
    (ho : ∀ k m, o1.orderOf k m = List.range m)
    (h : ∀ l2, l2.Perm (List.range n) → RelP fm c τ o1 o2 R (f1 (List.range n)) (f2 l2)) :
    RelP fm c τ o1 o2 R ((Eff.order n Eff.ret : Eff (List Nat)) >>= f1) ((Eff.order n Eff.ret : Eff (List Nat)) >>= f2) :=
  relP_order_canon (k1 := fun l => f1 l) (k2 := fun l => f2 l) ho h

theorem la_list_map {N : Nat} {f g : Nat → Lane} (h : ∀ p, LD fm c τ (f p) (g p)) :
    LA fm c τ ((List.range N).map f).toArray ((List.range N).map g).toArray := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases hi : i < N
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i (by simpa using hi)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    exact h i
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i (by simpa using hi)]; exact ld_default

theorem any_perm_range {l : List Nat} {n : Nat} (hp : l.Perm (List.range n)) (P : Nat → Bool) :
    l.any P = (List.range n).any P := by
  cases h1 : l.any P <;> cases h2 : (List.range n).any P <;> try rfl
  · obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h2
    have := List.any_eq_false.mp h1 x (hp.mem_iff.mpr hx); simp_all
  · obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h1
    have := List.any_eq_false.mp h2 x (hp.mem_iff.mp hx); simp_all

/-- One output lane of a reduction: the term run's canonical fold against the real run's fold in
the order `l2`, over related lanes. -/
theorem fold_ld (sub : Bool) (n : String) (e : ElemTy) (b : Nat) (hb : b < LIT) (len : Nat) (g1 g2 : Nat → Lane)
    (hg : ∀ k, LD fm c τ (g1 k) (g2 k)) (l2 : List Nat) (p2 : l2.Perm (List.range len)) :
    LD fm c τ
      (if (List.range len).any (fun k => (g1 k).isPoison) then .poison
        else .v (((List.range len).map fun k => (g1 k).bits).foldl (fun a y => (termModel sub τ).arith n e [a, y]) b))
      (if l2.any (fun k => (g2 k).isPoison) then .poison
        else .v ((l2.map fun k => (g2 k).bits).foldl (fun a y => fm.arith n e [a, y]) b)) := by
  have hany : l2.any (fun k => (g2 k).isPoison) = (List.range len).any (fun k => (g1 k).isPoison) := by
    rw [any_perm_range p2]
    congr 1; funext k; exact (ld_isPoison (hg k)).symm
  by_cases h : (List.range len).any (fun k => (g1 k).isPoison) = true
  · rw [if_pos h, if_pos (by rw [hany]; exact h)]; exact Or.inl ⟨rfl, rfl⟩
  · rw [if_neg h, if_neg (by rw [hany]; exact h)]
    refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
    have hF : F2 (Den fm c τ) ((List.range len).map fun k => (g1 k).bits) ((List.range len).map fun k => (g2 k).bits) := by
      refine f2_of_getElem! (by simp) fun i hi => ?_
      have hi' : i < len := by simpa using hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some, Option.getD_some]
      have hnp : (g1 i).isPoison = false := by
        cases hq : (g1 i).isPoison
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi', hq⟩) h
      rcases hg i with ⟨h1, _⟩ | ⟨x, y, h1, h2, hxy⟩
      · rw [h1] at hnp; cases hnp
      · rw [h1, h2]; exact hxy
    have hfold := Den.fold (fm := fm) (c := c) (τ := τ) (n := n) (e := e) hb hF (σ := l2) (by simpa using p2)
    have e2 : foldR fm n e b ((List.range len).map fun k => (g2 k).bits) l2 =
        (l2.map fun k => (g2 k).bits).foldl (fun a y => fm.arith n e [a, y]) b := by
      unfold foldR
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk' : k < len := List.mem_range.mp (p2.mem_iff.mp hk)
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk']
    rw [e2] at hfold
    have e1 : (termModel sub τ).arith = tArith (look τ) := rfl
    rw [e1]
    unfold foldT at hfold
    exact hfold

/-- `reduce` with one data operand and one float combiner: the term run's canonical-order fold and
the real run's fold in the oracle's order are related (`Den.fold`), lane by lane. -/
theorem reduce_relP (sub : Bool) (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (hok : (reduceIds op).all idOK = true) (ho : ∀ k m, o1.orderOf k m = List.range m)
    (t1 t2 : Tile) (ht : TD fm c τ t1 t2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStep (termModel sub τ) n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStep fm n acc [x]])) :
    RelP fm c τ o1 o2 (fun r1 r2 => ∃ u1 u2, r1 = [.tile u1] ∧ r2 = [.tile u2] ∧ TD fm c τ u1 u2)
      (reduceRun op [.tile t1] comb1) (reduceRun op [.tile t2] comb2) := by
  obtain ⟨hsh, hel, hla⟩ := ht
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  have hidok : idOK id = true := by rw [hids] at hok; simp only [List.all_cons, Bool.and_eq_true] at hok; exact hok.1
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero, tileD_tile]
  rw [← hsh, ← hel]
  refine relP_order_bind ho fun l2 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb1 _ n hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_red comb2 _ n hc2 _ _ (hlen _ _))]
  refine relP_pure ?_
  simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, reduceOut, List.getElem!_cons_zero, List.map_map]
  refine ⟨_, _, rfl, rfl, rfl, hel, la_list_map fun p => ?_⟩
  simp only [Function.comp, scalarTile]
  rw [fold_lane_gen, fold_lane_gen]
  simp only [List.any_map, List.map_map, Function.comp, List.getElem!_cons_zero, tileD_tile, Lane.isPoison,
    Bool.false_or]
  -- the same poison flag on both sides (the order is a permutation)
  have hpz : ∀ k, (t1.lanes[flatten t1.shape ((unflatten (t1.shape.eraseIdx ((attrV op "dim").map numbersIn |>.bind List.head? |>.getD 0 |>.toNat)) p).insertIdx
      ((attrV op "dim").map numbersIn |>.bind List.head? |>.getD 0 |>.toNat) k)]!).isPoison =
      (t2.lanes[flatten t1.shape ((unflatten (t1.shape.eraseIdx ((attrV op "dim").map numbersIn |>.bind List.head? |>.getD 0 |>.toNat)) p).insertIdx
      ((attrV op "dim").map numbersIn |>.bind List.head? |>.getD 0 |>.toNat) k)]!).isPoison := fun k => ld_isPoison (hla.2 _)
  exact fold_ld sub n t1.elem _ (literalBits_lt _ _ hidok) _ _ _ (fun k => by rw [hsh]; exact hla.2 _) l2 p2

/-! #### Memory operations -/

theorem memStep_load_eq (fmA fmB : FloatModel) (s : Sig) (hw : memWeak s = true) (h : s.toOp.short = "load_view_tko")
    (vs : List Val) : memStep fmA s.toOp vs = memStep fmB s.toOp vs := by
  have hwk : isWeakOp s.toOp = true := by simp only [memWeak, Bool.and_eq_true] at hw; exact hw.1
  unfold memStep; simp only [h, hwk, if_true]

theorem memStep_load_relP (sub : Bool) (h1r : o1.read = none) (h2r : o2.read = none) (hu : ∀ k, o1.unspec k = J)
    (s : Sig) (hw : memWeak s = true) (h : s.toOp.short = "load_view_tko") (vs : List Val) :
    RelP fm c τ o1 o2 (LoadR fm c τ) (memStep (termModel sub τ) s.toOp vs) (memStep fm s.toOp vs) := by
  rw [memStep_load_eq (termModel sub τ) fm s hw h]
  have hwk : isWeakOp s.toOp = true := by simp only [memWeak, Bool.and_eq_true] at hw; exact hw.1
  unfold memStep; simp only [h, hwk, if_true]
  exact loadViewStep_relP h1r h2r hu _ _ _ _ _

theorem memStep_store_relP (sub : Bool) (s : Sig) (hw : memWeak s = true) (h : s.toOp.short = "store_view_tko")
    (hs : seg1 (segsOf s.toOp) = true) (t1 t2 : Tile) (ht : TD fm c τ t1 t2) (tl : List Val) :
    RelP fm c τ o1 o2 (· = ·) (memStep (termModel sub τ) s.toOp (.tile t1 :: tl)) (memStep fm s.toOp (.tile t2 :: tl)) := by
  have hwk : isWeakOp s.toOp = true := by simp only [memWeak, Bool.and_eq_true] at hw; exact hw.1
  obtain ⟨r, hr⟩ := seg1_eq hs
  unfold memStep
  simp only [h, hwk, if_true, hr, splitSegs_1, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero, Val.tileD]
  exact storeViewStep_relP _ _ _ _ _ _ ht.2.2

/-! ### The parametricity check -/

def lvBind (L : Nat → Nat) (res n : Nat) (ls : List Nat) : Nat → Nat :=
  fun a => if res ≤ a ∧ a < res + n then ls.getD (a - res) 0 else L a

/-- Level of a loop-carried value: index values stay equal, everything else is data. -/
def promote (l : Nat) : Nat := if l = 0 then 0 else 2

/-- `a` fits where `b` is expected: the same level, or data where a constant or data is. -/
def levelLe (a b : Nat) : Bool := a == b || (b == 2 && 1 ≤ a)

/-- Operand segments of a pointer store: one pointer, one value, then mask and token. -/
def seg11 : List Nat → Bool
  | 1 :: 1 :: _ => true
  | _ => false

theorem seg11_eq {l : List Nat} (h : seg11 l = true) : ∃ r, l = 1 :: 1 :: r := by
  unfold seg11 at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- Kernels whose content-dependent values (level 2) are only moved, passed to float operations
and stored, and never decide control or addresses. Returns the levels of the block's results.
Branches on index values and weak pointer stores are covered (branches on data, `loop` and
memory operations other than weak view loads and stores and pointer stores are not). -/
def pchk (mm : Bool) : STree → (Nat → Nat) → Option (List Nat)
  | .done _ as, L => some (as.map L)
  | .bid _ res k, L => pchk mm k (lvBind L res 3 [0, 0, 0])
  | .mov srcs res k, L => pchk mm k (lvBind L res srcs.length (srcs.map L))
  | .pure s args res n k, L =>
    if s.toOp.short == "constant" && args.isEmpty && n == 1 && smallConst s then pchk mm k (lvBind L res 1 [1])
    else if moveOps.contains s.toOp.short && args.length == 1 && (args.map L).all (· == 1) && n == 1 then
      pchk mm k (lvBind L res 1 [1])
    else if s.toOp.short == "select" && args.length == 3 && (args.map L).getD 0 0 ≤ 1 &&
        ((args.map L).drop 1).all (· == 1) && n == 1 then
      pchk mm k (lvBind L res 1 [1])
    else if (args.map L).all (· ≤ 1) && irrOps.contains s.toOp.short then pchk mm k (lvBind L res n (List.replicate n 0))
    else if moveOps.contains s.toOp.short && args.length == 1 && (args.map L).all (1 ≤ ·) && n == 1 then
      pchk mm k (lvBind L res 1 [2])
    else if floatOpNames.contains s.toOp.short && (args.map L).all (1 ≤ ·) && n == 1 then pchk mm k (lvBind L res 1 [2])
    else if s.toOp.short == "select" && args.length == 3 && (args.map L).getD 0 0 ≤ 1 && ((args.map L).drop 1).all (1 ≤ ·) &&
        n == 1 then pchk mm k (lvBind L res 1 [2])
    else if s.toOp.short == "ftof" && args.length == 1 && (args.map L).all (1 ≤ ·) && n == 1 then pchk mm k (lvBind L res 1 [2])
    else if mm && s.toOp.short == "mmaf" && args.length == 3 && (args.map L).all (1 ≤ ·) && n == 1 then
      pchk mm k (lvBind L res 1 [2])
    else if s.toOp.short == "itof" && args.length == 1 && (args.map L).all (· ≤ 1) && n == 1 then pchk mm k (lvBind L res 1 [2])
    else if s.toOp.short == "fpowi" && args.length == 2 && 1 ≤ (args.map L).getD 0 0 && (args.map L).getD 1 0 ≤ 1 && n == 1 then
      pchk mm k (lvBind L res 1 [2])
    else none
  | .mem s args res n k, L =>
    if memWeak s && s.toOp.short == "load_view_tko" && (args.map L).all (· ≤ 1) && n == 2 then
      pchk mm k (lvBind L res 2 [2, 0])
    else if memWeak s && s.toOp.short == "store_view_tko" && seg1 (segsOf s.toOp) && 1 ≤ (args.map L).getD 0 0 &&
        ((args.map L).drop 1).all (· ≤ 1) && n == 1 then
      pchk mm k (lvBind L res 1 [0])
    else if memWeak s && s.toOp.short == "store_ptr_tko" && seg11 (segsOf s.toOp) && (args.map L).getD 0 0 ≤ 1 &&
        1 ≤ (args.map L).getD 1 0 && ((args.map L).drop 2).all (· ≤ 1) && n == 1 then
      pchk mm k (lvBind L res 1 [0])
    else none
  | .ite c t e, L =>
    if L c ≤ 1 then
      match pchk mm t L, pchk mm e L with
      | some a, some b => if a == b then some a else none
      | _, _ => none
    else none
  | .loop _ lb ub st init iv body res n k, L =>
    if L lb ≤ 1 && L ub ≤ 1 && L st ≤ 1 then
      match pchk mm body (lvBind L iv (init.length + 1) (0 :: (init.map L).map promote)) with
      | some ys =>
        if ys.length == init.length && (List.zip ys ((init.map L).map promote)).all (fun p => levelLe p.1 p.2) then
          pchk mm k (lvBind L res n ((init.map L).map promote))
        else none
      | none => none
    else none
  | .red s args bargs body res k, L =>
    if redOK s args bargs body && (reduceIds s.toOp).all idOK && (args.map L).all (1 ≤ ·) then
      pchk mm k (lvBind L res 1 [2])
    else none
  | _, _ => none

theorem er_bindP {L : Nat → Nat} {ν1 ν2 : AEnv} (h : ER fm c τ L ν1 ν2) {ls : List Nat} {vs1 vs2 : List Val}
    (res n : Nat) (h1 : vs1.length = n) (h2 : vs2.length = n)
    (hv : ∀ i, i < n → VL fm c τ (ls.getD i 0) (vs1.getD i default) (vs2.getD i default)) :
    ER fm c τ (lvBind L res n ls) (bindN ν1 res vs1) (bindN ν2 res vs2) := by
  intro a
  rw [bindN_apply, bindN_apply]
  simp only [lvBind]
  by_cases ha : res ≤ a ∧ a < res + n
  · rw [if_pos ha, if_pos (by omega), if_pos (by omega)]
    exact hv _ (by omega)
  · rw [if_neg ha, if_neg (by omega), if_neg (by omega)]
    exact h a

theorem map_eq_of_le1 {L : Nat → Nat} {ν1 ν2 : AEnv} (h : ER fm c τ L ν1 ν2) {args : List Nat}
    (hl : (args.map L).all (· ≤ 1) = true) : args.map ν1.get = args.map ν2.get := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
    have ha := h a
    have e : ν1 a = ν2 a := by
      rcases hla : L a with _ | _ | k
      · rw [hla] at ha; exact ha
      · rw [hla] at ha; exact ha.1
      · omega
    simp only [AEnv.get, e, ih hl.2]

theorem f2_args {L : Nat → Nat} {ν1 ν2 : AEnv} (h : ER fm c τ L ν1 ν2) {args : List Nat}
    (hl : (args.map L).all (1 ≤ ·) = true) :
    F2 (TD fm c τ) ((args.map ν1.get).map Val.tileD) ((args.map ν2.get).map Val.tileD) := by
  induction args with
  | nil => exact .nil
  | cons a as ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
    obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (h a) hl.1
    simp only [AEnv.get, e1, e2, Val.tileD]
    exact .cons ht (ih hl.2)

/-! ### The relational execution theorem -/

theorem relP_pureNode {T : FloatModel} {cx : Ctx} {s : Sig} {args : List Nat} {res n : Nat} {k : STree} {ν1 ν2 : AEnv}
    {R : SCtrl × List Val → SCtrl × List Val → Prop}
    (h : ∀ rs1, pureStep T s.toOp (args.map ν1.get) = .ok rs1 → rs1.length = n →
      ∃ rs2, pureStep fm s.toOp (args.map ν2.get) = .ok rs2 ∧ rs2.length = n ∧
        RelP fm c τ o1 o2 R (exec T cx k (bindN ν1 res rs1)) (exec fm cx k (bindN ν2 res rs2))) :
    RelP fm c τ o1 o2 R (exec T cx (.pure s args res n k) ν1) (exec fm cx (.pure s args res n k) ν2) := by
  intro s1 s2 hs hm a1 s1' h1
  simp only [exec] at h1 ⊢
  split at h1
  · rename_i rs1 hrs1
    split at h1
    · rename_i hlen
      obtain ⟨rs2, hrs2, hlen2, hk⟩ := h rs1 hrs1 hlen
      rw [hrs2]; simp only [hlen2, if_true]
      exact hk s1 s2 hs hm a1 s1' h1
    · simp [handle] at h1
  · simp [handle] at h1

theorem relP_memNode {T : FloatModel} {cx : Ctx} {s : Sig} {args : List Nat} {res n : Nat} {k : STree} {ν1 ν2 : AEnv}
    {R : SCtrl × List Val → SCtrl × List Val → Prop} {Q : List Val → List Val → Prop}
    (hm : RelP fm c τ o1 o2 Q (memStep T s.toOp (args.map ν1.get)) (memStep fm s.toOp (args.map ν2.get)))
    (h : ∀ rs1 rs2, Q rs1 rs2 → rs1.length = n → rs2.length = n ∧
        RelP fm c τ o1 o2 R (exec T cx k (bindN ν1 res rs1)) (exec fm cx k (bindN ν2 res rs2))) :
    RelP fm c τ o1 o2 R (exec T cx (.mem s args res n k) ν1) (exec fm cx (.mem s args res n k) ν2) := by
  simp only [exec]
  refine relP_bind hm fun rs1 rs2 hq => ?_
  by_cases hl : rs1.length = n
  · obtain ⟨hl2, hk⟩ := h rs1 rs2 hq hl
    simp only [hl, hl2, if_true]; exact hk
  · simp only [hl, if_false]; exact relP_ub

theorem contains_mem {l : List String} {a : String} (h : l.contains a = true) : a ∈ l := by simpa using h

theorem getD_replicate0 (n i : Nat) : (List.replicate n 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

/-- Related result lists at the given levels. -/
def VLs (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (ls : List Nat) (vs1 vs2 : List Val) : Prop :=
  vs1.length = ls.length ∧ vs2.length = ls.length ∧ ∀ i, i < ls.length → VL fm c τ (ls.getD i 0) (vs1.getD i default) (vs2.getD i default)

/-- Related block results: the same control, related values. -/
def ORP (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (ls : List Nat) (r1 r2 : SCtrl × List Val) : Prop :=
  r1.1 = r2.1 ∧ VLs fm c τ ls r1.2 r2.2

theorem vls_map {L : Nat → Nat} {ν1 ν2 : AEnv} (h : ER fm c τ L ν1 ν2) (as : List Nat) :
    VLs fm c τ (as.map L) (as.map ν1.get) (as.map ν2.get) := by
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  have hi' : i < as.length := by simpa using hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    Option.getD_some, AEnv.get]
  exact h _

theorem vl_mono {a b : Nat} {v1 v2 : Val} (h : VL fm c τ a v1 v2) (hab : levelLe a b = true) : VL fm c τ b v1 v2 := by
  simp only [levelLe, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hab
  rcases hab with rfl | ⟨rfl, ha⟩
  · exact h
  · exact vl_data h ha

theorem vl_promote {a : Nat} {v1 v2 : Val} (h : VL fm c τ a v1 v2) : VL fm c τ (promote a) v1 v2 := by
  unfold promote
  split
  · rename_i ha; subst ha; exact h
  · exact vl_data h (by omega)

theorem vls_promote {ls : List Nat} {vs1 vs2 : List Val} (h : VLs fm c τ ls vs1 vs2) : VLs fm c τ (ls.map promote) vs1 vs2 := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i hi => ?_⟩
  have hi' : i < ls.length := by simpa using hi
  have := vl_promote (h.2.2 i hi')
  simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi'] using this

theorem vls_mono {ys cl : List Nat} {vs1 vs2 : List Val} (h : VLs fm c τ ys vs1 vs2) (hl : ys.length = cl.length)
    (hle : (List.zip ys cl).all (fun p => levelLe p.1 p.2) = true) : VLs fm c τ cl vs1 vs2 := by
  refine ⟨by rw [h.1, hl], by rw [h.2.1, hl], fun i hi => ?_⟩
  have hi' : i < ys.length := by omega
  have hz := List.all_eq_true.mp hle (ys[i], cl[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
  have := vl_mono (h.2.2 i hi') (by simpa [List.getD_eq_getElem?_getD, hi'] using hz)
  simpa [List.getD_eq_getElem?_getD, hi, hi'] using this

theorem loopIter_relP (b1 b2 : Int → List Val → M (SCtrl × List Val)) (cl : List Nat) (stp hi maxv : Int)
    (hb : ∀ iv cs1 cs2, VLs fm c τ cl cs1 cs2 → RelP fm c τ o1 o2 (ORP fm c τ cl) (b1 iv cs1) (b2 iv cs2)) :
    ∀ n iv cs1 cs2, VLs fm c τ cl cs1 cs2 →
      RelP fm c τ o1 o2 (VLs fm c τ cl) (loopIter b1 stp hi maxv n iv cs1) (loopIter b2 stp hi maxv n iv cs2) := by
  intro n
  induction n with
  | zero => intro iv cs1 cs2 h; exact relP_pure h
  | succ n ih =>
    intro iv cs1 cs2 h
    simp only [loopIter]
    split
    · exact relP_pure h
    · refine relP_tick (relP_bind (hb iv cs1 cs2 h) fun r1 r2 hr => ?_)
      obtain ⟨c1, vs1⟩ := r1
      obtain ⟨c2, vs2⟩ := r2
      obtain ⟨hc, hv⟩ := hr
      simp only at hc hv
      subst hc
      cases c1 with
      | cont =>
        simp only
        split
        · exact relP_bind (R := fun _ _ : Unit => True) relP_ub fun _ _ _ => ih _ _ _ hv
        · first
          | exact ih _ _ _ hv
          | exact relP_bind (relP_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih _ _ _ hv
      | _ => exact relP_ub

theorem vls_get {ls : List Nat} {vs1 vs2 : List Val} (h : VLs fm c τ ls vs1 vs2) :
    ∀ i, i < ls.length → VL fm c τ (ls.getD i 0) (vs1.getD i default) (vs2.getD i default) := h.2.2

theorem vl_eq {l : Nat} {v1 v2 : Val} (h : VL fm c τ l v1 v2) (hl : l ≤ 1) : v1 = v2 := by
  rcases l with _ | _ | l
  · exact h
  · exact h.1
  · omega

theorem exec_relP (sub : Bool) (hsub : sub = fm.strictUB) (h1r : o1.read = none) (h2r : o2.read = none)
    (hu : ∀ k, o1.unspec k = J) (ho : ∀ k m, o1.orderOf k m = List.range m) (mm : Bool) (hmm : mm = true → MmaN fm)
    (cx : Ctx) :
    ∀ (t : STree) (L : Nat → Nat) (outs : List Nat), pchk mm t L = some outs → ∀ ν1 ν2, ER fm c τ L ν1 ν2 →
      RelP fm c τ o1 o2 (ORP fm c τ outs) (exec (termModel sub τ) cx t ν1) (exec fm cx t ν2) := by
  intro t
  induction t with
  | done ctl as =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk, Option.some.injEq] at hp; subst hp
    simp only [exec]; exact relP_pure ⟨rfl, vls_map hν as⟩
  | bid g res k ih =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    simp only [exec]
    refine ih _ _ hp _ _ (er_bindP hν res 3 (by cases g <;> rfl) (by cases g <;> rfl) fun i hi => ?_)
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  | mov srcs res k ih =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    simp only [exec]
    refine ih _ _ hp _ _ (er_bindP hν res srcs.length (by simp) (by simp) fun i hi => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, AEnv.get]
    exact hν _
  | pure s args res n k ih =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    apply relP_pureNode
    intro rs1 hr1 hlen
    by_cases hc : (s.toOp.short == "constant" && args.isEmpty && n == 1 && smallConst s) = true
    · rw [if_pos hc] at hp
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
      obtain ⟨⟨⟨hcn, hargs⟩, hn⟩, hsc⟩ := hc
      subst hargs hn
      obtain ⟨t, ht, hst⟩ := smallConst_sound fm s hcn hsc
      have hirr : s.toOp.short ∈ irrOps := by rw [hcn]; simp [irrOps]
      have ht1 : pureStep (termModel sub τ) s.toOp [] = .ok [.tile t] := by
        rw [pureStep_irrel _ fm (by rw [hsub]; rfl) _ _ hirr]; exact ht
      simp only [List.map_nil] at hr1 ⊢
      rw [ht1] at hr1; cases hr1
      refine ⟨_, ht, rfl, ih _ _ hp _ _ (er_bindP hν res 1 rfl rfl fun i hi => ?_)⟩
      match i, hi with
      | 0, _ => exact ⟨rfl, t, rfl, hst⟩
    · rw [if_neg hc] at hp
      by_cases hmc : (moveOps.contains s.toOp.short && args.length == 1 && (args.map L).all (· == 1) && n == 1) = true
      · rw [if_pos hmc] at hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hmc
        obtain ⟨⟨⟨hmo, hal⟩, hlv⟩, hn⟩ := hmc
        match args, hal, hlv with
        | [a], _, hlv =>
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hlv
          have ha := hν a
          rw [hlv] at ha
          obtain ⟨hae, t, hat, hst⟩ := ha
          have hirr : s.toOp.short ∈ irrOps := by
            have := contains_mem hmo; simp only [moveOps, List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with h | h | h <;> rw [h] <;> simp [irrOps]
          have hr2 : pureStep fm s.toOp ([a].map ν2.get) = .ok rs1 := by
            rw [← map_eq_of_le1 hν (by simp [hlv]), ← pureStep_irrel (termModel sub τ) fm (by rw [hsub]; rfl) _ _ hirr]
            exact hr1
          simp only [List.map_cons, List.map_nil, AEnv.get, hat] at hr1
          obtain ⟨u, rfl, hsu⟩ := move_small _ s.toOp (contains_mem hmo) t hst rs1 hr1
          refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) (by simp [← hn]) fun i hi => ?_)⟩
          match i, hi with
          | 0, _ => exact ⟨rfl, u, rfl, hsu⟩
      · rw [if_neg hmc] at hp
        by_cases hsc : (s.toOp.short == "select" && args.length == 3 && (args.map L).getD 0 0 ≤ 1 &&
            ((args.map L).drop 1).all (· == 1) && n == 1) = true
        · rw [if_pos hsc] at hp
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
          obtain ⟨⟨⟨⟨hso, hal⟩, hlc⟩, hlv⟩, hn⟩ := hsc
          match args, hal, hlc, hlv with
          | [a, b, d], _, hlc, hlv =>
            simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
              List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hlc hlv
            have hb := hν b; rw [hlv.1] at hb
            have hd' := hν d; rw [hlv.2] at hd'
            obtain ⟨_, x, hxt, hxs⟩ := hb
            obtain ⟨_, y, hyt, hys⟩ := hd'
            have hirr : s.toOp.short ∈ irrOps := by rw [hso]; simp [irrOps]
            have hr2 : pureStep fm s.toOp ([a, b, d].map ν2.get) = .ok rs1 := by
              rw [← map_eq_of_le1 hν (by simp [hlc, hlv.1, hlv.2]),
                ← pureStep_irrel (termModel sub τ) fm (by rw [hsub]; rfl) _ _ hirr]
              exact hr1
            simp only [List.map_cons, List.map_nil, AEnv.get, hxt, hyt] at hr1
            obtain ⟨u, rfl, hsu⟩ := select_small _ s.toOp hso _ x y hxs hys rs1 hr1
            refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) (by simp [← hn]) fun i hi => ?_)⟩
            match i, hi with
            | 0, _ => exact ⟨rfl, u, rfl, hsu⟩
        · rw [if_neg hsc] at hp
          by_cases hi : ((args.map L).all (· ≤ 1) && irrOps.contains s.toOp.short) = true
          · rw [if_pos hi] at hp
            simp only [Bool.and_eq_true] at hi
            have he := map_eq_of_le1 hν hi.1
            have hr2 : pureStep fm s.toOp (args.map ν2.get) = .ok rs1 := by
              rw [← he, ← pureStep_irrel (termModel sub τ) fm (by rw [hsub]; rfl) _ _ (contains_mem hi.2)]; exact hr1
            refine ⟨rs1, hr2, hlen, ih _ _ hp _ _ (er_bindP hν res n hlen hlen fun i _ => ?_)⟩
            rw [getD_replicate0]; rfl
          · rw [if_neg hi] at hp
            by_cases hmv : (moveOps.contains s.toOp.short && args.length == 1 && (args.map L).all (1 ≤ ·) && n == 1) = true
            · rw [if_pos hmv] at hp
              simp only [Bool.and_eq_true, beq_iff_eq] at hmv
              obtain ⟨⟨⟨hmo, hal⟩, hlv⟩, hn⟩ := hmv
              match args, hal, hlv with
              | [a], _, hlv =>
                simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hlv
                obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (hν a) hlv
                simp only [List.map_cons, List.map_nil, AEnv.get, e1, e2] at hr1 ⊢
                obtain ⟨u1, u2, rfl, hr2, hu12⟩ := move_rel (termModel sub τ) fm s.toOp (contains_mem hmo) t1 t2 ht rs1 hr1
                refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                match i, hi with
                | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
            · rw [if_neg hmv] at hp
              by_cases hfl : (floatOpNames.contains s.toOp.short && (args.map L).all (1 ≤ ·) && n == 1) = true
              · rw [if_pos hfl] at hp
                simp only [Bool.and_eq_true, beq_iff_eq] at hfl
                obtain ⟨⟨hfo, hlv⟩, hn⟩ := hfl
                rw [pureStep_float _ _ _ hfo] at hr1
                cases hr1
                refine ⟨_, pureStep_float _ _ _ hfo, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                match i, hi with
                | 0, _ => exact ⟨_, _, rfl, rfl, floatLanes_td sub _ (f2_args hν hlv)⟩
              · rw [if_neg hfl] at hp
                by_cases hse : (s.toOp.short == "select" && args.length == 3 && (args.map L).getD 0 0 ≤ 1 &&
                    ((args.map L).drop 1).all (1 ≤ ·) && n == 1) = true
                · rw [if_pos hse] at hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hse
                  obtain ⟨⟨⟨⟨hso, hal⟩, hlc⟩, hlv⟩, hn⟩ := hse
                  match args, hal, hlc, hlv with
                  | [a, b, d], _, hlc, hlv =>
                    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
                      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlc hlv
                    have ea := vl_eq (hν a) hlc
                    obtain ⟨x1, x2, ex1, ex2, hxx⟩ := vl_data (hν b) hlv.1
                    obtain ⟨y1, y2, ey1, ey2, hyy⟩ := vl_data (hν d) hlv.2
                    simp only [List.map_cons, List.map_nil, AEnv.get, ex1, ex2, ey1, ey2] at hr1 ⊢
                    rw [← ea] at ⊢
                    obtain ⟨u1, u2, rfl, hr2, hu12⟩ := select_rel sub hsub s.toOp hso _ x1 x2 y1 y2 hxx hyy rs1 hr1
                    refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                    match i, hi with
                    | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
                · rw [if_neg hse] at hp
                  by_cases hft : (s.toOp.short == "ftof" && args.length == 1 && (args.map L).all (1 ≤ ·) && n == 1) = true
                  · rw [if_pos hft] at hp
                    simp only [Bool.and_eq_true, beq_iff_eq] at hft
                    obtain ⟨⟨⟨hfo, hal⟩, hlv⟩, hn⟩ := hft
                    match args, hal, hlv with
                    | [a], _, hlv =>
                      simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hlv
                      obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (hν a) hlv
                      simp only [List.map_cons, List.map_nil, AEnv.get, e1, e2] at hr1 ⊢
                      obtain ⟨u1, u2, rfl, hr2, hu12⟩ := ftof_rel sub s.toOp hfo t1 t2 ht rs1 hr1
                      refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                      match i, hi with
                      | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
                  · rw [if_neg hft] at hp
                    by_cases hmf : (mm && s.toOp.short == "mmaf" && args.length == 3 && (args.map L).all (1 ≤ ·) && n == 1) = true
                    · rw [if_pos hmf] at hp
                      simp only [Bool.and_eq_true, beq_iff_eq] at hmf
                      obtain ⟨⟨⟨⟨hmm1, hfo⟩, hal⟩, hlv⟩, hn⟩ := hmf
                      match args, hal, hlv with
                      | [a, b, d], _, hlv =>
                        simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                          decide_eq_true_eq] at hlv
                        obtain ⟨ta1, ta2, ea1, ea2, hta⟩ := vl_data (hν a) hlv.1
                        obtain ⟨tb1, tb2, eb1, eb2, htb⟩ := vl_data (hν b) hlv.2.1
                        obtain ⟨tc1, tc2, ec1, ec2, htc⟩ := vl_data (hν d) hlv.2.2
                        simp only [List.map_cons, List.map_nil, AEnv.get, ea1, ea2, eb1, eb2, ec1, ec2] at hr1 ⊢
                        obtain ⟨u1, u2, rfl, hr2, hu12⟩ := mma_relP (hmm hmm1) sub s.toOp hfo ta1 tb1 tc1 ta2 tb2 tc2 hta htb htc rs1 hr1
                        refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                        match i, hi with
                        | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
                    · rw [if_neg hmf] at hp
                      by_cases hit : (s.toOp.short == "itof" && args.length == 1 && (args.map L).all (· ≤ 1) && n == 1) = true
                      · rw [if_pos hit] at hp
                        simp only [Bool.and_eq_true, beq_iff_eq] at hit
                        obtain ⟨⟨⟨hio, hal⟩, hlv⟩, hn⟩ := hit
                        have he := map_eq_of_le1 hν hlv
                        match args, hal with
                        | [a], _ =>
                          simp only [List.map_cons, List.map_nil] at hr1 he ⊢
                          rw [← he]
                          obtain ⟨u1, u2, rfl, hr2, hu12⟩ := itof_rel sub s.toOp hio _ rs1 hr1
                          refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                          match i, hi with
                          | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
                      · rw [if_neg hit] at hp
                        by_cases hfp : (s.toOp.short == "fpowi" && args.length == 2 && 1 ≤ (args.map L).getD 0 0 &&
                            (args.map L).getD 1 0 ≤ 1 && n == 1) = true
                        · rw [if_pos hfp] at hp
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfp
                          obtain ⟨⟨⟨⟨hfo, hal⟩, hl0⟩, hl1⟩, hn⟩ := hfp
                          match args, hal, hl0, hl1 with
                          | [a, b], _, hl0, hl1 =>
                            simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hl0 hl1
                            obtain ⟨x1, x2, ex1, ex2, hxx⟩ := vl_data (hν a) hl0
                            have eb := vl_eq (hν b) hl1
                            simp only [List.map_cons, List.map_nil, AEnv.get, ex1, ex2] at hr1 ⊢
                            rw [← eb]
                            obtain ⟨u1, u2, rfl, hr2, hu12⟩ := fpowi_relP sub s.toOp hfo x1 x2 hxx _ rs1 hr1
                            refine ⟨_, hr2, by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 1 (by simp [← hn]) rfl fun i hi => ?_)⟩
                            match i, hi with
                            | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩
                        · rw [if_neg hfp] at hp; cases hp
  | mem s args res n k ih =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    by_cases hld : (memWeak s && s.toOp.short == "load_view_tko" && (args.map L).all (· ≤ 1) && n == 2) = true
    · rw [if_pos hld] at hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hld
      obtain ⟨⟨⟨hw, hsh⟩, hlv⟩, hn⟩ := hld
      have he := map_eq_of_le1 hν hlv
      refine relP_memNode (Q := LoadR fm c τ) (by rw [← he]; exact memStep_load_relP sub h1r h2r hu s hw hsh _) ?_
      intro rs1 rs2 hq hl
      obtain ⟨t1, t2, tok, rfl, rfl, ht⟩ := hq
      refine ⟨by simp [← hn], ih _ _ hp _ _ (er_bindP hν res 2 (by simp [← hn]) (by simp [← hn]) fun i hi => ?_)⟩
      match i, hi with
      | 0, _ => exact ⟨t1, t2, rfl, rfl, ht⟩
      | 1, _ => rfl
    · rw [if_neg hld] at hp
      by_cases hst : (memWeak s && s.toOp.short == "store_view_tko" && seg1 (segsOf s.toOp) && 1 ≤ (args.map L).getD 0 0 &&
          ((args.map L).drop 1).all (· ≤ 1) && n == 1) = true
      · rw [if_pos hst] at hp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hst
        obtain ⟨⟨⟨⟨⟨hw, hsh⟩, hsg⟩, hv⟩, hrest⟩, hn⟩ := hst
        match args, hv, hrest with
        | a :: as, hv, hrest =>
          simp only [List.map_cons, List.getD_cons_zero, List.drop_succ_cons] at hv hrest
          obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (hν a) hv
          have he := map_eq_of_le1 hν hrest
          refine relP_memNode (Q := (· = ·)) ?_ ?_
          · simp only [List.map_cons, AEnv.get, e1, e2]
            rw [← he]
            exact memStep_store_relP sub s hw hsh hsg t1 t2 ht _
          · intro rs1 rs2 hq hl
            subst hq
            refine ⟨hl, ih _ _ hp _ _ (er_bindP hν res 1 (by simp [hl, ← hn]) (by simp [hl, ← hn]) fun i _ => ?_)⟩
            match i with
            | 0 => rfl
            | _ + 1 => rfl
        | [], hv, _ => simp at hv
      · rw [if_neg hst] at hp
        by_cases hsp : (memWeak s && s.toOp.short == "store_ptr_tko" && seg11 (segsOf s.toOp) && (args.map L).getD 0 0 ≤ 1 &&
            1 ≤ (args.map L).getD 1 0 && ((args.map L).drop 2).all (· ≤ 1) && n == 1) = true
        · rw [if_pos hsp] at hp
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
          obtain ⟨⟨⟨⟨⟨⟨hw, hsh⟩, hsg⟩, hp0⟩, hv⟩, hrest⟩, hn⟩ := hsp
          obtain ⟨r, hr⟩ := seg11_eq hsg
          match args, hp0, hv, hrest with
          | a :: b :: as, hp0, hv, hrest =>
            simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero] at hp0 hv hrest
            have hpa : ν1 a = ν2 a := vl_eq (hν a) hp0
            obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (hν b) hv
            have he := map_eq_of_le1 hν hrest
            refine relP_memNode (Q := (· = ·)) ?_ ?_
            · have hwk : isWeakOp s.toOp = true := by simp only [memWeak, Bool.and_eq_true] at hw; exact hw.1
              simp only [List.map_cons, AEnv.get, e1, e2, hpa]
              rw [← he]
              unfold memStep
              simp only [hsh, hwk, if_true, hr, splitSegs_11, List.getD_cons_zero, List.getD_cons_succ,
                List.getElem!_cons_zero, Val.tileD]
              exact storeStep_relP _ _ _ _ _ ht.2.2
            · intro rs1 rs2 hq hl
              subst hq
              refine ⟨hl, ih _ _ hp _ _ (er_bindP hν res 1 (by simp [hl, ← hn]) (by simp [hl, ← hn]) fun i _ => ?_)⟩
              match i with
              | 0 => rfl
              | _ + 1 => rfl
          | [], _, hv, _ => simp at hv
          | [_], _, hv, _ => simp at hv
        · rw [if_neg hsp] at hp; cases hp
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    split at hp
    · rename_i hbd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨⟨hlb, hub⟩, hst⟩ := hbd
      split at hp
      · rename_i ys hys
        split at hp
        · rename_i hcmp
          simp only [Bool.and_eq_true, beq_iff_eq] at hcmp
          obtain ⟨hylen, hle⟩ := hcmp
          have hcl : ((init.map L).map promote).length = init.length := by simp
          simp only [exec]
          rw [show ν1.get lb = ν2.get lb from vl_eq (hν lb) hlb, show ν1.get ub = ν2.get ub from vl_eq (hν ub) hub,
            show ν1.get st = ν2.get st from vl_eq (hν st) hst]
          refine relP_bind_eq relP_liftEq fun ⟨e, lo, hi, stp, maxv, bound⟩ => ?_
          refine relP_bind (loopIter_relP _ _ ((init.map L).map promote) stp hi maxv (fun iv' cs1 cs2 hcs => ?_) bound lo _ _
            (vls_promote (vls_map hν init))) fun vs1 vs2 hvs => ?_
          · have hl1 : cs1.length = init.length := by rw [hcs.1, hcl]
            have hl2 : cs2.length = init.length := by rw [hcs.2.1, hcl]
            simp only [hl1, hl2, if_true]
            have henv : ER fm c τ (lvBind L iv (init.length + 1) (0 :: (init.map L).map promote))
                (bindN ν1 iv (scalarTile e (ofInt e.width iv') :: cs1)) (bindN ν2 iv (scalarTile e (ofInt e.width iv') :: cs2)) :=
              er_bindP hν iv (init.length + 1) (by simp [hl1]) (by simp [hl2]) fun i hi => by
                match i with
                | 0 => rfl
                | j + 1 =>
                  simp only [List.getD_cons_succ]
                  exact hcs.2.2 j (by rw [hcl]; omega)
            exact relP_mono (ihb _ ys hys _ _ henv) fun r1 r2 hr => ⟨hr.1, vls_mono hr.2 (by rw [hylen, hcl]) hle⟩
          · by_cases hn : vs1.length = n
            · have hn2 : vs2.length = n := by rw [hvs.2.1, ← hvs.1, hn]
              simp only [hn, hn2, if_true]
              exact ihk _ _ hp _ _ (er_bindP hν res n hn hn2 fun i hi => hvs.2.2 i (by rw [← hvs.1, hn]; exact hi))
            · have hn2 : ¬ vs2.length = n := by rw [hvs.2.1, ← hvs.1]; exact hn
              simp only [hn, hn2, if_false]
              exact relP_fail
        · cases hp
      · cases hp
    · cases hp
  | ite c t e iht ihe =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    split at hp
    · rename_i hc
      cases ha : pchk mm t L with
      | none => simp [ha] at hp
      | some a =>
        cases hb : pchk mm e L with
        | none => simp [ha, hb] at hp
        | some b =>
          simp only [ha, hb] at hp
          split at hp
          · rename_i hab
            simp only [Option.some.injEq] at hp
            subst hp
            have hab' : a = b := by simpa using hab
            simp only [exec]
            rw [show ν1.get c = ν2.get c by simp only [AEnv.get]; exact vl_eq (hν c) hc]
            refine relP_bind_eq relP_liftEq fun ct => ?_
            refine relP_bind_eq relP_liftEq fun bb => ?_
            split
            · exact iht L a ha ν1 ν2 hν
            · exact ihe L a (by rw [hb, hab']) ν1 ν2 hν
          · cases hp
    · cases hp
  | wloop _ _ _ _ _ _ => intro L outs hp; simp [pchk] at hp
  | red s args bargs body res k ihb ihk =>
    intro L outs hp ν1 ν2 hν
    simp only [pchk] at hp
    split at hp
    · rename_i hok0
      simp only [Bool.and_eq_true] at hok0
      obtain ⟨⟨hok, hidok⟩, hlv⟩ := hok0
      unfold redOK at hok
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
      obtain ⟨⟨⟨⟨⟨hns, hout⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
      have hred : ∀ v c, redRun s.toOp v c = reduceRun s.toOp v c := fun v c => by
        unfold redRun; split
        · rename_i hh; simp_all
        · rfl
      match body, hbody with
      | .pure s' [b0, b1] r 1 (.done .yld [r']), hbody =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
        obtain ⟨⟨⟨⟨hf, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
        subst b0 b1 r'
        obtain ⟨a, rfl⟩ := len1 ha
        simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hlv
        obtain ⟨t1, t2, e1, e2, ht⟩ := vl_data (hν a) hlv
        have hc : ∀ (fm' : FloatModel) (ν : AEnv) (acc x : Val), (fun xs => if xs.length = bargs.length then
            exec fm' cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
            else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fm' (floatKey s'.toOp) acc [x]]) := by
          intro fm' ν acc x
          simp only [List.length_cons, List.length_nil, hb, ite_true]
          rw [comb_red fm' cx s' _ r hf (by simp_all) ν acc x]
          rfl
        simp only [exec, hred, List.map_cons, List.map_nil, AEnv.get, e1, e2]
        refine relP_bind (reduce_relP sub s.toOp (floatKey s'.toOp) hid hidok ho t1 t2 ht _ _ (hc _ ν1) (hc _ ν2))
          fun vs1 vs2 hvs => ?_
        obtain ⟨u1, u2, rfl, rfl, hu12⟩ := hvs
        have hl : [Val.tile u1].length = s.outs.length := by rw [hout]; rfl
        have hl2 : [Val.tile u2].length = s.outs.length := by rw [hout]; rfl
        rw [if_pos hl, if_pos hl2]
        exact ihk _ _ hp _ _ (er_bindP hν res 1 rfl rfl fun i hi => by
          match i, hi with
          | 0, _ => exact ⟨u1, u2, rfl, rfl, hu12⟩)
    · cases hp
/-! ### Whole programs, and the term launch -/

/-- A value whose lanes are all poison or literals. -/
def smallV : Val → Bool
  | .tile t => t.lanes.all fun l => match l with | .v x => decide (x < LIT) | .poison => true
  | _ => false

theorem smallV_sound {v : Val} (h : smallV v = true) : ∃ t, v = .tile t ∧ SmallT t := by
  cases v with
  | tile t =>
    refine ⟨t, rfl, fun i x hx => ?_⟩
    simp only [smallV, Array.all_eq_true] at h
    by_cases hi : i < t.lanes.size
    · rw [getElem!_pos _ i hi] at hx
      have := h i hi
      rw [hx] at this
      exact of_decide_eq_true this
    · rw [getElem!_neg _ i hi] at hx
      cases hx; exact LIT_pos
  | _ => simp [smallV] at h

/-- The starting levels: a kernel argument whose lanes are literals is a constant (level 1). -/
def argLv (ν : AEnv) (a : Nat) : Nat := if smallV (ν a) then 1 else 0

theorem er_argLv (ν : AEnv) : ER fm c τ (argLv ν) ν ν := by
  intro a
  unfold argLv
  split
  · next h => exact ⟨rfl, smallV_sound h⟩
  · exact rfl

theorem runBlocks_relP (sub : Bool) (hsub : sub = fm.strictUB) (h1r : o1.read = none) (h2r : o2.read = none)
    (hu : ∀ k, o1.unspec k = J) (ho : ∀ k m, o1.orderOf k m = List.range m) (mm : Bool) (hmm : mm = true → MmaN fm)
    (K : Kernel) (LT L : Launch)
    (hp : (pchk mm K.body (argLv (bindN (fun _ => default) 0 (paramVals K LT)))).isSome = true)
    (hpv : paramVals K LT = paramVals K L) (hg : LT.grid = L.grid) :
    ∀ k, RelP fm c τ o1 o2 (fun _ _ => True) (runBlocks (termModel sub τ) K LT k) (runBlocks fm K L k) := by
  intro k
  induction k with
  | zero => exact relP_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relP_bind ih fun _ _ _ => relP_bind (relP_setBlk (relP_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    obtain ⟨outs, hpo⟩ := Option.isSome_iff_exists.mp hp
    have her := er_argLv (fm := fm) (c := c) (τ := τ) (bindN (fun _ => default) 0 (paramVals K LT))
    rw [hpv] at her hpo
    rw [hpv, hg]
    refine relP_bind (exec_relP sub hsub h1r h2r hu ho mm hmm _ K.body _ outs hpo _ _ her) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    have hc : c1 = c2 := hr.1
    subst hc
    cases c1 with
    | ret => exact relP_pure trivial
    | next => exact relP_pure trivial
    | _ => exact relP_ub

/-- The term launch's allocations: allocation `j` holds `atom j 0, atom j 1, ...`. -/
def tAllocs : Nat → List (ElemTy × List Nat × Bool) → List (ElemTy × List Nat × Bool)
  | _, [] => []
  | j, (e, vs, w) :: r => (e, (List.range vs.length).map (atom j), w) :: tAllocs (j + 1) r

/-- The term launch: the same grid, arguments and allocation shapes, with element `i` of
allocation `j` holding `atom j i`. -/
def termLaunch (L : Launch) : Launch := { L with allocs := tAllocs 0 L.allocs }

/-- The initial contents of a launch, by allocation and element. -/
def contents (L : Launch) (j i : Nat) : Nat := ((L.allocs.getD j (.int 0, [], false)).2.1).getD i 0

theorem tAllocs_shapes : ∀ (j : Nat) (as : List (ElemTy × List Nat × Bool)),
    (tAllocs j as).map (fun (e, v, w) => (e, v.length, w)) = as.map (fun (e, v, w) => (e, v.length, w))
  | _, [] => rfl
  | j, (e, vs, w) :: r => by simp [tAllocs, tAllocs_shapes (j + 1) r]

theorem termLaunch_shapes (L : Launch) : allocShapes (termLaunch L) = allocShapes L := tAllocs_shapes 0 L.allocs

/-- An allocation of the term launch and of the real one: the same shape, related contents. -/
def DR (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (a b : Alloc) : Prop :=
  a.shape = b.shape ∧ ∀ (i : Nat), Den fm c τ a.data[i]! b.data[i]!

theorem den_zero : Den fm c τ 0 0 := .lit LIT_pos

theorem toArray_getElem! (vs : List Nat) (i : Nat) : vs.toArray[i]! = vs.getD i 0 := by
  by_cases hi : i < vs.length
  · rw [getElem!_pos _ i (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, hi]
  · rw [getElem!_neg _ i (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, hi]

/-- The layout of the term launch and of the real one, allocation by allocation. -/
theorem layout_DR : ∀ (bs : List (ElemTy × List Nat × Bool)) (j0 : Nat) (acc1 acc2 : Array Alloc × Nat),
    F2 (DR fm c τ) acc1.1.toList acc2.1.toList → acc1.2 = acc2.2 →
    (∀ k i, c (j0 + k) i = (bs.getD k (.int 0, [], false)).2.1.getD i 0) →
    j0 + bs.length ≤ 2 ^ 32 → (∀ b ∈ bs, b.2.1.length ≤ 2 ^ 64) →
    F2 (DR fm c τ)
      ((tAllocs j0 bs).foldl (fun (acc : Array Alloc × Nat) (e, vals, wr) =>
          (acc.1.push { base := acc.2, elem := e, data := vals.toArray, writable := wr },
            (acc.2 + max (e.size * vals.length) 1 + 256 + 255) / 256 * 256)) acc1).1.toList
      (bs.foldl (fun (acc : Array Alloc × Nat) (e, vals, wr) =>
          (acc.1.push { base := acc.2, elem := e, data := vals.toArray, writable := wr },
            (acc.2 + max (e.size * vals.length) 1 + 256 + 255) / 256 * 256)) acc2).1.toList
  | [], _, _, _, h, _, _, _, _ => h
  | (e, vs, w) :: bs, j0, acc1, acc2, h, h2, hc, hj, hl => by
    simp only [tAllocs, List.foldl_cons]
    apply layout_DR bs (j0 + 1)
    · simp only [Array.toList_push]
      -- append one related allocation
      have hd : DR fm c τ { base := acc1.2, elem := e, data := ((List.range vs.length).map (atom j0)).toArray, writable := w }
          { base := acc2.2, elem := e, data := vs.toArray, writable := w } := by
        refine ⟨by simp [Alloc.shape, h2], fun i => ?_⟩
        rw [toArray_getElem!, toArray_getElem!]
        by_cases hi : i < vs.length
        · have e1 : ((List.range vs.length).map (atom j0)).getD i 0 = atom j0 i := by
            simp [List.getD_eq_getElem?_getD, hi]
          rw [e1, ← show c (j0 + 0) i = vs.getD i 0 from by simpa using hc 0 i]
          exact .atom (by simp at hj; omega) (by have := hl (e, vs, w) (List.mem_cons_self ..); simp at this; omega)
        · have e1 : ((List.range vs.length).map (atom j0)).getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hi]
          have e2 : vs.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hi]
          rw [e1, e2]; exact den_zero
      -- F2 over an appended element
      have app : ∀ (l1 l2 : List Alloc) (a b : Alloc), F2 (DR fm c τ) l1 l2 → DR fm c τ a b → F2 (DR fm c τ) (l1 ++ [a]) (l2 ++ [b]) := by
        intro l1 l2 a b h hab
        induction h with
        | nil => exact .cons hab .nil
        | cons hx _ ih => exact .cons hx ih
      exact app _ _ _ _ h hd
    · simp [h2]
    · intro k i; have := hc (k + 1) i; simp only [List.getD_cons_succ] at this; rw [← this]; congr 1; omega
    · simp at hj; omega
    · intro b hb; exact hl b (List.mem_cons_of_mem _ hb)

theorem initAt_DR {as bs : List Alloc} (h : F2 (DR fm c τ) as bs) (x : Nat) :
    Den fm c τ (initAt as.toArray x) (initAt bs.toArray x) := by
  unfold initAt
  simp only [List.find?_toArray]
  induction h with
  | nil => simp; exact den_zero
  | @cons a b as bs hab _ ih =>
    obtain ⟨hsh, hd⟩ := hab
    simp only [Alloc.shape, Prod.mk.injEq] at hsh
    obtain ⟨hb, he, hs, _⟩ := hsh
    simp only [List.find?_cons, hb, he, hs]
    cases hp : (decide (b.base ≤ x) && decide (x < b.base + b.data.size * b.elem.size))
    · simp only [hp]; exact ih
    · simp only [hp]; rw [hb, he]; exact hd _

/-! ### Parametricity for whole kernels -/

/-- The term run's oracle: canonical reads, junk for every unspecified lane. -/
def termOracle : Oracle := { read := none, unspec := fun _ => J }

theorem termOracle_order (k n : Nat) : termOracle.orderOf k n = List.range n := by
  simp only [Oracle.orderOf, termOracle]
  exact ite_self _

theorem initState_rel (L : Launch) (hj : L.allocs.length ≤ 2 ^ 32) (hl : ∀ b ∈ L.allocs, b.2.1.length ≤ 2 ^ 64)
    (hb : NoBool (termLaunch L).initState.allocs) :
    HSR (termLaunch L).initState L.initState ∧ MR fm (contents L) τ (termLaunch L).initState L.initState := by
  refine ⟨⟨layout_shape_eq (termLaunch_shapes L), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun x => ?_, hb⟩
  simp only [Launch.initState, HS.init, Std.HashMap.getD_empty]
  have h := layout_DR (fm := fm) (c := contents L) (τ := τ) L.allocs 0 (#[], 0x10000) (#[], 0x10000) .nil rfl
    (fun k i => by simp [contents]) (by omega) hl
  have := initAt_DR h x
  simpa [termLaunch, layout] using this

/-- **Parametricity.** If the term run of a `pchk`-accepted kernel completes, then for every float
model and every oracle with canonical reads, the real run completes, agrees with the term run on
everything but values, and every final memory value is denoted by the term run's. -/
theorem param_run (P : Op) (K : Kernel) (hK : elabKernel P = some K) (mm : Bool) (hmm : mm = true → MmaN fm)
    (L : Launch) (hp : (pchk mm K.body (argLv (bindN (fun _ => default) 0 (paramVals K (termLaunch L))))).isSome = true) (hj : L.allocs.length ≤ 2 ^ 32) (hl : ∀ b ∈ L.allocs, b.2.1.length ≤ 2 ^ 64)
    (hb : NoBool (termLaunch L).initState.allocs) (o : Oracle) (hr : o.read = none) (sT : HS)
    (hT : handle termOracle (program (termModel fm.strictUB τ) P (termLaunch L)) (termLaunch L).initState = (.ok (), sT)) :
    ∃ s, handle o (program fm P L) L.initState = (.ok (), s) ∧ HSR sT s ∧ MR fm (contents L) τ sT s := by
  obtain ⟨hs0, hm0⟩ := initState_rel (fm := fm) (τ := τ) L hj hl hb
  have hpv : paramVals K (termLaunch L) = paramVals K L := paramVals_contents K (termLaunch_shapes L) rfl
  have hrel := runBlocks_relP (fm := fm) (c := contents L) (τ := τ) (o1 := termOracle) (o2 := o) fm.strictUB rfl rfl hr
    (fun _ => rfl) termOracle_order mm hmm K (termLaunch L) L hp hpv rfl L.grid
  simp only [program, hK] at hT ⊢
  obtain ⟨a2, s, h2, -, hs, hm⟩ := hrel _ _ hs0 hm0 () sT hT
  exact ⟨s, h2, hs, hm⟩

/-- A final memory, per allocation and element (as `Outcome.memory`). -/
def memList (L : Launch) (s : HS) : List (List Nat) :=
  (layout L.allocs).toList.map fun a => (List.range a.data.size).map fun i =>
    s.mem.getD (a.base + i * a.elem.size) (L.init (a.base + i * a.elem.size))

theorem memList_rel (L : Launch) (sT s : HS) (hm : MR fm (contents L) τ sT s) (hiT : sT.init = (termLaunch L).init)
    (hi : s.init = L.init) :
    F2 (F2 (Den fm (contents L) τ)) (memList (termLaunch L) sT) (memList L s) := by
  have hsh := layout_shape_eq (termLaunch_shapes L)
  unfold memList
  generalize (layout (termLaunch L).allocs).toList = as at hsh ⊢
  generalize (layout L.allocs).toList = bs at hsh ⊢
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons _ _ => simp at hsh
  | cons a as ih =>
    cases bs with
    | nil => simp at hsh
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hsh
      obtain ⟨hab, hrest⟩ := hsh
      simp only [Alloc.shape, Prod.mk.injEq] at hab
      obtain ⟨hb, he, hsz, _⟩ := hab
      refine .cons ?_ (ih bs hrest)
      dsimp only
      rw [hsz, hb, he]
      generalize b.data.size = n
      induction n with
      | zero => exact .nil
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.map_append]
        have app : ∀ (l1 l2 : List Nat) (x y : Nat), F2 (Den fm (contents L) τ) l1 l2 → Den fm (contents L) τ x y →
            F2 (Den fm (contents L) τ) (l1 ++ [x]) (l2 ++ [y]) := by
          intro l1 l2 x y h hxy
          induction h with
          | nil => exact .cons hxy .nil
          | cons hx _ ih => exact .cons hx ih
        refine app _ _ _ _ ihn ?_
        simp only [List.map_cons, List.map_nil]
        have := hm.1 (b.base + n * b.elem.size)
        rwa [hiT, hi] at this

/-- **Specifications from one term run.** For a `pchk`-accepted kernel and a contract whose
launches have a term run that completes race-free, `P` meets every specification that holds of
all final memories the term run's final memory denotes. -/
theorem meets_param (S : Spec.Spec) (C : Launch → Prop) (P : Op) (K : Kernel) (hK : elabKernel P = some K)
    (mm : Bool) (hmm : mm = true → MmaN fm)
    (hC : ∀ L, C L → L.allocs.length ≤ 2 ^ 32 ∧ (∀ b ∈ L.allocs, b.2.1.length ≤ 2 ^ 64) ∧
      NoBool (termLaunch L).initState.allocs ∧ (pchk mm K.body (argLv (bindN (fun _ => default) 0 (paramVals K (termLaunch L))))).isSome = true ∧
      ∃ sT, handle termOracle (program (termModel fm.strictUB τ) P (termLaunch L)) (termLaunch L).initState = (.ok (), sT) ∧
        RaceFree sT.trace.toList ∧
        ∀ m, F2 (F2 (Den fm (contents L) τ)) (memList (termLaunch L) sT) m → S fm L m) :
    Spec.Meets fm P C S := by
  intro L hCL
  obtain ⟨hj, hl, hnb, hp, sT, hT, hrf, hS⟩ := hC L hCL
  have hiT : sT.init = (termLaunch L).init := by
    have := handle_init termOracle (program (termModel fm.strictUB τ) P (termLaunch L)) (termLaunch L).initState
    rw [hT] at this; exact this
  -- the canonical-read run of any oracle
  have canon : ∀ o : Oracle, ∃ s, run fm o.canon P L = (.ok (), s) ∧ RaceFree s.trace.toList ∧
      F2 (F2 (Den fm (contents L) τ)) (memList (termLaunch L) sT) (memList L s) := by
    intro o
    obtain ⟨s, h2, hs, hm⟩ := param_run P K hK mm hmm L hp hj hl hnb o.canon rfl sT hT
    have hi : s.init = L.init := by
      have := handle_init o.canon (program fm P L) L.initState; rw [h2] at this; exact this
    exact ⟨s, h2, raceFree_strip hs.tr hrf, memList_rel L sT s hm hiT hi⟩
  have hD : Defined fm P L := by
    intro o hlg
    obtain ⟨s, h2, hrf2, _⟩ := canon o
    rw [run_determinism fm o P L hlg (Or.inr (by rw [h2]; exact hrf2)), h2]
    exact ⟨rfl, hrf2⟩
  refine ⟨hD, fun m ⟨o, hlg, hok, hm⟩ => ?_⟩
  obtain ⟨s, h2, hrf2, hrel⟩ := canon o
  have e := run_determinism fm o P L hlg (Or.inr (by rw [h2]; exact hrf2))
  rw [← hm, ← memory_eq_obsMem fm o P L, e, h2]
  exact hS _ hrel

/-! ### Contracts with fixed shapes, and elementwise outputs -/

theorem tAllocs_congr : ∀ (j : Nat) (as bs : List (ElemTy × List Nat × Bool)),
    as.map (fun (e, v, w) => (e, v.length, w)) = bs.map (fun (e, v, w) => (e, v.length, w)) → tAllocs j as = tAllocs j bs
  | _, [], [], _ => rfl
  | j, (e, v, w) :: as, (e', v', w') :: bs, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl, rfl⟩, h⟩ := h
    simp only [tAllocs, hl, tAllocs_congr (j + 1) as bs h]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem termLaunch_congr {L L' : Launch} (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args)
    (hg : L.grid = L'.grid) : termLaunch L = termLaunch L' := by
  simp only [termLaunch, tAllocs_congr 0 _ _ hs, ha, hg]

/-- Every launch a contract with one argument list admits has the same term launch. -/
theorem termLaunch_admits (cn : Contract.Contract) (hb : boundedC cn = true) (args0 : List LArg)
    (hone : argCands cn = [args0]) {L : Launch} (h : cn.admitsLaunch L = true) :
    termLaunch L = termLaunch (zeroLaunch cn args0) := by
  have hm := admits_mem hb h
  rw [hone] at hm
  have ha : L.args = args0 := List.mem_singleton.mp hm
  have hg : L.grid = cn.grid := by
    have h0 := h
    simp only [Contract.Contract.admitsLaunch, Contract.Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
    exact h0.1.1.1.1.1.1.1
  exact termLaunch_congr (by rw [admits_shapes h, zeroLaunch_shapes]) ha hg

theorem admits_bounds (cn : Contract.Contract) (hc : cn.allocs.length ≤ 2 ^ 32 ∧ cn.allocs.all (·.count ≤ 2 ^ 64) = true)
    {L : Launch} (h : cn.admitsLaunch L = true) :
    L.allocs.length ≤ 2 ^ 32 ∧ ∀ b ∈ L.allocs, b.2.1.length ≤ 2 ^ 64 := by
  have hs := admits_shapes h
  have hl : L.allocs.length = cn.allocs.length := by
    have := congrArg List.length hs; simpa [allocShapes] using this
  refine ⟨by omega, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := congrArg (fun l => l[i]?) hs
  simp only [allocShapes, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < cn.allocs.length by omega), Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  rw [this.2.1]
  exact List.all_eq_true.mp hc.2 _ (List.getElem_mem _) |> of_decide_eq_true

/-- Inverting `Den` along a list. -/
theorem f2_map_inv {l : List Nat} {f g : Nat → Nat} (hf : ∀ k ∈ l, ∀ y, Den fm c τ (f k) y → y = g k) :
    ∀ {ys : List Nat}, F2 (Den fm c τ) (l.map f) ys → ys = l.map g := by
  induction l with
  | nil => intro ys h; cases h; rfl
  | cons k l ih =>
    intro ys h
    cases h with
    | cons hab hrest =>
      rw [hf k (List.mem_cons_self ..) _ hab, ih (fun k' hk' => hf k' (List.mem_cons_of_mem _ hk')) hrest]
      rfl

/-- Outputs that are input atoms (copies and permutations). -/
theorem den_atoms_inv {j : Nat} (hj : j < 2 ^ 32) {l : List Nat} {σ : Nat → Nat} (hσ : ∀ k ∈ l, σ k < 2 ^ 64)
    {ys : List Nat} (h : F2 (Den fm c τ) (l.map fun k => atom j (σ k)) ys) : ys = l.map fun k => c j (σ k) :=
  f2_map_inv (fun k hk y hy => den_atom_inv hy hj (hσ k hk)) h

/-- Related lists are related at every position. -/
theorem f2_get {xs ys : List Nat} (h : F2 (Den fm c τ) xs ys) : ∀ i, i < xs.length → Den fm c τ xs[i]! ys[i]! := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hab _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i (by simpa using hi)

/-- Elementwise outputs: entry `base + k` of the table is `n` of input atoms `k` of allocations `j1`, `j2`. -/
theorem den_binop_inv {n : String} {e : ElemTy} {j1 j2 base : Nat} (hj1 : j1 < 2 ^ 32) (hj2 : j2 < 2 ^ 32)
    {l : List Nat} (hl : ∀ k ∈ l, k < 2 ^ 64 ∧ base + k < 2 ^ 64 ∧ τ[base + k]? = some (.arith n e [atom j1 k, atom j2 k]))
    {ys : List Nat} (h : F2 (Den fm c τ) (l.map fun k => enc (base + k) 0) ys) :
    ys = l.map fun k => fm.arith n e [c j1 k, c j2 k] := by
  refine f2_map_inv (fun k hk y hy => ?_) h
  obtain ⟨hk64, hb, hτ⟩ := hl k hk
  obtain ⟨ys', hf, rfl⟩ := den_arith_inv hτ hb
    (fun init pre hin h => by simp only [List.head?_cons, Option.some.injEq] at h; exact atom_not_fold hj1 hk64 n e init pre hin h) hy
  cases hf with
  | cons h1 hf =>
    cases hf with
    | cons h2 hf =>
      cases hf
      rw [den_atom_inv h1 hj1 hk64, den_atom_inv h2 hj2 hk64]

/-- Zero-padded tiles of input atoms. -/
theorem den_pad_inv {j : Nat} (hj : j < 2 ^ 32) {l : List Nat} {P : Nat → Prop} [DecidablePred P] {g : Nat → Nat}
    (hg : ∀ k ∈ l, P k → g k < 2 ^ 64) {ys : List Nat}
    (h : F2 (Den fm c τ) (l.map fun k => if P k then atom j (g k) else 0) ys) :
    ys = l.map fun k => if P k then c j (g k) else 0 := by
  refine f2_map_inv (fun k hk y hy => ?_) h
  by_cases hp : P k
  · simp only [hp, if_true] at hy ⊢; exact den_atom_inv hy hj (hg k hk hp)
  · simp only [hp, if_false] at hy ⊢; exact den_lit_inv hy LIT_pos

theorem den_zeros_inv {n : Nat} {ys : List Nat} (h : F2 (Den fm c τ) (List.replicate n 0) ys) : ys = List.replicate n 0 := by
  have e : List.replicate n 0 = (List.range n).map fun _ => 0 := by
    apply List.ext_getElem (by simp); intro i h1 h2; simp
  rw [e] at h ⊢
  exact f2_map_inv (fun _ _ y hy => den_lit_inv hy LIT_pos) h

theorem array_eq_of_toList {A : Array Nat} {l : List Nat} (h : A.toList = l) : A = l.toArray := by
  rw [← h]

end TIV.Meta.Par
