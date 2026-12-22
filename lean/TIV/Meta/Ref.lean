import TIV.Meta.Param

/-! # Reference expressions (A.5 to A.7)

A specification of a kernel's output, written as a reference expression per output element: a
literal, an input element, a float-model call on sub-expressions, a conversion, or a sum (a fold of
one call) whose order is left open. `Ev fm c e y` says `y` is a value of `e` under the float model
`fm` on inputs `c`, for some order of every sum.

`chk H tv e` computes the term encoding of `e` against a call table (or fails). The one theorem a
certificate needs, `ev_mem`: if the term run's final memory is the encoding of the reference
expressions, every final memory of the real run that the term memory denotes is a value of the
reference expressions. The per-kernel proof is then one evaluation, and the table itself is built
from the reference expressions (`buildTab`, untrusted: its output is only ever checked). -/

namespace TIV.Meta.Par

open TIV.Sem

/-- A reference expression for one output element. -/
inductive Ex where
  | lit (b : Nat)
  | inp (j i : Nat)
  | ar (n : String) (e : ElemTy) (xs : List Ex)
  | cv (e1 e2 : ElemTy) (x : Ex)
  | sum (n : String) (e : ElemTy) (init : Nat) (xs : List Ex)
  | ofI (e : ElemTy) (v : Int)
  /-- Shared definition `k` (of a definition list `D`); every use has its own order of its sums,
  so a reference means the same as its definition written out. -/
  | ref (k : Nat)
  /-- A matrix multiply, only as a shared definition: `mma` of the operand lists. -/
  | mmd (ea ec : ElemTy) (m k n : Nat) (A B C : List Ex)
  /-- Lane `j` of the matrix multiply defined at `d`. -/
  | mo (d j : Nat)
  deriving Inhabited

/-- The values of a reference expression under a float model: every sum in some order. -/
inductive Ev (fm : FloatModel) (c : Nat → Nat → Nat) (D : List Ex) : Ex → Nat → Prop
  | lit {b} : Ev fm c D (.lit b) b
  | inp {j i} : Ev fm c D (.inp j i) (c j i)
  | ar {n e xs ys} : F2 (Ev fm c D) xs ys → Ev fm c D (.ar n e xs) (fm.arith n e ys)
  | cv {e1 e2 x y} : Ev fm c D x y → Ev fm c D (.cv e1 e2 x) (fm.conv e1 e2 y)
  | sum {n e init xs ys σ} : F2 (Ev fm c D) xs ys → σ.Perm (List.range xs.length) →
      Ev fm c D (.sum n e init xs) (foldR fm n e init ys σ)
  | ofI {e v} : Ev fm c D (.ofI e v) (fm.ofInt e v)
  | ref {k y} : Ev fm c D (D.getD k default) y → Ev fm c D (.ref k) y
  | mo {d j ea ec m k n A B C} {A2 B2 C2 : Array Nat} : D.getD d default = .mmd ea ec m k n A B C →
      F2 (Ev fm c D) A A2.toList → F2 (Ev fm c D) B B2.toList → F2 (Ev fm c D) C C2.toList →
      Ev fm c D (.mo d j) ((fm.mma ea ec m k n A2 B2 C2)[j]!)

/-- The first argument of a call is not itself the same call (a chain of one call reads as a sum,
and is written as one). -/
def notSame (n : String) (e : ElemTy) : Ex → Bool
  | .ar n' e' _ => !(decide (n' = n) && decide (e' = e))
  | .sum n' e' _ _ => !(decide (n' = n) && decide (e' = e))
  | .ref _ => false
  | _ => true

/-- The head check of a call node (only two-argument calls can read as a step of a sum). -/
def headOK (n : String) (e : ElemTy) : List Ex → Bool
  | [p, _] => notSame n e p
  | _ => true

def guardJ (v : Nat) : Option Nat := if v = J then none else some v

mutual
/-- The term encoding of a reference expression against a table, if every call is in it. -/
def chk (H : Std.HashMap Call Nat) (tv : Array (Nat × Nat)) : Ex → Option Nat
  | .lit b => if b < LIT then some b else none
  | .inp j i => if j < 2 ^ 32 ∧ i < 2 ^ 64 then some (atom j i) else none
  | .ar n e xs =>
    match chks H tv xs with
    | some vs => if headOK n e xs then guardJ (tArith H n e vs) else none
    | none => none
  | .cv e1 e2 x =>
    match chk H tv x with
    | some v => match H[Call.conv e1 e2 v]? with | some k => some (enc k 0) | none => none
    | none => none
  | .sum n e init xs =>
    match chks H tv xs with
    | some vs => if init < LIT then guardJ (foldT H n e init vs) else none
    | none => none
  | .ofI e v => match H[Call.ofInt e v]? with | some k => some (enc k 0) | none => none
  | .ref k => match tv[k]? with | some p => guardJ p.1 | none => none
  | .mo d j => match tv[d]? with
    | some p => if p.1 = J ∧ j < 2 ^ 64 then some (enc p.2 j) else none
    | none => none
  | .mmd .. => none

def chks (H : Std.HashMap Call Nat) (tv : Array (Nat × Nat)) : List Ex → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match chk H tv x with
    | some v => match chks H tv xs with | some vs => some (v :: vs) | none => none
    | none => none
end

/-- Encodings of a whole memory (one list per allocation). -/
def chkM (H : Std.HashMap Call Nat) (tv : Array (Nat × Nat)) : List (List Ex) → Option (List (List Nat))
  | [] => some []
  | r :: rs =>
    match chks H tv r with
    | some v => match chkM H tv rs with | some vs => some (v :: vs) | none => none
    | none => none

/-! ### The table from the reference expressions (untrusted) -/

abbrev BT := StateM (Array Call × Std.HashMap Call Nat)

def addC (k : Call) : BT Nat := do
  let (a, h) ← get
  match h[k]? with
  | some i => pure i
  | none => set (a.push k, h.insert k a.size); pure a.size

partial def bt (env : Array (Nat × Nat)) : Ex → BT Nat
  | .lit b => pure b
  | .inp j i => pure (atom j i)
  | .ar n e xs => do let vs ← xs.mapM (bt env); let i ← addC (.arith n e vs); pure (enc i 0)
  | .cv e1 e2 x => do let v ← bt env x; let i ← addC (.conv e1 e2 v); pure (enc i 0)
  | .sum n e init xs => do
    let vs ← xs.mapM (bt env)
    vs.foldlM (fun a v => do let i ← addC (.arith n e [a, v]); pure (enc i 0)) init
  | .ofI e v => do let i ← addC (.ofInt e v); pure (enc i 0)
  | .ref k => pure env[k]!.1
  | .mo d j => pure (enc env[d]!.2 j)
  | .mmd .. => pure 0

/-- Every call the shared definitions and the reference expressions make, each once, arguments
before their uses. -/
def buildTab (D : List Ex) (R : List (List Ex)) : List Call :=
  let go : BT Unit := do
    let env ← D.foldlM (fun env d => do
      match d with
      | .mmd ea ec m k n A B C =>
        let a ← A.mapM (bt env); let b ← B.mapM (bt env); let c ← C.mapM (bt env)
        let i ← addC (.mma ⟨ea, ec, m, k, n, a.toArray, b.toArray, c.toArray⟩)
        pure (env.push (J, i))
      | d => do let v ← bt env d; pure (env.push (v, 0))) #[]
    R.forM fun r => r.forM fun e => discard (bt env e)
  (go.run (#[], {})).2.1.toList

/-- A shared definition's entry: its term value (and `0`), or for a matrix multiply `J` and the
multiply's table index. -/
def defVal (H : Std.HashMap Call Nat) (tv : Array (Nat × Nat)) : Ex → Option (Nat × Nat)
  | .mmd ea ec m k n A B C =>
    match chks H tv A, chks H tv B, chks H tv C with
    | some a, some b, some c =>
      match H[Call.mma ⟨ea, ec, m, k, n, a.toArray, b.toArray, c.toArray⟩]? with
      | some i => some (J, i)
      | none => none
    | _, _, _ => none
  | e => (chk H tv e).map fun v => (v, 0)

/-- The entries of the shared definitions, in order (each may use the earlier ones). -/
def tvsAux (H : Std.HashMap Call Nat) : Array (Nat × Nat) → List Ex → Option (Array (Nat × Nat))
  | tv, [] => some tv
  | tv, d :: ds => match defVal H tv d with
    | some p => tvsAux H (tv.push p) ds
    | none => none

def tvsOf (H : Std.HashMap Call Nat) (D : List Ex) : Option (Array (Nat × Nat)) := tvsAux H #[] D

/-! ### Soundness -/

variable {fm : FloatModel} {c : Nat → Nat → Nat} {τ : List Call} {tv : Array (Nat × Nat)} {D : List Ex}

section inv
variable {H : Std.HashMap Call Nat}

theorem guardJ_some {v w : Nat} (h : guardJ v = some w) : v ≠ J ∧ w = v := by
  unfold guardJ at h
  by_cases hJ : v = J
  · rw [if_pos hJ] at h; cases h
  · rw [if_neg hJ] at h; exact ⟨hJ, (Option.some.inj h).symm⟩

theorem chk_lit {b v : Nat} (h : chk H tv (.lit b) = some v) : b < LIT ∧ v = b := by
  simp only [chk] at h
  by_cases hb : b < LIT
  · rw [if_pos hb] at h; exact ⟨hb, (Option.some.inj h).symm⟩
  · rw [if_neg hb] at h; cases h

theorem chk_inp {j i v : Nat} (h : chk H tv (.inp j i) = some v) : (j < 2 ^ 32 ∧ i < 2 ^ 64) ∧ v = atom j i := by
  simp only [chk] at h
  by_cases hb : j < 2 ^ 32 ∧ i < 2 ^ 64
  · rw [if_pos hb] at h; exact ⟨hb, (Option.some.inj h).symm⟩
  · rw [if_neg hb] at h; cases h

theorem chk_ar {n : String} {e : ElemTy} {xs : List Ex} {v : Nat} (h : chk H tv (.ar n e xs) = some v) :
    ∃ vs, chks H tv xs = some vs ∧ headOK n e xs = true ∧ tArith H n e vs ≠ J ∧ v = tArith H n e vs := by
  simp only [chk] at h
  cases hvs : chks H tv xs with
  | none => rw [hvs] at h; cases h
  | some vs =>
    rw [hvs] at h
    cases hh : headOK n e xs with
    | false => simp [hh] at h
    | true =>
      simp only [hh, if_true] at h
      obtain ⟨hJ, rfl⟩ := guardJ_some h
      exact ⟨vs, (by first | rfl | assumption), (by first | rfl | assumption), hJ, rfl⟩

theorem chk_cv {e1 e2 : ElemTy} {x : Ex} {v : Nat} (h : chk H tv (.cv e1 e2 x) = some v) :
    ∃ v0 k, chk H tv x = some v0 ∧ H[Call.conv e1 e2 v0]? = some k ∧ v = enc k 0 := by
  simp only [chk] at h
  cases hx : chk H tv x with
  | none => rw [hx] at h; cases h
  | some v0 =>
    rw [hx] at h
    simp only at h
    cases hk : H[Call.conv e1 e2 v0]? with
    | none => rw [hk] at h; cases h
    | some k => rw [hk] at h; exact ⟨v0, k, (by first | rfl | assumption), (by first | rfl | assumption), (Option.some.inj h).symm⟩

theorem chk_sum {n : String} {e : ElemTy} {init : Nat} {xs : List Ex} {v : Nat} (h : chk H tv (.sum n e init xs) = some v) :
    ∃ vs, chks H tv xs = some vs ∧ init < LIT ∧ foldT H n e init vs ≠ J ∧ v = foldT H n e init vs := by
  simp only [chk] at h
  cases hvs : chks H tv xs with
  | none => rw [hvs] at h; cases h
  | some vs =>
    rw [hvs] at h
    simp only at h
    by_cases hi : init < LIT
    · rw [if_pos hi] at h
      obtain ⟨hJ, rfl⟩ := guardJ_some h
      exact ⟨vs, (by first | rfl | assumption), hi, hJ, rfl⟩
    · rw [if_neg hi] at h; cases h

theorem chk_ofI {e : ElemTy} {w : Int} {v : Nat} (h : chk H tv (.ofI e w) = some v) :
    ∃ k, H[Call.ofInt e w]? = some k ∧ v = enc k 0 := by
  simp only [chk] at h
  cases hk : H[Call.ofInt e w]? with
  | none => rw [hk] at h; cases h
  | some k => rw [hk] at h; exact ⟨k, (by first | rfl | assumption), (Option.some.inj h).symm⟩

theorem chk_ref {k v : Nat} (h : chk H tv (.ref k) = some v) : ∃ p, tv[k]? = some p ∧ p.1 ≠ J ∧ v = p.1 := by
  simp only [chk] at h
  cases hp : tv[k]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h; simp only at h
    obtain ⟨hJ, rfl⟩ := guardJ_some h
    exact ⟨p, rfl, hJ, rfl⟩

theorem chk_mo {d j v : Nat} (h : chk H tv (.mo d j) = some v) :
    ∃ p, tv[d]? = some p ∧ p.1 = J ∧ j < 2 ^ 64 ∧ v = enc p.2 j := by
  simp only [chk] at h
  cases hp : tv[d]? with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h; simp only at h
    by_cases hc : p.1 = J ∧ j < 2 ^ 64
    · rw [if_pos hc] at h; exact ⟨p, rfl, hc.1, hc.2, (Option.some.inj h).symm⟩
    · rw [if_neg hc] at h; cases h

theorem chk_mmd {ea ec : ElemTy} {m k n : Nat} {A B C : List Ex} {v : Nat}
    (h : chk H tv (.mmd ea ec m k n A B C) = some v) : False := by
  simp [chk] at h

theorem chks_nil {vs : List Nat} (h : chks H tv [] = some vs) : vs = [] := by
  simp only [chks, Option.some.injEq] at h; exact h.symm

theorem chks_cons {x : Ex} {xs : List Ex} {vs : List Nat} (h : chks H tv (x :: xs) = some vs) :
    ∃ v vs', chk H tv x = some v ∧ chks H tv xs = some vs' ∧ vs = v :: vs' := by
  simp only [chks] at h
  cases hx : chk H tv x with
  | none => rw [hx] at h; cases h
  | some v =>
    rw [hx] at h
    simp only at h
    cases hxs : chks H tv xs with
    | none => rw [hxs] at h; cases h
    | some vs' => rw [hxs] at h; exact ⟨v, vs', (by first | rfl | assumption), (by first | rfl | assumption), (Option.some.inj h).symm⟩

theorem chkM_nil {T : List (List Nat)} (h : chkM H tv [] = some T) : T = [] := by
  simp only [chkM, Option.some.injEq] at h; exact h.symm

theorem chkM_cons {r : List Ex} {R : List (List Ex)} {T : List (List Nat)} (h : chkM H tv (r :: R) = some T) :
    ∃ v vs, chks H tv r = some v ∧ chkM H tv R = some vs ∧ T = v :: vs := by
  simp only [chkM] at h
  cases hx : chks H tv r with
  | none => rw [hx] at h; cases h
  | some v =>
    rw [hx] at h
    simp only at h
    cases hxs : chkM H tv R with
    | none => rw [hxs] at h; cases h
    | some vs => rw [hxs] at h; exact ⟨v, vs, (by first | rfl | assumption), (by first | rfl | assumption), (Option.some.inj h).symm⟩

end inv

theorem look_lt {k : Call} {i : Nat} (h : (look τ)[k]? = some i) (hτ : τ.length < 2 ^ 64) : i < 2 ^ 64 := by
  have := look_sound h
  have : i < τ.length := by
    rcases Nat.lt_or_ge i τ.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at this; cases this
  omega

theorem tArith_some {H : Std.HashMap Call Nat} {n : String} {e : ElemTy} {vs : List Nat} (h : tArith H n e vs ≠ J) :
    ∃ k, H[Call.arith n e vs]? = some k ∧ tArith H n e vs = enc k 0 := by
  unfold tArith at h ⊢
  by_cases hc : vs.contains J = true
  · rw [if_pos hc] at h; exact absurd rfl h
  · rw [if_neg hc] at h ⊢
    cases hk : H[Call.arith n e vs]? with
    | none => rw [hk] at h; exact absurd rfl h
    | some k => exact ⟨k, rfl, rfl⟩

/-- One shared definition's entry is sound: a value denotes only values of the definition; a
matrix multiply's index is a table `mma` call on operands that denote only values of its operand
lists. -/
def TVOK (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (D : List Ex) (k : Nat) (p : Nat × Nat) : Prop :=
  match D.getD k default with
  | .mmd ea ec m kk n A B C => p.1 = J ∧ p.2 < 2 ^ 64 ∧ ∃ t : MmaCall, τ[p.2]? = some (.mma t) ∧
      t.ea = ea ∧ t.ec = ec ∧ t.m = m ∧ t.k = kk ∧ t.n = n ∧
      (∀ ys, F2 (Den fm c τ) t.A.toList ys → F2 (Ev fm c D) A ys) ∧
      (∀ ys, F2 (Den fm c τ) t.B.toList ys → F2 (Ev fm c D) B ys) ∧
      (∀ ys, F2 (Den fm c τ) t.C.toList ys → F2 (Ev fm c D) C ys)
  | d => p.1 ≠ J ∧ ∀ y, Den fm c τ p.1 y → Ev fm c D d y

/-- The shared definitions' entries are sound. -/
def TV (fm : FloatModel) (c : Nat → Nat → Nat) (τ : List Call) (D : List Ex) (tv : Array (Nat × Nat)) : Prop :=
  ∀ k p, tv[k]? = some p → TVOK fm c τ D k p

/-- A value entry (not `J`) belongs to a value definition. -/
theorem tv_val (htv : TV fm c τ D tv) {k : Nat} {p : Nat × Nat} (hk : tv[k]? = some p) (hJ : p.1 ≠ J) :
    ∀ y, Den fm c τ p.1 y → Ev fm c D (.ref k) y := by
  have h := htv k p hk
  unfold TVOK at h
  intro y hy
  refine .ref ?_
  cases hD : D.getD k default <;> rw [hD] at h <;> simp only at h
  case mmd => exact absurd h.1 hJ
  all_goals exact h.2 y hy

/-- A `J` entry belongs to a matrix multiply definition. -/
theorem tv_mm (htv : TV fm c τ D tv) {k : Nat} {p : Nat × Nat} (hk : tv[k]? = some p) (hJ : p.1 = J) :
    ∃ ea ec m kk n A B C, D.getD k default = .mmd ea ec m kk n A B C ∧ p.2 < 2 ^ 64 ∧ ∃ t : MmaCall,
      τ[p.2]? = some (.mma t) ∧ t.ea = ea ∧ t.ec = ec ∧ t.m = m ∧ t.k = kk ∧ t.n = n ∧
      (∀ ys, F2 (Den fm c τ) t.A.toList ys → F2 (Ev fm c D) A ys) ∧
      (∀ ys, F2 (Den fm c τ) t.B.toList ys → F2 (Ev fm c D) B ys) ∧
      (∀ ys, F2 (Den fm c τ) t.C.toList ys → F2 (Ev fm c D) C ys) := by
  have h := htv k p hk
  unfold TVOK at h
  cases hD : D.getD k default <;> rw [hD] at h <;> simp only at h
  case mmd ea ec m kk n A B C => exact ⟨ea, ec, m, kk, n, A, B, C, rfl, h.2⟩
  all_goals exact absurd hJ h.1

theorem J_gt_501 : (2 : Nat) ^ 501 < J := by unfold J; exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem chk_ne_J (hτ : τ.length < 2 ^ 64) (htv : TV fm c τ D tv) (e : Ex) (v : Nat) (h : chk (look τ) tv e = some v) : v ≠ J := by
  cases e with
  | lit b => obtain ⟨hb, rfl⟩ := chk_lit h; have := LIT_le_J; omega
  | inp j i => obtain ⟨hb, rfl⟩ := chk_inp h; have := atom_lt hb.1 hb.2; have := J_gt_501; omega
  | ar n e xs => obtain ⟨_, _, _, hJ, rfl⟩ := chk_ar h; exact hJ
  | cv e1 e2 x => obtain ⟨_, k, _, hk, rfl⟩ := chk_cv h; exact enc_ne_J (look_lt hk hτ) (by decide)
  | sum n e init xs => obtain ⟨_, _, _, hJ, rfl⟩ := chk_sum h; exact hJ
  | ofI e w => obtain ⟨k, hk, rfl⟩ := chk_ofI h; exact enc_ne_J (look_lt hk hτ) (by decide)
  | ref k => obtain ⟨p, _, hJ, rfl⟩ := chk_ref h; exact hJ
  | mo d j =>
    obtain ⟨p, hp, hJ, hj, rfl⟩ := chk_mo h
    obtain ⟨_, _, _, _, _, _, _, _, _, hi, _⟩ := tv_mm htv hp hJ
    exact enc_ne_J hi hj
  | mmd => exact (chk_mmd h).elim

theorem chks_length : ∀ (xs : List Ex) (vs : List Nat), chks (look τ) tv xs = some vs → vs.length = xs.length
  | [], vs, h => by rw [chks_nil h]; rfl
  | x :: xs, vs, h => by
    obtain ⟨v, vs', _, h2, rfl⟩ := chks_cons h
    simp [chks_length xs vs' h2]

/-- A small value encodes a literal or an empty sum. -/
theorem chk_small (hτ : τ.length < 2 ^ 64) (e : Ex) (v : Nat) (h : chk (look τ) tv e = some v) (hv : v < LIT)
    (hr : ∀ k, e ≠ .ref k) : Ev fm c D e v := by
  cases e with
  | lit b => obtain ⟨_, rfl⟩ := chk_lit h; exact .lit
  | inp j i => obtain ⟨_, rfl⟩ := chk_inp h; have := atom_ge j i; omega
  | ar n e xs =>
    obtain ⟨_, _, _, hJ, rfl⟩ := chk_ar h
    obtain ⟨k, hk, he⟩ := tArith_some hJ
    rw [he] at hv; have := enc_ge_LIT k 0; omega
  | cv e1 e2 x => obtain ⟨_, k, _, _, rfl⟩ := chk_cv h; have := enc_ge_LIT k 0; omega
  | sum n e init xs =>
    obtain ⟨vs, hvs, hin, hJ, rfl⟩ := chk_sum h
    rcases foldT_cases (look τ) n e init vs with ⟨rfl, he⟩ | he | ⟨k, pre, x, _, _, he⟩
    · have : xs = [] := List.eq_nil_of_length_eq_zero (chks_length xs [] hvs).symm
      subst this
      rw [he]
      have hf := Ev.sum (fm := fm) (c := c) (D := D) (n := n) (e := e) (init := init) (σ := []) F2.nil (by simp)
      simpa [foldR] using hf
    · exact absurd he hJ
    · rw [he] at hv; have := enc_ge_LIT k 0; omega
  | ofI e w => obtain ⟨k, _, rfl⟩ := chk_ofI h; have := enc_ge_LIT k 0; omega
  | ref k => exact absurd rfl (hr k)
  | mo d j => obtain ⟨p, _, _, _, rfl⟩ := chk_mo h; have := enc_ge_LIT p.2 j; omega
  | mmd => exact (chk_mmd h).elim

/-- A value encoding the call `n e` heads a chain of that call. -/
theorem chk_head (hτ : τ.length < 2 ^ 64) (htv : TV fm c τ D tv) (p : Ex) (v : Nat) (h : chk (look τ) tv p = some v) {k : Nat} (hk : v = enc k 0)
    {n : String} {e : ElemTy} {args : List Nat} (hH : (look τ)[Call.arith n e args]? = some k) : notSame n e p = false := by
  have hkb := look_lt hH hτ
  have hτk := look_sound hH
  have ek : ∀ {k' : Call}, (look τ)[k']? = some k → k' = Call.arith n e args := fun hk' => by
    have := look_sound hk'; rw [hτk] at this; exact (Option.some.inj this).symm
  have hge : 2 ^ 600 ≤ v := by rw [hk, enc_eq hkb (by decide)]; omega
  cases p with
  | lit b => obtain ⟨hb, rfl⟩ := chk_lit h; have := LIT_lt_600; omega
  | inp j i =>
    obtain ⟨hb, rfl⟩ := chk_inp h
    have := atom_lt hb.1 hb.2
    have : (2 : Nat) ^ 501 ≤ 2 ^ 600 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  | ar n' e' xs =>
    obtain ⟨_, _, _, hJ, rfl⟩ := chk_ar h
    obtain ⟨k', hk', he⟩ := tArith_some hJ
    rw [he] at hk
    have := (enc_inj (look_lt hk' hτ) (by decide) hk).1; subst this
    have := ek hk'
    simp only [Call.arith.injEq] at this
    obtain ⟨rfl, rfl, _⟩ := this
    simp [notSame]
  | cv e1 e2 x =>
    obtain ⟨_, k', _, hk', rfl⟩ := chk_cv h
    have := (enc_inj (look_lt hk' hτ) (by decide) hk).1; subst this
    have := ek hk'; cases this
  | sum n' e' init xs =>
    obtain ⟨vs, _, hin, hJ, rfl⟩ := chk_sum h
    rcases foldT_cases (look τ) n' e' init vs with ⟨_, he⟩ | he | ⟨k', pre, x, _, hk', he⟩
    · rw [he] at hge; have := LIT_lt_600; omega
    · exact absurd he hJ
    · rw [he] at hk
      have := (enc_inj (look_lt hk' hτ) (by decide) hk).1; subst this
      have := ek hk'
      simp only [Call.arith.injEq] at this
      obtain ⟨rfl, rfl, _⟩ := this
      simp [notSame]
  | ofI e w =>
    obtain ⟨k', hk', rfl⟩ := chk_ofI h
    have := (enc_inj (look_lt hk' hτ) (by decide) hk).1; subst this
    have := ek hk'; cases this
  | ref _ => rfl
  | mo d j =>
    obtain ⟨q, hq, hJ, hj, rfl⟩ := chk_mo h
    obtain ⟨_, _, _, _, _, _, _, _, _, hi, t, hτt, _⟩ := tv_mm htv hq hJ
    have := (enc_inj hi hj hk).1; subst this
    rw [hτk] at hτt; cases hτt
  | mmd => exact (chk_mmd h).elim

theorem perm_range_one {σ : List Nat} (h : σ.Perm (List.range 1)) : σ = [0] := List.perm_singleton.mp (by simpa using h)

mutual
/-- **Soundness of reference expressions.** -/
theorem ev_chk (hτ : τ.length < 2 ^ 64) (htv : TV fm c τ D tv) : ∀ (e : Ex) (v y : Nat), chk (look τ) tv e = some v → Den fm c τ v y → Ev fm c D e y
  | .lit b, v, y, h, hd => by
    obtain ⟨hb, rfl⟩ := chk_lit h; rw [den_lit_inv hd hb]; exact .lit
  | .inp j i, v, y, h, hd => by
    obtain ⟨hb, rfl⟩ := chk_inp h; rw [den_atom_inv hd hb.1 hb.2]; exact .inp
  | .ar n e xs, v, y, h, hd => by
    obtain ⟨vs, hvs, hns, hJ, rfl⟩ := chk_ar h
    obtain ⟨k, hk, he⟩ := tArith_some hJ
    rw [he] at hd
    have hkb := look_lt hk hτ
    have hτk := look_sound hk
    rcases den_enc_inv hd hkb (by decide) with ⟨n', e', xs', ys, h', _, hf, rfl⟩ | ⟨_, _, _, _, h', _⟩ |
        ⟨_, _, _, _, h', _⟩ | ⟨n', e', init, pre, x, ys, σ, h', _, hin, _, hf, hσ, rfl⟩ | ⟨_, _, h', _⟩ <;>
      rw [hτk] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.arith.injEq] at h'
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      exact .ar (evs_chk hτ htv xs _ ys hvs hf)
    · obtain ⟨rfl, rfl, hvs'⟩ := h'
      subst hvs'
      match xs, hvs, hns with
      | [p, q], hvs, hns =>
        obtain ⟨vp, vs1, hp, hvs1, he1⟩ := chks_cons hvs
        obtain ⟨vq, vs2, hq, hvs2, he2⟩ := chks_cons hvs1
        rw [chks_nil hvs2] at he2
        subst he2
        simp only [List.cons.injEq, and_true] at he1
        obtain ⟨rfl, rfl⟩ := he1
        simp only [headOK] at hns
        rcases foldT_cases (look τ) n e init pre with ⟨rfl, hfe⟩ | hfe | ⟨k', pre', x', _, hk', hfe⟩
        · rw [hfe] at hp
          simp only [List.nil_append, List.length_singleton] at hf hσ
          rw [perm_range_one hσ]
          cases hf with
          | cons h1 hf =>
            cases hf
            have ep := chk_small (fm := fm) (c := c) (D := D) hτ p init hp hin (fun k hk => by subst hk; simp [notSame] at hns)
            have eq := ev_chk hτ htv q _ _ hq h1
            exact .ar (.cons ep (.cons eq .nil))
        · exact absurd hfe (chk_ne_J hτ htv p _ hp)
        · have := chk_head hτ htv p _ hp hfe hk'
          rw [this] at hns; cases hns
      | [], hvs, _ => exact absurd (chks_nil hvs) (by simp)
      | [_], hvs, _ =>
        obtain ⟨_, vs1, _, hvs1, he1⟩ := chks_cons hvs
        rw [chks_nil hvs1] at he1; simp at he1
      | _ :: _ :: _ :: _, hvs, _ =>
        have := chks_length _ _ hvs; simp at this
  | .cv e1 e2 x, v, y, h, hd => by
    obtain ⟨v0, k, hv0, hk, rfl⟩ := chk_cv h
    obtain ⟨y', hd', rfl⟩ := den_conv_inv (look_sound hk) (look_lt hk hτ) hd
    exact .cv (ev_chk hτ htv x _ _ hv0 hd')
  | .sum n e init xs, v, y, h, hd => by
    obtain ⟨vs, hvs, hin, hJ, rfl⟩ := chk_sum h
    obtain ⟨ys, σ, hf, hσ, rfl⟩ := den_fold_inv hin vs y hd hJ
    rw [chks_length xs vs hvs] at hσ
    exact .sum (evs_chk hτ htv xs vs ys hvs hf) hσ
  | .ofI e w, v, y, h, hd => by
    obtain ⟨k, hk, rfl⟩ := chk_ofI h
    have hτk := look_sound hk
    rcases den_enc_inv hd (look_lt hk hτ) (by decide) with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
        ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, _, _, _, h', _⟩ | ⟨e', w', h', _, rfl⟩ <;>
      rw [hτk] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.ofInt.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact .ofI
  | .ref k, v, y, h, hd => by
    obtain ⟨p, hp, hJ, rfl⟩ := chk_ref h
    exact tv_val htv hp hJ y hd
  | .mo d j, v, y, h, hd => by
    obtain ⟨p, hp, hJ, hj, rfl⟩ := chk_mo h
    obtain ⟨ea, ec, m, kk, n, A, B, C, hDd, hi, t, hτt, rfl, rfl, rfl, rfl, rfl, hA, hB, hC⟩ := tv_mm htv hp hJ
    rcases den_enc_inv hd hi hj with ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _⟩ |
        ⟨t', A2, B2, C2, h', hA2, hB2, hC2, rfl⟩ | ⟨_, _, _, _, _, _, _, h', _⟩ | ⟨_, _, h', _⟩ <;>
      rw [hτt] at h' <;> simp only [Option.some.injEq, reduceCtorEq, Call.mma.injEq] at h'
    subst h'
    exact .mo hDd (hA _ hA2) (hB _ hB2) (hC _ hC2)
  | .mmd .., v, y, h, _ => (chk_mmd h).elim

theorem evs_chk (hτ : τ.length < 2 ^ 64) (htv : TV fm c τ D tv) :
    ∀ (xs : List Ex) (vs ys : List Nat), chks (look τ) tv xs = some vs → F2 (Den fm c τ) vs ys → F2 (Ev fm c D) xs ys
  | [], vs, ys, h, hf => by rw [chks_nil h] at hf; cases hf; exact .nil
  | x :: xs, vs, ys, h, hf => by
    obtain ⟨v, vs', h1, h2, rfl⟩ := chks_cons h
    cases hf with
    | cons hd hf => exact .cons (ev_chk hτ htv x _ _ h1 hd) (evs_chk hτ htv xs _ _ h2 hf)
end

theorem tv_push {tv : Array (Nat × Nat)} (htv : TV fm c τ D tv) {p : Nat × Nat} (hp : TVOK fm c τ D tv.size p) :
    TV fm c τ D (tv.push p) := by
  intro k w hk
  rw [Array.getElem?_push] at hk
  split at hk
  · next he => subst he; cases hk; exact hp
  · exact htv k w hk

theorem tvsAux_TV (hτ : τ.length < 2 ^ 64) :
    ∀ (ds : List Ex) (tv tv' : Array (Nat × Nat)), tvsAux (look τ) tv ds = some tv' → TV fm c τ D tv →
      (∀ i d, ds[i]? = some d → D.getD (tv.size + i) default = d) → TV fm c τ D tv'
  | [], tv, tv', h, htv, _ => by simp only [tvsAux, Option.some.injEq] at h; subst h; exact htv
  | d :: ds, tv, tv', h, htv, hD => by
    simp only [tvsAux] at h
    have hd0 : D.getD tv.size default = d := by simpa using hD 0 d rfl
    cases hc : defVal (look τ) tv d with
    | none => rw [hc] at h; cases h
    | some p =>
      rw [hc] at h
      simp only at h
      refine tvsAux_TV hτ ds (tv.push p) tv' h (tv_push htv ?_) fun i d' hd' => ?_
      · unfold TVOK
        rw [hd0]
        cases d
        case mmd ea ec m kk n A B C =>
          simp only [defVal] at hc
          cases ha : chks (look τ) tv A <;> cases hb : chks (look τ) tv B <;> cases hcc : chks (look τ) tv C <;>
            simp only [ha, hb, hcc, reduceCtorEq] at hc
          rename_i a b cl
          cases hi : (look τ)[Call.mma ⟨ea, ec, m, kk, n, a.toArray, b.toArray, cl.toArray⟩]? with
          | none => rw [hi] at hc; cases hc
          | some i =>
            rw [hi] at hc; simp only [Option.some.injEq] at hc; subst hc
            refine ⟨rfl, look_lt hi hτ, _, look_sound hi, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
            · intro ys hy; exact evs_chk hτ htv A a ys ha hy
            · intro ys hy; exact evs_chk hτ htv B b ys hb hy
            · intro ys hy; exact evs_chk hτ htv C cl ys hcc hy
        all_goals
          simp only [defVal, Option.map_eq_some_iff] at hc
          obtain ⟨v, hv, rfl⟩ := hc
          exact ⟨chk_ne_J hτ htv _ v hv, fun y hy => ev_chk hτ htv _ v y hv hy⟩
      · have := hD (i + 1) d' (by simpa using hd')
        rw [← this]; congr 1; simp; omega

theorem tvsOf_TV (hτ : τ.length < 2 ^ 64) {tv : Array (Nat × Nat)} (h : tvsOf (look τ) D = some tv) : TV fm c τ D tv :=
  tvsAux_TV hτ D #[] tv h (fun k v hk => by simp at hk) (fun i d hd => by simpa [List.getD_eq_getElem?_getD, hd])

/-- **The certificate's step.** A term memory that encodes the reference expressions denotes only
values of them. -/
theorem ev_memT (hτ : τ.length < 2 ^ 64) (htv : TV fm c τ D tv) :
    ∀ (R : List (List Ex)) (T m : List (List Nat)), chkM (look τ) tv R = some T → F2 (F2 (Den fm c τ)) T m →
      F2 (F2 (Ev fm c D)) R m
  | [], T, m, h, hm => by rw [chkM_nil h] at hm; cases hm; exact .nil
  | r :: R, T, m, h, hm => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := chkM_cons h
    cases hm with
    | cons hd hm => exact .cons (evs_chk hτ htv r _ _ h1 hd) (ev_memT hτ htv R _ _ h2 hm)

/-- **The certificate's step**, with the shared definitions `D`. -/
theorem ev_mem (hτ : τ.length < 2 ^ 64) (D : List Ex) (tv : Array (Nat × Nat)) (hD : tvsOf (look τ) D = some tv)
    (R : List (List Ex)) (T m : List (List Nat)) (h : chkM (look τ) tv R = some T) (hm : F2 (F2 (Den fm c τ)) T m) :
    F2 (F2 (Ev fm c D)) R m :=
  ev_memT hτ (tvsOf_TV hτ hD) R T m h hm

end TIV.Meta.Par

namespace TIV.Meta.Par

open TIV.Sem

/-- The term memory the reference expressions encode (empty if they do not). -/
def refT (τ : List Call) (D : List Ex) (R : List (List Ex)) : List (List Nat) :=
  match tvsOf (look τ) D with
  | some tv => (chkM (look τ) tv R).getD []
  | none => []

/-- The reference expressions are encoded in the table. -/
def refOK (τ : List Call) (D : List Ex) (R : List (List Ex)) : Bool :=
  (match tvsOf (look τ) D with
   | some tv => (chkM (look τ) tv R).isSome
   | none => false) && decide (τ.length < 2 ^ 64)

/-- **The certificate's step, packaged:** with the reference expressions encoded in the table, a
memory the term memory denotes is a value of them. Stated for any table, so a certificate never
unfolds its own (large) table or reference. -/
theorem ev_ref {fm : FloatModel} {c : Nat → Nat → Nat} {τ : List Call} {D : List Ex} {R : List (List Ex)}
    {m : List (List Nat)} (h : refOK τ D R = true) (hm : F2 (F2 (Den fm c τ)) (refT τ D R) m) :
    F2 (F2 (Ev fm c D)) R m := by
  unfold refOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, hl⟩ := h
  have hl := of_decide_eq_true hl
  unfold refT at hm
  revert hm h1
  cases hD : tvsOf (look τ) D with
  | none => intro _ h1; cases h1
  | some tv =>
    intro hm h1
    dsimp only at hm h1
    cases hT : chkM (look τ) tv R with
    | none => rw [hT] at h1; cases h1
    | some T' =>
      rw [hT] at hm
      exact ev_mem hl D tv hD R T' m hT hm

end TIV.Meta.Par
