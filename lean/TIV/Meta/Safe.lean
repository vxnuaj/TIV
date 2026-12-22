/-
TIVSafe (spec §5.2): `∀ L, C L → Defined P L`, the source kernel's safety on every launch a
contract admits. For contracts whose integer arguments are all bounded: the admitted argument lists
are finitely many (`argCands`), initial memory contents do not matter (`Meta.defined_of_taint_contents`),
so one canonical run per argument list decides safety (`safe_of_safeB`).
-/
import TIV.Meta.DataIndep
import TIV.Meta.Vacuity

namespace TIV.Meta

open TIV TIV.Sem TIV.Contract

/-- **TIVSafe (spec §5.2).** -/
def TIVSafe (P : Op) (C : Launch → Prop) : Prop := ∀ L, C L → Defined execModel P L

/-- The cartesian product of option lists. -/
def prodL : List (List α) → List (List α)
  | [] => [[]]
  | o :: os => o.flatMap fun x => (prodL os).map (x :: ·)

theorem mem_prodL : ∀ (os : List (List α)) (l : List α), l.length = os.length →
    (∀ i (h1 : i < l.length) (h2 : i < os.length), l[i] ∈ os[i]) → l ∈ prodL os
  | [], [], _, _ => by simp [prodL]
  | o :: os, x :: l, hl, h => by
    simp only [prodL, List.mem_flatMap, List.mem_map]
    refine ⟨x, h 0 (by simp) (by simp), l, mem_prodL os l (by simpa using hl) (fun i h1 h2 => ?_), rfl⟩
    have := h (i + 1) (by simpa using h1) (by simpa using h2)
    simpa using this
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The values argument `i` can take under the contract (empty when unbounded or unsupported). -/
def argOptions (c : Contract) (i : Nat) : List LArg :=
  match c.args.find? (·.1 == i) with
  | some (_, .pointer a off) =>
    match c.allocs.findIdx? (·.id == a) with
    | some k => [.ptr k off]
    | none => []
  | some (_, .integer w lo hi) =>
    let l := lo.getD (-(2 ^ (w - 1) : Int))
    let h := hi.getD (2 ^ (w - 1) - 1)
    (List.range (h - l + 1).toNat).map fun (d : Nat) => LArg.int (ofInt w (l + (d : Int)))
  | _ => []

def argCands (c : Contract) : List (List LArg) := prodL ((List.range c.args.length).map (argOptions c))

/-- The initial contents `zeroLaunch` gives an allocation: its fixed contents, else zeros. -/
def initOf (a : Allocation) : List Nat :=
  match a.init with
  | some v => if v.length = a.count then v else List.replicate a.count 0
  | none => List.replicate a.count 0

theorem initOf_length (a : Allocation) : (initOf a).length = a.count := by
  unfold initOf; split
  · split <;> simp_all
  · simp

/-- The admitted launch with these arguments and zero initial contents (fixed contents for globals). -/
def zeroLaunch (c : Contract) (args : List LArg) : Launch :=
  { grid := c.grid, allocs := c.allocs.map fun a => (a.elem, initOf a, a.writable), args }

/-- Every integer argument of the contract is bounded on both sides. -/
def boundedC (c : Contract) : Bool :=
  c.args.all fun (_, b) => match b with
    | .integer _ (some _) (some _) => true
    | .integer w _ _ => decide (1 ≤ w ∧ w ≤ 8)
    | .pointer .. => true

/-- Decidable form of `TIVSafe` for contracts with bounded integer arguments. -/
def safeB (c : Contract) (P : Op) : Bool :=
  match elabKernel P with
  | none => false
  | some K =>
    boundedC c && (tchk K.body (fun _ => false)).isSome &&
      (argCands c).all fun args =>
        !(c.admitsLaunch (zeroLaunch c args)) ||
          match handle Oracle.canonical (program execModel P (zeroLaunch c args)) (zeroLaunch c args).initState with
          | (.ok (), s) => raceFreeFast s.trace.toList
          | _ => false

theorem elemTy_beq : ∀ a b : ElemTy, (a == b) = true → a = b := by
  intro a
  induction a with
  | int w => intro b h; cases b <;> simp_all [BEq.beq, instBEqElemTy.beq]
  | float s => intro b h; cases b <;> simp_all [BEq.beq, instBEqElemTy.beq]
  | ptr p attr ih =>
    intro b h; cases b with
    | ptr q attr' =>
      simp only [BEq.beq, instBEqElemTy.beq, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have e2 : attr = attr' := by
        have : (attr == attr') = true := h2
        simpa using this
      rw [ih q h1, e2]
    | _ => simp_all [BEq.beq, instBEqElemTy.beq]

/-- An admitted launch's allocations have exactly the contract's shapes. -/
theorem admits_shapes {c : Contract} {L : Launch} (h : c.admitsLaunch L = true) :
    allocShapes L = c.allocs.map fun a => (a.elem, a.count, a.writable) := by
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, hall⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  unfold allocShapes
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  have := hall (c.allocs[i], L.allocs[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨he, hc⟩, hw⟩, _⟩ := this
  simp [elemTy_beq _ _ he, hc, hw]

theorem zeroLaunch_shapes (c : Contract) (args : List LArg) :
    allocShapes (zeroLaunch c args) = c.allocs.map fun a => (a.elem, a.count, a.writable) := by
  simp [allocShapes, zeroLaunch, initOf_length]

/-- Admission depends only on the grid, the allocation shapes and the arguments. -/
theorem admits_congr (c : Contract) {L L' : Launch} (hg : L.grid = L'.grid) (hs : allocShapes L = allocShapes L')
    (ha : L.args = L'.args) : c.admitsShape L = c.admitsShape L' := by
  have hl : L.allocs.length = L'.allocs.length := by
    have := congrArg List.length hs; simpa [allocShapes] using this
  have hz : (c.allocs.zip L.allocs).all (fun (a, (e, vals, wr)) =>
        e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) =
      (c.allocs.zip L'.allocs).all (fun (a, (e, vals, wr)) =>
        e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) := by
    have key : ∀ (xs : List Allocation) (ys ys' : List (ElemTy × List Nat × Bool)),
        ys.map (fun (e, v, w) => (e, v.length, w)) = ys'.map (fun (e, v, w) => (e, v.length, w)) →
        (xs.zip ys).all (fun (a, (e, vals, wr)) => e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) =
        (xs.zip ys').all (fun (a, (e, vals, wr)) => e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) := by
      intro xs
      induction xs with
      | nil => intro _ _ _; simp
      | cons x xs ih =>
        intro ys ys' h
        match ys, ys', h with
        | [], [], _ => rfl
        | (e, v, w) :: ys, (e', v', w') :: ys', h =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, hv, rfl⟩, h⟩ := h
          simp only [List.zip_cons_cons, List.all_cons, hv, ih ys ys' h]
        | [], _ :: _, h => simp at h
        | _ :: _, [], h => simp at h
    exact key c.allocs L.allocs L'.allocs hs
  simp only [Contract.admitsShape, hg, hl, hz, ha]

theorem fixed_zero_aux : ∀ (as : List Allocation) (ls : List (ElemTy × List Nat × Bool)),
    (as.zip ls).all (fun (a, (e, vals, wr)) => e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) = true →
    (as.zip ls).all (fun (a, (_, vals, _)) => match a.init with | some v => vals == v | none => true) = true →
    as.length = ls.length →
    (as.zip (as.map fun a => (a.elem, initOf a, a.writable))).all
      (fun (a, (_, vals, _)) => match a.init with | some v => vals == v | none => true) = true
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, (e, vals, wr) :: ls, h1, h2, h3 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.map_cons] at h1 h2 ⊢
    refine ⟨?_, fixed_zero_aux as ls h1.2 h2.2 (by simpa using h3)⟩
    have h2a := h2.1
    revert h2a
    unfold initOf
    cases a.init with
    | none => simp
    | some v =>
      simp only [beq_iff_eq]
      intro hv
      subst hv
      have hl : vals.length = a.count := by
        have := h1.1; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; exact this.1.1.2
      simp [hl]

theorem admits_grid {c : Contract} {L : Launch} (h : c.admitsLaunch L = true) : L.grid = c.grid := by
  have h0 := h
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
  exact h0.1.1.1.1.1.1.1

/-- The zero launch of an admitted launch's arguments is admitted. -/
theorem admitsLaunch_zero {c : Contract} {L : Launch} (hL : c.admitsLaunch L = true) :
    c.admitsLaunch (zeroLaunch c L.args) = true := by
  have hs := (Bool.and_eq_true _ _).mp hL
  have hg : (zeroLaunch c L.args).grid = L.grid := by simp [zeroLaunch, admits_grid hL]
  have hsh : allocShapes (zeroLaunch c L.args) = allocShapes L := by rw [zeroLaunch_shapes, admits_shapes hL]
  unfold Contract.admitsLaunch
  rw [Bool.and_eq_true]
  refine ⟨by rw [admits_congr c hg hsh rfl]; exact hs.1, ?_⟩
  have h0 := hs.1
  simp only [Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
  unfold Contract.fixedOK zeroLaunch
  exact fixed_zero_aux c.allocs L.allocs h0.1.1.1.1.2 hs.2 h0.1.1.1.1.1.2.symm

/-- Each argument of an admitted launch is among the contract's options for it. -/
theorem admits_arg_mem {c : Contract} {L : Launch} (hb : boundedC c = true) (h : c.admitsLaunch L = true)
    (i : Nat) (hi : i < L.args.length) : L.args[i] ∈ argOptions c i := by
  have h0 := h
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, hcov⟩, hbind⟩, _⟩, _⟩ := h0
  have hany := hcov i (List.mem_range.mpr hi)
  obtain ⟨x, hx, hxi⟩ := List.any_eq_true.mp hany
  cases hf : c.args.find? (·.1 == i) with
  | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simpa using hxi)
  | some y =>
    obtain ⟨j, b⟩ := y
    have hy := List.mem_of_find?_eq_some hf
    have hj : j = i := by have := List.find?_some hf; simpa using this
    subst hj
    have hbd := List.all_eq_true.mp hb (j, b) hy
    have hbi := hbind (j, b) hy
    simp only [argOptions, hf]
    simp only [List.getElem?_eq_getElem hi] at hbi
    cases b with
    | pointer a off =>
      cases hl : L.args[j] with
      | ptr k off' =>
        rw [hl] at hbi
        simp only [Bool.and_eq_true, beq_iff_eq] at hbi
        obtain ⟨ho, hk⟩ := hbi
        dsimp only
        rw [hk]; simp [ho]
      | int v => rw [hl] at hbi; simp at hbi
    | integer w lo hi' =>
      cases hl : L.args[j] with
      | ptr k off' => rw [hl] at hbi; simp at hbi
      | int v =>
        rw [hl] at hbi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
        obtain ⟨⟨hv, hlo⟩, hhi⟩ := hbi
        have hrng : (lo.isNone ∨ hi'.isNone) → 1 ≤ w ∧ w ≤ 8 := by
          intro hn
          cases lo <;> cases hi' <;> simp_all
        have e1 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
        have hsr : -(2 ^ (w - 1) : Int) ≤ Contract.toSigned w v ∧ Contract.toSigned w v ≤ 2 ^ (w - 1) - 1 ∨ w = 0 := by
          rcases Nat.eq_zero_or_pos w with h0 | h0
          · exact Or.inr h0
          · left
            have e3 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
              rw [show w = (w - 1) + 1 by omega, Int.pow_succ]; simp [Int.mul_comm]
            have hv' : (v : Int) < (2 : Int) ^ w := by exact_mod_cast hv
            unfold Contract.toSigned
            have e4 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by norm_cast
            split
            · rename_i hc
              have : ((2 ^ (w - 1) : Nat) : Int) ≤ (v : Int) := by exact_mod_cast hc
              rw [e4] at this; omega
            · rename_i hc
              have : (v : Int) < ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast (Nat.lt_of_not_le hc)
              rw [e4] at this; omega
        have hL : lo.getD (-(2 ^ (w - 1) : Int)) ≤ Contract.toSigned w v := by
          cases lo with
          | some l => simpa using hlo
          | none => rcases hsr with h | h; · simpa using h.1
                    · exact absurd h (by have := hrng (Or.inl rfl); omega)
        have hH : Contract.toSigned w v ≤ hi'.getD (2 ^ (w - 1) - 1) := by
          cases hi' with
          | some hh => simpa using hhi
          | none => rcases hsr with h | h; · simpa using h.2
                    · exact absurd h (by have := hrng (Or.inr rfl); omega)
        simp only [List.mem_map, List.mem_range]
        refine ⟨(Contract.toSigned w v - lo.getD (-(2 ^ (w - 1) : Int))).toNat, by omega, ?_⟩
        rw [show lo.getD (-(2 ^ (w - 1) : Int)) + ((Contract.toSigned w v - lo.getD (-(2 ^ (w - 1) : Int))).toNat : Int)
          = Contract.toSigned w v by omega, Contract.ofInt_toSigned w v hv]

theorem admits_mem {c : Contract} {L : Launch} (hb : boundedC c = true) (h : c.admitsLaunch L = true) :
    L.args ∈ argCands c := by
  have h0 := h
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, _⟩, _⟩, _⟩, _⟩ := h0
  apply mem_prodL _ _ (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact admits_arg_mem hb h i h1

/-- **TIVSafe from the decidable check.** -/
theorem safe_of_safeB (c : Contract) (P : Op) (h : safeB c P = true) :
    TIVSafe P (fun L => c.admitsLaunch L = true) := by
  intro L hL
  unfold safeB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true] at h
    obtain ⟨⟨hb, outs, ht⟩, hall⟩ := h
    have hsh : allocShapes (zeroLaunch c L.args) = allocShapes L := by
      rw [zeroLaunch_shapes, admits_shapes hL]
    have hadm : c.admitsLaunch (zeroLaunch c L.args) = true := admitsLaunch_zero hL
    have hc := hall L.args (admits_mem hb hL)
    rw [hadm] at hc
    simp only [Bool.not_true, Bool.false_or] at hc
    split at hc
    · rename_i s hs
      have hg : (zeroLaunch c L.args).grid = L.grid := by
        have h0 := hL
        simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨⟨⟨⟨⟨⟨hg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h0
        simp [zeroLaunch, hg]
      exact defined_of_taint_contents execModel execModel_mmaSize P (zeroLaunch c L.args) L K hK outs ht hsh rfl hg
        s hs (raceFreeFast_sound _ hc)
    · cases hc

end TIV.Meta
