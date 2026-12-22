/-
Lean-checked contract vacuity (spec §6.2): a decidable enumeration of the integer arguments that,
when it finds no assignment satisfying the ranges and relations, proves that the contract admits no
launch state at all (so `INVALID_INPUT` comes with a kernel-checked contradiction).
Scope: every integer argument has an explicit `signed_min` and `signed_max`.
-/
import TIV.Meta.ContractSem

namespace TIV.Contract

open TIV TIV.Sem

/-- Integer bindings with explicit ranges: (index, width, lo, hi); `none` if some range is missing. -/
def intSpecL : List (Nat × Binding) → Option (List (Nat × Nat × Int × Int))
  | [] => some []
  | (i, .integer w (some lo) (some hi)) :: rest => (intSpecL rest).map ((i, w, lo, hi) :: ·)
  | (_, .integer _ _ _) :: _ => none
  | (_, .pointer _ _) :: rest => intSpecL rest

/-- All assignments of signed values within the ranges. -/
def assignments : List (Nat × Nat × Int × Int) → List (List (Nat × Nat × Int))
  | [] => [[]]
  | (i, w, lo, hi) :: rest =>
    (List.range (hi - lo + 1).toNat).flatMap fun (k : Nat) => (assignments rest).map ((i, w, lo + (k : Int)) :: ·)

def intsOfAssign (a : List (Nat × Nat × Int)) (i : Nat) : Option Nat :=
  (a.find? (·.1 == i)).map fun (_, w, sv) => ofInt w sv

def relationsHold (c : Contract) (ints : Nat → Option Nat) : Bool :=
  c.relations.all fun r =>
    match termValue c ints r.signed r.lhs, termValue c ints r.signed r.rhs with
    | some x, some y => match r.op with | "le" => decide (x ≤ y) | "lt" => decide (x < y) | _ => x == y
    | _, _ => false

/-- `true` when the enumeration proves the contract admits no launch state. -/
def vacuousB (c : Contract) : Bool :=
  match intSpecL c.args with
  | some spec => (assignments spec).all fun a => !relationsHold c (intsOfAssign a)
  | none => false

theorem ofInt_toSigned (w v : Nat) (hv : v < 2 ^ w) : ofInt w (toSigned w v) = v := by
  unfold ofInt toSigned
  split
  · have h1 : ((v : Int) - 2 ^ w) % (2 ^ w : Int) = (v : Int) % (2 ^ w : Int) := by
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    rw [h1, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)]; simp
  · rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)]; simp

theorem mem_assignments (g : Nat × Nat × Int × Int → Int) : ∀ (spec : List (Nat × Nat × Int × Int)),
    (∀ e ∈ spec, e.2.2.1 ≤ g e ∧ g e ≤ e.2.2.2) → spec.map (fun e => (e.1, e.2.1, g e)) ∈ assignments spec
  | [], _ => by simp [assignments]
  | (i, w, lo, hi) :: rest, hr => by
    simp only [assignments, List.map_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    have h0 := hr (i, w, lo, hi) (by simp)
    simp only at h0
    have e : lo + ((g (i, w, lo, hi) - lo).toNat : Int) = g (i, w, lo, hi) := by omega
    exact ⟨(g (i, w, lo, hi) - lo).toNat, by omega, _,
      mem_assignments g rest (fun e he => hr e (List.mem_cons_of_mem _ he)), by rw [e]⟩

theorem intSpecL_sound : ∀ (args : List (Nat × Binding)) (spec : List (Nat × Nat × Int × Int)),
    intSpecL args = some spec →
      (∀ e ∈ spec, (e.1, Binding.integer e.2.1 (some e.2.2.1) (some e.2.2.2)) ∈ args) ∧
      (∀ p ∈ args, ∀ w lo hi, p.2 = .integer w lo hi → ∃ e ∈ spec, e.1 = p.1 ∧ e.2.1 = w ∧ lo = some e.2.2.1 ∧ hi = some e.2.2.2)
  | [], spec, h => by simp [intSpecL] at h; subst h; simp
  | (i, .integer w (some lo) (some hi)) :: rest, spec, h => by
    simp only [intSpecL, Option.map_eq_some_iff] at h
    obtain ⟨spec', h', rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := intSpecL_sound rest spec' h'
    refine ⟨fun e he => ?_, fun p hp w' lo' hi' hb => ?_⟩
    · simp only [List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih1 e he)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp at hb; obtain ⟨rfl, rfl, rfl⟩ := hb; exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
      · obtain ⟨e, he, h1⟩ := ih2 p hp w' lo' hi' hb; exact ⟨e, List.mem_cons_of_mem _ he, h1⟩
  | (_, .integer _ none _) :: _, _, h => by simp [intSpecL] at h
  | (_, .integer _ (some _) none) :: _, _, h => by simp [intSpecL] at h
  | (i, .pointer a off) :: rest, spec, h => by
    simp only [intSpecL] at h
    obtain ⟨ih1, ih2⟩ := intSpecL_sound rest spec h
    refine ⟨fun e he => List.mem_cons_of_mem _ (ih1 e he), fun p hp w lo hi hb => ?_⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp at hb
    · exact ih2 p hp w lo hi hb

/-- **Vacuity.** If the enumeration finds no assignment of the integer arguments satisfying the
ranges and relations, the contract admits no launch state. -/
theorem vacuousB_sound (c : Contract) (h : vacuousB c = true) (L : Launch) : c.admitsLaunch L = false := by
  unfold vacuousB at h
  split at h
  · rename_i spec hs
    obtain ⟨hsp1, hsp2⟩ := intSpecL_sound c.args spec hs
    rw [Bool.eq_false_iff]
    intro ha
    simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
      List.mem_range] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, hbound⟩, hargs⟩, hrel⟩, _⟩ := ha
    let ints : Nat → Option Nat := fun i => match L.args[i]? with | some (.int v) => some v | _ => none
    -- every spec entry's argument is an integer within its range
    have hent : ∀ e ∈ spec, ∃ v, L.args[e.1]? = some (.int v) ∧ v < 2 ^ e.2.1 ∧
        e.2.2.1 ≤ toSigned e.2.1 v ∧ toSigned e.2.1 v ≤ e.2.2.2 := by
      intro e he
      have := hargs _ (hsp1 e he)
      revert this
      cases hx : L.args[e.1]? with
      | none => simp [hx]
      | some x => cases x with
        | ptr _ _ => simp [hx]
        | int v => intro hv; simp [hx, Bool.and_eq_true, decide_eq_true_eq] at hv; exact ⟨v, rfl, hv.1.1, hv.1.2, hv.2⟩
    let g : Nat × Nat × Int × Int → Int := fun e => match L.args[e.1]? with
      | some (.int v) => toSigned e.2.1 v
      | _ => 0
    have hmem := mem_assignments g spec (fun e he => by
      obtain ⟨v, hv, -, hlo, hhi⟩ := hent e he
      simp only [g, hv]; exact ⟨hlo, hhi⟩)
    have hall := (List.all_eq_true.mp h) _ hmem
    -- the assignment induces exactly the launch's integer arguments
    have hfun : intsOfAssign (spec.map fun e => (e.1, e.2.1, g e)) = ints := by
      funext i
      simp only [intsOfAssign, ints]
      cases hf : List.find? (fun x => x.1 == i) (spec.map fun e => (e.1, e.2.1, g e)) with
      | some x =>
        have hxm := List.mem_of_find?_eq_some hf
        have hxi := List.find?_some hf
        simp only [beq_iff_eq] at hxi
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxm
        simp only at hxi
        subst hxi
        obtain ⟨v, hv, hvw, -, -⟩ := hent e he
        simp only [Option.map_some, g, hv, ofInt_toSigned _ _ hvw]
      | none =>
        simp only [Option.map_none]
        cases hx : L.args[i]? with
        | none => rfl
        | some x =>
          cases x with
          | ptr _ _ => rfl
          | int v =>
            exfalso
            have hi : i < L.args.length := by
              rcases (List.getElem?_eq_some_iff.mp hx) with ⟨h, _⟩; exact h
            obtain ⟨p, hp, hpi⟩ := hbound i hi
            have hpa := hargs p hp
            revert hpa
            cases hb : p.2 with
            | pointer a off =>
              intro hpa
              rw [hpi, hx] at hpa
              simp at hpa
            | integer w lo hi' =>
              intro _
              obtain ⟨e, he, he1, -⟩ := hsp2 p hp w lo hi' hb
              have := List.find?_eq_none.mp hf (e.1, e.2.1, g e) (List.mem_map_of_mem he)
              simp [he1, hpi] at this
    rw [hfun] at hall
    simp only [relationsHold, Bool.not_eq_true', List.all_eq_false] at hall
    obtain ⟨r, hr, hnr⟩ := hall
    exact hnr (hrel r hr)
  · cases h

end TIV.Contract
