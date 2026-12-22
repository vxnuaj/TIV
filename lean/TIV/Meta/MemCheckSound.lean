/-
The executable memory-model checker decides the axiomatic model.

`legalB_iff` and `racyB_iff`: for every list of events, `legalB` and `racyB` (`Sem/MemCheck.lean`)
are true exactly when the execution is `Legal`, respectively has a consistent witness with a data
race (`RacyExec`). Proof:
- `closure_iff`: the Floyd–Warshall closure is the transitive closure of in-range edges;
- clause by clause, each Boolean check equals its Prop for well-formed finite witnesses;
- soundness: every enumerated witness is well formed;
- completeness: a consistent witness normalizes (reads-from kept on reads, coherence listed per
  location) to an enumerated one with no more happens-before (`Sub`), which is still consistent and
  keeps every race.
So every litmus verdict (`lean/TIV/Litmus`) is a verdict of the Prop model (`verdict`).
-/
import TIV.Sem.MemCheck

open TIV TIV.Sem TIV.Sem.MM

namespace TIV.Sem.MM.Sound

/-! ### Floyd–Warshall computes the transitive closure -/

section
variable (n : Nat) (r : Nat → Nat → Bool)

/-- Paths of in-range edges whose intermediate vertices are below `k`. -/
inductive Via (k : Nat) : Nat → Nat → Prop
  | edge {a b} : a < n → b < n → r a b = true → Via k a b
  | trans {a b c} : c < k → Via k a c → Via k c b → Via k a b

def step (m : Array (Array Bool)) (k : Nat) : Array (Array Bool) :=
  m.mapIdx fun i row => row.mapIdx fun j b => b || ((m[i]!)[k]! && (m[k]!)[j]!)

def m0 : Array (Array Bool) := (Array.range n).map fun i => (Array.range n).map fun j => r i j

theorem closureM_eq (k : Nat) : (List.range k).foldl (step) (m0 n r) = (List.range k).foldl (fun m k => step m k) (m0 n r) := rfl

/-- The matrix is `n × n`. -/
def Sq (m : Array (Array Bool)) : Prop := m.size = n ∧ ∀ i < n, (m[i]!).size = n

theorem sq_m0 : Sq n (m0 n r) := by
  refine ⟨by simp [m0], fun i hi => ?_⟩
  simp [m0, getElem!_def, hi]

theorem sq_step {m : Array (Array Bool)} (h : Sq n m) (k : Nat) : Sq n (step m k) := by
  refine ⟨by simp [step, h.1], fun i hi => ?_⟩
  simp only [step]
  rw [getElem!_pos _ i (by simp [h.1]; exact hi), Array.getElem_mapIdx]
  simp only [Array.size_mapIdx]
  have := h.2 i hi
  rw [getElem!_pos _ i (by rw [h.1]; exact hi)] at this
  exact this

theorem get_step {m : Array (Array Bool)} (h : Sq n m) (k : Nat) {i j : Nat} (hi : i < n) (hj : j < n) :
    ((step m k)[i]!)[j]! = (((m[i]!)[j]! || ((m[i]!)[k]! && (m[k]!)[j]!))) := by
  obtain ⟨h1, h2⟩ := h
  have hi' : i < m.size := by rw [h1]; exact hi
  have hrow : j < (m[i]'hi').size := by have := h2 i hi; rw [getElem!_pos m i hi'] at this; omega
  have e1 : (step m k)[i]! = (m[i]'hi').mapIdx fun j' b => b || ((m[i]!)[k]! && (m[k]!)[j']!) := by
    unfold step; rw [getElem!_pos _ i (by simpa using hi'), Array.getElem_mapIdx]
  rw [e1, getElem!_pos _ j (by simpa using hrow), Array.getElem_mapIdx]
  simp only [getElem!_pos m i hi']
  rw [getElem!_pos (m[i]) j hrow]

theorem get_m0 {i j : Nat} (hi : i < n) (hj : j < n) : ((m0 n r)[i]!)[j]! = r i j := by
  simp [m0, getElem!_def, hi, hj]

theorem via_succ {k a b : Nat} (h : Via n r (k + 1) a b) :
    Via n r k a b ∨ (Via n r k a k ∧ Via n r k k b) := by
  induction h with
  | edge ha hb hr => exact Or.inl (.edge ha hb hr)
  | @trans a b c hc _ _ ih1 ih2 =>
    by_cases hck : c = k
    · subst hck
      have l : Via n r c a c := by rcases ih1 with h | h; exact h; exact h.1
      have rr : Via n r c c b := by rcases ih2 with h | h; exact h; exact h.2
      exact Or.inr ⟨l, rr⟩
    · have hc' : c < k := by omega
      rcases ih1 with h1 | ⟨h1, h1'⟩ <;> rcases ih2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl (.trans hc' h1 h2)
      · exact Or.inr ⟨.trans hc' h1 h2, h2'⟩
      · exact Or.inr ⟨h1, .trans hc' h1' h2⟩
      · exact Or.inr ⟨h1, h2'⟩

theorem via_mono {k k' a b : Nat} (hk : k ≤ k') (h : Via n r k a b) : Via n r k' a b := by
  induction h with
  | edge ha hb hr => exact .edge ha hb hr
  | trans hc _ _ ih1 ih2 => exact .trans (by omega) ih1 ih2

theorem via_range {k a b : Nat} (h : Via n r k a b) : a < n ∧ b < n := by
  induction h with
  | edge ha hb _ => exact ⟨ha, hb⟩
  | trans _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- After `k` rounds the matrix holds exactly the paths through vertices below `k`. -/
theorem fw_inv : ∀ k ≤ n, Sq n ((List.range k).foldl step (m0 n r)) ∧
    ∀ i < n, ∀ j < n, (((List.range k).foldl step (m0 n r))[i]!)[j]! = true ↔ Via n r k i j := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨sq_m0 n r, fun i hi j hj => ?_⟩
    simp only [List.range_zero, List.foldl_nil, get_m0 n r hi hj]
    constructor
    · exact fun h => .edge hi hj h
    · intro h
      cases h with
      | edge _ _ h => exact h
      | trans hc _ _ => omega
  | succ k ih =>
    intro hk
    obtain ⟨hs, he⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨sq_step n hs k, fun i hi j hj => ?_⟩
    rw [get_step n hs k hi hj]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rw [he i hi j hj, he i hi k (by omega), he k (by omega) j hj]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact via_mono n r (by omega) h
      · exact .trans (by omega) (via_mono n r (by omega) h1) (via_mono n r (by omega) h2)
    · intro h; exact via_succ n r h

theorem closure_iff {i j : Nat} : closure n r i j = true ↔
    Relation.TransGen (fun a b => a < n ∧ b < n ∧ r a b = true) i j := by
  unfold closure closureM
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, hj⟩, h⟩
    have hv := ((fw_inv n r n (Nat.le_refl _)).2 i hi j hj).mp h
    clear h
    induction hv with
    | edge ha hb hr => exact .single ⟨ha, hb, hr⟩
    | trans _ _ _ ih1 ih2 =>
      exact Relation.TransGen.trans (ih1 (via_range n r (by assumption)).1 (via_range n r (by assumption)).2)
        (ih2 (via_range n r (by assumption)).1 (via_range n r (by assumption)).2)
  · intro h
    have hr : i < n ∧ j < n ∧ Via n r n i j := by
      induction h with
      | single h => exact ⟨h.1, h.2.1, .edge h.1 h.2.1 h.2.2⟩
      | tail _ h2 ih => exact ⟨ih.1, h2.2.1, .trans h2.1 ih.2.2 (.edge h2.1 h2.2.1 h2.2.2)⟩
    exact ⟨⟨hr.1, hr.2.1⟩, ((fw_inv n r n (Nat.le_refl _)).2 i hr.1 j hr.2.1).mpr hr.2.2⟩

end


/-! ### Clause-by-clause correspondence -/

theorem kind_beq (a b : Kind) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide
theorem ord_beq (a b : Ordering) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide

theorem tg_mono {R1 R2 : Nat → Nat → Prop} (h : ∀ a b, R1 a b → R2 a b) {a b : Nat} (h1 : Relation.TransGen R1 a b) :
    Relation.TransGen R2 a b := by
  induction h1 with
  | single h' => exact .single (h _ _ h')
  | tail _ h' ih => exact .tail ih (h _ _ h')

theorem tg_iff {R1 R2 : Nat → Nat → Prop} (h : ∀ a b, R1 a b ↔ R2 a b) {a b : Nat} :
    Relation.TransGen R1 a b ↔ Relation.TransGen R2 a b :=
  ⟨tg_mono (fun x y hxy => (h x y).mp hxy), tg_mono (fun x y hxy => (h x y).mpr hxy)⟩

section
variable (es : Events)

local notation "G" => es.exe

theorem ev_default {i : Nat} (h : ¬ i < es.length) : ev es i = default := by
  simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : es.length ≤ i)]

theorem isRB_iff (i : Nat) : isRB es i = true ↔ IsR G i := by
  simp only [isRB, Bool.and_eq_true, decide_eq_true_eq, kind_beq, IsR, Events.exe, Valid]

theorem isWB_iff (i : Nat) : isWB es i = true ↔ IsW G i := by
  simp only [isWB, Bool.and_eq_true, decide_eq_true_eq, kind_beq, IsW, Events.exe, Valid]

theorem sameLocB_iff (i j : Nat) : sameLocB es i j = true ↔ SameLoc G i j := by
  simp only [sameLocB, beq_iff_eq, SameLoc, Events.exe]

theorem poB_iff (i j : Nat) : poB es i j = true ↔ Po G i j := by
  simp only [poB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Po, Events.exe, Valid, and_assoc]

theorem rpoB_iff (i j : Nat) : rpoB es i j = true ↔ Rpo G i j := by
  simp only [rpoB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem, Rpo, Events.exe, Valid, and_assoc]

theorem rpo_range {i j : Nat} (h : Rpo G i j) : i < es.length ∧ j < es.length := ⟨h.1, h.2.1⟩

theorem moStrongB_iff (i j : Nat) : moStrongB es i j = true ↔ MoStrong G i j := by
  simp only [moStrongB, Bool.and_eq_true, bne_iff_ne, ne_eq, sameLocB_iff, Bool.or_eq_true, rpoB_iff, MoStrong]
  constructor
  · rintro ⟨⟨hne, hs⟩, h⟩
    refine ⟨hne, hs, ?_⟩
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      revert h
      cases hi : (ev es i).scope <;> cases hj : (ev es j).scope <;> simp only [Bool.false_eq_true, false_implies]
      intro h
      simp only [Bool.and_eq_true] at h
      exact ⟨_, _, hi, hj, h.1, h.2⟩
  · rintro ⟨hne, hs, h⟩
    refine ⟨⟨hne, hs⟩, ?_⟩
    rcases h with h | h | ⟨si, sj, hi, hj, h1, h2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      show (match (ev es i).scope, (ev es j).scope with
        | some si, some sj => si.incl (ev es i).blk (ev es j).blk && sj.incl (ev es j).blk (ev es i).blk
        | _, _ => false) = true
      simp only [Events.exe] at hi hj h1 h2
      rw [hi, hj]; simp [h1, h2]

theorem moStrong_range {i j : Nat} (h : MoStrong G i j) : i < es.length ∧ j < es.length := by
  rcases h.2.2 with h | h | ⟨si, sj, hi, hj, _⟩
  · exact rpo_range es h
  · exact (rpo_range es h).symm
  · constructor
    · apply Classical.byContradiction; intro hn
      simp only [Events.exe] at hi; rw [ev_default es hn] at hi; cases hi
    · apply Classical.byContradiction; intro hn
      simp only [Events.exe] at hj; rw [ev_default es hn] at hj; cases hj

theorem rmwB_iff (i j : Nat) : rmwB es i j = true ↔ Rmw G i j := by
  simp only [rmwB, Bool.and_eq_true, isRB_iff, isWB_iff, beq_iff_eq, Rmw, Events.exe]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    revert h5
    cases hi : (ev es i).rmw <;> cases hj : (ev es j).rmw <;> simp
    intro he; subst he; rfl
  · rintro ⟨h1, h2, h3, h4, p, hp1, hp2⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    rw [hp1, hp2]; simp

theorem isRelB_iff (i : Nat) : isRelB es i = true ↔ IsRelease G i := by
  simp only [isRelB, Bool.or_eq_true, ord_beq, IsRelease, Events.exe]

theorem isAcqB_iff (i : Nat) : isAcqB es i = true ↔ IsAcquire G i := by
  simp only [isAcqB, Bool.or_eq_true, ord_beq, IsAcquire, Events.exe]

theorem rel_range {i : Nat} (h : IsRelease G i) : i < es.length := by
  apply Classical.byContradiction; intro hn
  simp only [IsRelease, Events.exe] at h; rw [ev_default es hn] at h
  rcases h with h | h <;> cases h

theorem acq_range {i : Nat} (h : IsAcquire G i) : i < es.length := by
  apply Classical.byContradiction; intro hn
  simp only [IsAcquire, Events.exe] at h; rw [ev_default es hn] at h
  rcases h with h | h <;> cases h

end


section
variable (es : Events) (X : WitnessB)

local notation "G" => es.exe

/-- Witness entries stay within the events. -/
def WF : Prop :=
  (∀ r w, X.rf.getD r none = some w → r < es.length ∧ w < es.length) ∧ ∀ p ∈ X.co, p.1 < es.length ∧ p.2 < es.length

theorem tg_range {R : Nat → Nat → Prop} (h : ∀ a b, R a b → a < es.length ∧ b < es.length) {a b : Nat}
    (h1 : Relation.TransGen R a b) : a < es.length ∧ b < es.length := by
  induction h1 with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact ⟨ih.1, (h _ _ h').2⟩

theorem rfB_iff (w r : Nat) : rfB X w r = true ↔ Rf X.toW w r := by
  simp only [rfB, beq_iff_eq, Rf, WitnessB.toW]

theorem coB_iff (a b : Nat) : coB X a b = true ↔ X.toW.co a b := by
  simp only [coB, List.contains_iff_mem, WitnessB.toW]

theorem obs_range {a b : Nat} (h : Obs G X.toW a b) : a < es.length ∧ b < es.length :=
  tg_range es (fun _ _ h => moStrong_range es h.1) h

theorem obsB_iff (a b : Nat) : obsB es X a b = true ↔ Obs G X.toW a b := by
  unfold obsB Obs
  rw [closure_iff]
  apply tg_iff
  intro x y
  simp only [Bool.and_eq_true, Bool.or_eq_true, moStrongB_iff, rfB_iff, rmwB_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨(moStrong_range es h.1).1, (moStrong_range es h.1).2, h⟩

theorem rpoStarB_iff (a b : Nat) : rpoStarB es a b = true ↔ RpoStar G a b := by
  unfold rpoStarB RpoStar
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [closure_iff]
  apply or_congr Iff.rfl
  apply tg_iff
  intro x y
  rw [rpoB_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨(rpo_range es h).1, (rpo_range es h).2, h⟩⟩

theorem swB_iff (a b : Nat) : swB es X a b = true ↔ Sw G X.toW a b := by
  simp only [swB, Bool.and_eq_true, isRelB_iff, isAcqB_iff, List.any_eq_true, List.mem_range, rpoStarB_iff, obsB_iff, Sw]
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, c, _, d, _, h34, h5⟩ := h
    exact ⟨h1, h2, c, d, h34.1, h34.2, h5⟩
  · intro h
    obtain ⟨h1, h2, c, d, h3, h4, h5⟩ := h
    exact ⟨⟨h1, h2⟩, c, (obs_range es X h4).1, d, (obs_range es X h4).2, ⟨h3, h4⟩, h5⟩

theorem hb_range {a b : Nat} (h : Hb G X.toW a b) : a < es.length ∧ b < es.length := by
  refine tg_range es (fun x y hxy => ?_) h
  rcases hxy with h' | h'
  · exact rpo_range es h'
  · exact ⟨rel_range es h'.1, acq_range es h'.2.1⟩

theorem hbB_iff (a b : Nat) : hbB es X a b = true ↔ Hb G X.toW a b := by
  unfold hbB Hb
  rw [closure_iff]
  apply tg_iff
  intro x y
  simp only [Bool.or_eq_true, rpoB_iff, swB_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h
    rcases h with h | h
    · exact ⟨(rpo_range es h).1, (rpo_range es h).2, Or.inl h⟩
    · exact ⟨rel_range es h.1, acq_range es h.2.1, Or.inr h⟩

theorem frB_iff (r w : Nat) : frB es X r w = true ↔ Fr G X.toW r w := by
  simp only [frB, Bool.and_eq_true, isRB_iff, isWB_iff, sameLocB_iff, bne_iff_ne, ne_eq, Fr, WitnessB.toW]
  cases X.rf.getD r none with
  | none => simp [and_assoc]
  | some w' => simp [coB, and_assoc]

theorem commB_iff (a b : Nat) : commB es X a b = true ↔ Comm G X.toW a b := by
  simp only [commB, Bool.or_eq_true, rfB_iff, coB_iff, frB_iff, Comm, or_assoc]

theorem mem_idx {i : Nat} : i ∈ idx es ↔ i < es.length := by simp [idx]

theorem rfWfB_iff (init : Nat → Nat) : rfWfB es X init = true ↔ RfWf G X.toW init := by
  simp only [rfWfB, List.all_eq_true, mem_idx, RfWf]
  constructor
  · intro h r hr
    have h1 := h r hr.1
    rw [(isRB_iff es r).mpr hr] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    simp only [WitnessB.toW]
    revert h1
    cases X.rf.getD r none with
    | none => simp only [beq_iff_eq]; exact id
    | some w =>
      simp only [Bool.and_eq_true, isWB_iff, sameLocB_iff, beq_iff_eq]
      intro h; exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h r _
    cases hR : isRB es r with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have h1 := h r ((isRB_iff es r).mp hR)
      simp only [WitnessB.toW] at h1
      revert h1
      cases X.rf.getD r none with
      | none => simp only [beq_iff_eq]; exact id
      | some w =>
        simp only [Bool.and_eq_true, isWB_iff, sameLocB_iff, beq_iff_eq]
        intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem coWfB_iff : coWfB es X = true ↔ CoWf G X.toW := by
  simp only [coWfB, Bool.and_eq_true, List.all_eq_true, mem_idx, Bool.not_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, CoWf, WitnessB.toW, coB, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun a b hab => ?_, fun a haa => ?_, fun a b c hab hbc => ?_⟩
    · have := h1 (a, b) hab
      simp only [Bool.and_eq_true, isWB_iff, sameLocB_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    · have := h1 (a, a) haa
      simp only [Bool.and_eq_true, isWB_iff] at this
      have := h2 a this.1.1.1
      simp at this; exact this haa
    · have := h3 (a, b) hab (b, c) hbc
      simp only at this
      rcases this with h | h
      · exact absurd trivial h
      · exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun p hp => ?_, fun a _ => ?_⟩, fun p hp q hq => ?_⟩
    · obtain ⟨a, b⟩ := p
      have := h1 a b hp
      simp only [Bool.and_eq_true, isWB_iff, sameLocB_iff]
      exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
    · simpa using h2 a
    · obtain ⟨a, b⟩ := p; obtain ⟨b', c⟩ := q
      simp only
      by_cases hb : b = b'
      · subst hb; exact Or.inr (h3 a b c hp hq)
      · exact Or.inl hb


theorem w_range {a : Nat} (h : IsW G a) : a < es.length := h.1
theorem r_range {a : Nat} (h : IsR G a) : a < es.length := h.1

theorem imp_bool (p q : Bool) : ((!p) || q) = true ↔ (p = true → q = true) := by cases p <;> cases q <;> simp
theorem imp_bool2 (p q r : Bool) : ((!p) || q || r) = true ↔ (p = true → (q || r) = true) := by
  cases p <;> cases q <;> cases r <;> simp

theorem all_idx {P : Nat → Prop} [DecidablePred P] (h : ∀ a, P a → a < es.length) (f : Nat → Bool) :
    (∀ a < es.length, P a → f a = true) ↔ (∀ a, P a → f a = true) :=
  ⟨fun h' a ha => h' a (h a ha) ha, fun h' a _ ha => h' a ha⟩

theorem coTotalStrongB_iff : coTotalStrongB es X = true ↔ CoTotalStrong G X.toW := by
  simp only [coTotalStrongB, List.all_eq_true, mem_idx]
  simp only [imp_bool2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, isWB_iff,
    sameLocB_iff, bne_iff_ne, ne_eq, moStrongB_iff, hbB_iff, coB_iff, CoTotalStrong]
  constructor
  · intro h a b ha hb hs hne hm; exact h a ha.1 b hb.1 ⟨⟨⟨⟨ha, hb⟩, hs⟩, hne⟩, by rcases hm with h | h | h <;> simp [h]⟩
  · intro h a _ b _ hh
    obtain ⟨⟨⟨⟨ha, hb⟩, hs⟩, hne⟩, hm⟩ := hh
    exact h a b ha hb hs hne (by rcases hm with (h | h) | h <;> simp [h])

theorem coherenceB_iff : coherenceB es X = true ↔ Coherence G X.toW := by
  simp only [coherenceB, List.all_eq_true, mem_idx, imp_bool, Bool.and_eq_true, isWB_iff, sameLocB_iff, hbB_iff, coB_iff,
    Coherence]
  constructor
  · intro h a b ha hb hs hh; exact h a ha.1 b hb.1 ⟨⟨⟨ha, hb⟩, hs⟩, hh⟩
  · intro h a _ b _ hh; exact h a b hh.1.1.1 hh.1.1.2 hh.1.2 hh.2

theorem causalityB_iff : causalityB es X = true ↔ Causality G X.toW := by
  simp only [causalityB, List.all_eq_true, mem_idx, imp_bool, commB_iff, Bool.not_eq_true', Causality]
  constructor
  · intro h a b hc hh
    have hr := hb_range es X hh
    have := h a hr.2 b hr.1 hc
    rw [(hbB_iff es X b a).mpr hh] at this; cases this
  · intro h a _ b _ hc
    cases hx : hbB es X b a with
    | false => rfl
    | true => exact absurd ((hbB_iff es X b a).mp hx) (h a b hc)

theorem atomicityB_iff : atomicityB es X = true ↔ Atomicity G X.toW := by
  simp only [atomicityB, List.all_eq_true, mem_idx, imp_bool, rmwB_iff, Bool.and_eq_true, Atomicity]
  constructor
  · intro h r w hrw
    obtain ⟨h1, h2⟩ := h r hrw.1.1 w hrw.2.1.1 hrw
    refine ⟨fun w' hw' => ?_, fun W hW hne hm => ?_⟩
    · simp only [WitnessB.toW] at hw'; rw [hw'] at h1; exact (coB_iff X _ _).mp h1
    · have := h2 W hW.1 (by simp only [Bool.and_eq_true, isWB_iff, bne_iff_ne, ne_eq, moStrongB_iff]; exact ⟨⟨hW, hne⟩, hm⟩)
      simp only [WitnessB.toW]
      revert this
      cases X.rf.getD r none with
      | none => simp only [Bool.not_eq_true', coB, List.contains_iff_mem]; intro h; simpa using h
      | some w' => simp only [Bool.not_eq_true', Bool.and_eq_false_iff, coB, List.contains_iff_mem]; intro h ⟨h3, h4⟩; simp_all
  · intro h r _ w _ hrw
    obtain ⟨h1, h2⟩ := h r w hrw
    refine ⟨?_, fun W _ hW => ?_⟩
    · simp only [WitnessB.toW] at h1
      cases hx : X.rf.getD r none with
      | none => rfl
      | some w' => simp only; exact (coB_iff X _ _).mpr (h1 w' hx)
    · simp only [Bool.and_eq_true, isWB_iff, bne_iff_ne, ne_eq, moStrongB_iff] at hW
      have := h2 W hW.1.1 hW.1.2 hW.2
      simp only [WitnessB.toW] at this
      revert this
      cases X.rf.getD r none with
      | none => simp only [Bool.not_eq_true', coB, List.contains_iff_mem]; intro h; simpa using h
      | some w' =>
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, coB, List.contains_iff_mem]
        intro h; by_cases h3 : (w', W) ∈ X.co
        · right; simpa using fun h4 => h ⟨h3, h4⟩
        · left; simpa using h3

theorem noThinAirB_iff (hwf : WF es X) : noThinAirB es X = true ↔ NoThinAir G X.toW := by
  have edge : ∀ a b, (a < es.length ∧ b < es.length ∧ (poB es a b || rfB X a b || rmwB es a b) = true) ↔
      (Po G a b ∨ Rf X.toW a b ∨ Rmw G a b) := by
    intro a b
    simp only [Bool.or_eq_true, poB_iff, rfB_iff, rmwB_iff, or_assoc]
    constructor
    · intro h; exact h.2.2
    · intro h
      refine ⟨?_, ?_, h⟩
      · rcases h with h | h | h
        · exact h.1
        · exact (hwf.1 b a h).2
        · exact h.1.1
      · rcases h with h | h | h
        · exact h.2.1
        · exact (hwf.1 b a h).1
        · exact h.2.1.1
  simp only [noThinAirB, List.all_eq_true, mem_idx, Bool.not_eq_true', NoThinAir]
  constructor
  · intro h i hc
    have hr := tg_range es (fun a b hab => ⟨((edge a b).mpr hab).1, ((edge a b).mpr hab).2.1⟩) hc
    have := h i hr.1
    have hc' : closure es.length (fun a b => poB es a b || rfB X a b || rmwB es a b) i i = true :=
      (closure_iff _ _).mpr ((tg_iff edge).mpr hc)
    rw [hc'] at this; cases this
  · intro h i _
    cases hx : closure es.length (fun a b => poB es a b || rfB X a b || rmwB es a b) i i with
    | false => rfl
    | true => exact absurd ((tg_iff edge).mp ((closure_iff _ _).mp hx)) (h i)

theorem consistentB_iff (hwf : WF es X) (init : Nat → Nat) : consistentB es X init = true ↔ Consistent G X.toW init := by
  simp only [consistentB, Bool.and_eq_true, rfWfB_iff, coWfB_iff, coTotalStrongB_iff, coherenceB_iff, atomicityB_iff,
    causalityB_iff, noThinAirB_iff es X hwf, Consistent, and_assoc]

theorem raceB_iff : raceB es X = true ↔ Race G X.toW := by
  simp only [raceB, List.any_eq_true, mem_idx, Bool.and_eq_true, bne_iff_ne, ne_eq, sameLocB_iff, Bool.or_eq_true,
    isWB_iff, Bool.not_eq_true', Race, Conflict, Events.exe, Valid]
  constructor
  · rintro ⟨i, hi, j, hj, ⟨⟨⟨⟨hne, hs⟩, hw⟩, h1⟩, h2⟩, h3⟩
    refine ⟨i, j, ⟨hi, hj, hne, hs, hw⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [(hbB_iff es X i j).mpr h] at h1; cases h1
    · rw [(hbB_iff es X j i).mpr h] at h2; cases h2
    · rw [(moStrongB_iff es i j).mpr h] at h3; cases h3
  · rintro ⟨i, j, ⟨hi, hj, hne, hs, hw⟩, h1, h2, h3⟩
    refine ⟨i, hi, j, hj, ⟨⟨⟨⟨hne, hs⟩, hw⟩, ?_⟩, ?_⟩, ?_⟩
    · cases hx : hbB es X i j
      · rfl
      · exact absurd ((hbB_iff es X i j).mp hx) h1
    · cases hx : hbB es X j i
      · rfl
      · exact absurd ((hbB_iff es X j i).mp hx) h2
    · cases hx : moStrongB es i j
      · rfl
      · exact absurd ((moStrongB_iff es i j).mp hx) h3

end


/-! ### The enumeration -/

/-- Two lists related elementwise. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a b l m} : R a b → F2 R l m → F2 R (a :: l) (b :: m)

theorem mem_product {α : Type} : ∀ (opts : List (List α)) (l : List α), l ∈ product opts ↔ F2 (fun x xs => x ∈ xs) l opts
  | [], l => by simp [product]; constructor <;> intro h <;> (cases h <;> first | rfl | exact .nil)
  | xs :: xss, l => by
    simp only [product, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩; exact .cons hx ((mem_product xss t).mp ht)
    · intro h
      cases h with
      | cons hx ht => exact ⟨_, hx, _, (mem_product xss _).mpr ht, rfl⟩

theorem forall2_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, F2 R l m → ∀ x ∈ l, ∃ y ∈ m, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hr ht, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := forall2_mem ht x h; exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall2_map {α β : Type} {R : α → β → Prop} (f : Nat → α) (g : Nat → β) (h : ∀ i, R (f i) (g i)) :
    ∀ (l : List Nat), F2 R (l.map f) (l.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (forall2_map f g h xs)

theorem forall2_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, F2 R l m →
    l.length = m.length ∧ ∀ i (h1 : i < l.length) (h2 : i < m.length), R l[i] m[i]
  | _, _, .nil => ⟨rfl, fun _ h => by simp at h⟩
  | _, _, .cons hr ht => by
    obtain ⟨hl, hg⟩ := forall2_get ht
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hr
    | succ i => exact hg i (by simpa using h1) (by simpa using h2)

section
variable (es : Events)

local notation "G" => es.exe

theorem witnesses_wf {init : Nat → Nat} {X : WitnessB} (h : X ∈ witnesses es init) : WF es X := by
  simp only [witnesses, List.mem_flatMap, List.mem_map] at h
  obtain ⟨rf, hrf, co, hco, rfl⟩ := h
  refine ⟨fun r w hw => ?_, fun p hp => ?_⟩
  · simp only at hw
    obtain ⟨hl, hg⟩ := forall2_get ((mem_product _ _).mp hrf)
    simp only [List.length_map, idx, List.length_range] at hl
    have hr : r < rf.length := by
      apply Classical.byContradiction; intro hn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hw; cases hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] at hw
    simp only [Option.getD_some] at hw
    have := hg r hr (by simp [idx]; omega)
    rw [hw] at this
    simp only [List.getElem_map, idx, List.getElem_range, rfChoices] at this
    refine ⟨by omega, ?_⟩
    split at this
    · simp only [List.mem_append, List.mem_map, List.mem_filter, mem_idx, List.mem_range] at this
      rcases this with h | ⟨w', ⟨hw', _⟩, he⟩
      · split at h <;> simp at h
      · simp only [Option.some.injEq] at he; omega
    · simp at this
  · obtain ⟨L, hL, rfl⟩ := hco
    obtain ⟨rl, hrl, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨opts, hopts, hro⟩ := forall2_mem ((mem_product _ _).mp hL) rl hrl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hopts
    simp only [strictOrders, List.mem_filter, List.mem_map] at hro
    obtain ⟨⟨ch, hch, rfl⟩, _⟩ := hro
    obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
    obtain ⟨o, ho, hco'⟩ := forall2_mem ((mem_product _ _).mp hch) c hc
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp ho
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, mem_idx, Bool.and_eq_true] at hab
    obtain ⟨a', ⟨ha', _⟩, b', ⟨⟨hb', _⟩, _⟩, he⟩ := hab
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only at hco'
    split at hco' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hco' <;>
      (rcases hco' with rfl | rfl | rfl <;> simp_all)

theorem legalB_sound {init : Nat → Nat} (h : legalB es init = true) : Legal G init := by
  obtain ⟨X, hX, hc⟩ := List.any_eq_true.mp h
  exact ⟨X.toW, (consistentB_iff es X (witnesses_wf es hX) init).mp hc⟩

theorem racyB_sound {init : Nat → Nat} (h : racyB es init = true) : RacyExec G init := by
  obtain ⟨X, hX, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hc
  exact ⟨X.toW, (consistentB_iff es X (witnesses_wf es hX) init).mp hc.1, (raceB_iff es X).mp hc.2⟩

end


/-! ### Completeness: normalizing a witness -/

section
variable {ι : Type} {G : Exe ι} {X1 X2 : Witness ι}

/-- `X1` reads from at most what `X2` does, reads alike, and has the same coherence order. -/
structure Sub (G : Exe ι) (X1 X2 : Witness ι) : Prop where
  rf : ∀ r, X1.rf r = X2.rf r ∨ (X1.rf r = none ∧ ¬ IsR G r)
  co : ∀ a b, X1.co a b ↔ X2.co a b

theorem sub_rf (h : Sub G X1 X2) {a b : ι} (h1 : Rf X1 a b) : Rf X2 a b := by
  unfold Rf at *
  rcases h.rf b with e | ⟨e, _⟩
  · rw [← e]; exact h1
  · rw [e] at h1; cases h1

theorem sub_rfR (h : Sub G X1 X2) {r : ι} (hr : IsR G r) : X1.rf r = X2.rf r := by
  rcases h.rf r with e | ⟨_, hn⟩
  · exact e
  · exact absurd hr hn

theorem tgι_mono {R1 R2 : ι → ι → Prop} (h : ∀ a b, R1 a b → R2 a b) {a b : ι} (h1 : Relation.TransGen R1 a b) :
    Relation.TransGen R2 a b := by
  induction h1 with
  | single h' => exact .single (h _ _ h')
  | tail _ h' ih => exact .tail ih (h _ _ h')

theorem sub_obs (h : Sub G X1 X2) {a b : ι} (h1 : Obs G X1 a b) : Obs G X2 a b :=
  tgι_mono (fun _ _ hx => ⟨hx.1, hx.2.imp (sub_rf h) id⟩) h1

theorem sub_sw (h : Sub G X1 X2) {a b : ι} (h1 : Sw G X1 a b) : Sw G X2 a b := by
  obtain ⟨h1, h2, c, d, h3, h4, h5⟩ := h1
  exact ⟨h1, h2, c, d, h3, sub_obs h h4, h5⟩

theorem sub_hb (h : Sub G X1 X2) {a b : ι} (h1 : Hb G X1 a b) : Hb G X2 a b :=
  tgι_mono (fun _ _ hx => hx.imp id (sub_sw h)) h1

theorem sub_fr (h : Sub G X1 X2) {a b : ι} (h1 : Fr G X1 a b) : Fr G X2 a b := by
  obtain ⟨hr, hw, hs, hne, hm⟩ := h1
  refine ⟨hr, hw, hs, hne, ?_⟩
  rw [← sub_rfR h hr]
  revert hm
  cases X1.rf a with
  | none => exact id
  | some w' => exact (h.co _ _).mp

theorem sub_consistent (h : Sub G X1 X2) {init : Nat → Nat} (hc : Consistent G X2 init) : Consistent G X1 init := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  refine ⟨fun r hr => ?_, ⟨fun a b hab => h2.1 a b ((h.co a b).mp hab), fun a haa => h2.2.1 a ((h.co a a).mp haa),
    fun a b c hab hbc => (h.co a c).mpr (h2.2.2 a b c ((h.co a b).mp hab) ((h.co b c).mp hbc))⟩,
    fun a b ha hb hs hne hm => ?_, fun a b ha hb hs hh => (h.co a b).mpr (h4 a b ha hb hs (sub_hb h hh)),
    fun r w hrw => ?_, fun a b hc hh => h6 a b ?_ (sub_hb h hh), fun i hc => h7 i ?_⟩
  · rw [sub_rfR h hr]; exact h1 r hr
  · rcases h3 a b ha hb hs hne (hm.imp id (Or.imp (sub_hb h) (sub_hb h))) with e | e
    · exact Or.inl ((h.co a b).mpr e)
    · exact Or.inr ((h.co b a).mpr e)
  · obtain ⟨a1, a2⟩ := h5 r w hrw
    rw [sub_rfR h hrw.1]
    refine ⟨fun w' hw' => (h.co _ _).mpr (a1 w' hw'), fun W hW hne hm => ?_⟩
    have := a2 W hW hne hm
    revert this
    cases X2.rf r with
    | none => exact fun h' hc => h' ((h.co _ _).mp hc)
    | some w' => exact fun h' ⟨c1, c2⟩ => h' ⟨(h.co _ _).mp c1, (h.co _ _).mp c2⟩
  · rcases hc with e | e | e
    · exact Or.inl (sub_rf h e)
    · exact Or.inr (Or.inl ((h.co a b).mp e))
    · exact Or.inr (Or.inr (sub_fr h e))
  · exact tgι_mono (fun _ _ hx => hx.imp id (Or.imp (sub_rf h) id)) hc

theorem sub_race (h : Sub G X1 X2) (hr : Race G X2) : Race G X1 := by
  obtain ⟨i, j, hc, h1, h2, h3⟩ := hr
  exact ⟨i, j, hc, fun h' => h1 (sub_hb h h'), fun h' => h2 (sub_hb h h'), h3⟩

end


theorem forall2_map_mem {α β : Type} {R : α → β → Prop} (f : Nat → α) (g : Nat → β) :
    ∀ (l : List Nat), (∀ x ∈ l, R (f x) (g x)) → F2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x List.mem_cons_self) (forall2_map_mem f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall2_mapP {α β γ : Type} {R : α → β → Prop} (f : γ → α) (g : γ → β) :
    ∀ (l : List γ), (∀ x ∈ l, R (f x) (g x)) → F2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x List.mem_cons_self) (forall2_mapP f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

section
variable (es : Events) (X0 : Witness Nat)

open Classical in
noncomputable def choiceP (p : Nat × Nat) : List (Nat × Nat) :=
  if X0.co p.1 p.2 then [p] else if X0.co p.2 p.1 then [(p.2, p.1)] else []

def wsL (l : Nat) : List Nat := (idx es).filter fun w => isWB es w && (ev es w).addr == l

def pairsL (l : Nat) : List (Nat × Nat) := (wsL es l).flatMap fun a => ((wsL es l).filter (a < ·)).map fun b => (a, b)

noncomputable def rlL (l : Nat) : List (Nat × Nat) := ((pairsL es l).map (choiceP X0)).flatten

def locsL : List Nat := (((idx es).filter (isWB es)).map fun w => (ev es w).addr).eraseDups

noncomputable def nX : WitnessB :=
  ⟨(idx es).map (fun r => if isRB es r then X0.rf r else none), ((locsL es).map (rlL es X0)).flatten⟩

variable {es X0}

theorem mem_wsL {l w : Nat} : w ∈ wsL es l ↔ IsW es.exe w ∧ (ev es w).addr = l := by
  simp only [wsL, List.mem_filter, mem_idx, Bool.and_eq_true, isWB_iff, beq_iff_eq]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.1.1, h.1, h.2⟩⟩

theorem mem_pairsL {l a b : Nat} : (a, b) ∈ pairsL es l ↔ a ∈ wsL es l ∧ b ∈ wsL es l ∧ a < b := by
  simp only [pairsL, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, hab⟩, rfl, rfl⟩; exact ⟨ha, hb, hab⟩
  · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

theorem mem_rlL {init : Nat → Nat} (hc : Consistent es.exe X0 init) {l a b : Nat} :
    (a, b) ∈ rlL es X0 l ↔ X0.co a b ∧ (ev es a).addr = l := by
  have cw := hc.2.1
  constructor
  · intro h
    obtain ⟨c, hc', hp⟩ := List.mem_flatten.mp h
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hx, hy, _⟩ := mem_pairsL.mp hxy
    unfold choiceP at hp
    simp only at hp
    split at hp
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      exact ⟨by assumption, (mem_wsL.mp hx).2⟩
    · split at hp
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        exact ⟨by assumption, (mem_wsL.mp hy).2⟩
      · simp at hp
  · rintro ⟨hab, hl⟩
    obtain ⟨ha, hb, hs⟩ := cw.1 a b hab
    have hne : a ≠ b := fun e => by subst e; exact cw.2.1 a hab
    have haw : a ∈ wsL es l := mem_wsL.mpr ⟨ha, hl⟩
    have hbw : b ∈ wsL es l := mem_wsL.mpr ⟨hb, by simp only [SameLoc, Events.exe] at hs; rw [← hs, hl]⟩
    apply List.mem_flatten.mpr
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨_, List.mem_map.mpr ⟨(a, b), mem_pairsL.mpr ⟨haw, hbw, hlt⟩, rfl⟩, ?_⟩
      simp [choiceP, hab]
    · refine ⟨_, List.mem_map.mpr ⟨(b, a), mem_pairsL.mpr ⟨hbw, haw, hlt⟩, rfl⟩, ?_⟩
      have hba : ¬ X0.co b a := fun h' => cw.2.1 a (cw.2.2 a b a hab h')
      simp [choiceP, hab, hba]

theorem nX_co {init : Nat → Nat} (hc : Consistent es.exe X0 init) (a b : Nat) : (nX es X0).toW.co a b ↔ X0.co a b := by
  simp only [WitnessB.toW, nX, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, _, rfl⟩, h⟩; exact ((mem_rlL hc).mp h).1
  · intro hab
    obtain ⟨ha, _, _⟩ := hc.2.1.1 a b hab
    refine ⟨_, ⟨(ev es a).addr, ?_, rfl⟩, (mem_rlL hc).mpr ⟨hab, rfl⟩⟩
    simp only [locsL, List.mem_eraseDups, List.mem_map, List.mem_filter, mem_idx]
    exact ⟨a, ⟨ha.1, (isWB_iff es a).mpr ha⟩, rfl⟩

theorem nX_sub {init : Nat → Nat} (hc : Consistent es.exe X0 init) : Sub es.exe (nX es X0).toW X0 := by
  refine ⟨fun r => ?_, nX_co hc⟩
  simp only [WitnessB.toW, nX]
  by_cases hr : r < es.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [idx]; exact hr)]
    simp only [idx, List.getElem_range, Option.map_some, Option.getD_some]
    split
    · exact Or.inl rfl
    · rename_i h; exact Or.inr ⟨rfl, fun h' => h ((isRB_iff es r).mpr h')⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [idx]; omega)]
    exact Or.inr ⟨rfl, fun h' => hr h'.1⟩

theorem nX_mem {init : Nat → Nat} (hc : Consistent es.exe X0 init) : nX es X0 ∈ witnesses es init := by
  simp only [witnesses, List.mem_flatMap, List.mem_map]
  refine ⟨_, (mem_product _ _).mpr (forall2_map_mem _ _ _ fun r _ => ?_), _, ⟨_, (mem_product _ _).mpr
    (forall2_mapP (rlL es X0) (fun l => strictOrders es (wsL es l)) _ fun l _ => ?_), rfl⟩, rfl⟩
  · -- reads-from choices
    simp only [rfChoices]
    split
    · rename_i hR
      have h1 := hc.1 r ((isRB_iff es r).mp hR)
      revert h1
      cases X0.rf r with
      | none =>
        intro h1
        simp only [Events.exe] at h1
        simp [h1]
      | some w =>
        intro ⟨hw, hs, hv⟩
        simp only [List.mem_append, List.mem_map, List.mem_filter, mem_idx, Bool.and_eq_true, beq_iff_eq]
        right
        refine ⟨w, ⟨hw.1, ⟨(isWB_iff es w).mpr hw, (sameLocB_iff es w r).mpr hs⟩, ?_⟩, rfl⟩
        simpa [Events.exe] using hv
    · simp
  · -- each location's coherence order is enumerated
    unfold strictOrders
    simp only [List.mem_filter, List.mem_map, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.contains_iff_mem]
    refine ⟨⟨_, (mem_product _ _).mpr (forall2_mapP (choiceP X0) _ _ fun p hp => ?_), rfl⟩, ?_⟩
    · obtain ⟨a, b⟩ := p
      have hp' := mem_pairsL.mp hp
      simp only
      by_cases h1 : X0.co a b
      · split <;> simp [choiceP, h1]
      · by_cases h2 : X0.co b a
        · split <;> simp [choiceP, h1, h2]
        · have hms : moStrongB es a b = false := by
            cases hm : moStrongB es a b
            · rfl
            · exfalso
              have hw1 := mem_wsL.mp hp'.1; have hw2 := mem_wsL.mp hp'.2.1
              have := hc.2.2.1 a b hw1.1 hw2.1 (by simp only [SameLoc, Events.exe]; rw [hw1.2, hw2.2])
                (by omega) (Or.inl ((moStrongB_iff es a b).mp hm))
              rcases this with h | h
              · exact h1 h
              · exact h2 h
          simp [choiceP, h1, h2, hms]
    · rintro ⟨a, b⟩ hab ⟨b', c⟩ hbc
      simp only
      by_cases hb : b = b'
      · subst hb
        by_cases hac : a = c
        · exact Or.inl (Or.inr hac)
        · right
          obtain ⟨h1, hl⟩ := (mem_rlL hc).mp hab
          obtain ⟨h2, _⟩ := (mem_rlL hc).mp hbc
          exact (mem_rlL hc).mpr ⟨hc.2.1.2.2 a b c h1 h2, hl⟩
      · exact Or.inl (Or.inl hb)

theorem legalB_complete {init : Nat → Nat} (h : Legal es.exe init) : legalB es init = true := by
  obtain ⟨X0, hc⟩ := h
  apply List.any_eq_true.mpr
  exact ⟨nX es X0, nX_mem hc, (consistentB_iff es _ (witnesses_wf es (nX_mem hc)) init).mpr (sub_consistent (nX_sub hc) hc)⟩

theorem racyB_complete {init : Nat → Nat} (h : RacyExec es.exe init) : racyB es init = true := by
  obtain ⟨X0, hc, hr⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨nX es X0, nX_mem hc, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨(consistentB_iff es _ (witnesses_wf es (nX_mem hc)) init).mpr (sub_consistent (nX_sub hc) hc),
    (raceB_iff es _).mpr (sub_race (nX_sub hc) hr)⟩

end

/-- **The executable checker decides legality.** -/
theorem legalB_iff (es : Events) (init : Nat → Nat) : legalB es init = true ↔ Legal es.exe init :=
  ⟨legalB_sound es, legalB_complete⟩

/-- **The executable checker decides racy legal executions.** -/
theorem racyB_iff (es : Events) (init : Nat → Nat) : racyB es init = true ↔ RacyExec es.exe init :=
  ⟨racyB_sound es, racyB_complete⟩

/-- A litmus verdict of the checker is a verdict of the Prop model. -/
theorem verdict (es : Events) (init : Nat → Nat) {b1 b2 : Bool} (h : legalB es init = b1 ∧ racyB es init = b2) :
    (Legal es.exe init ↔ b1 = true) ∧ (RacyExec es.exe init ↔ b2 = true) := by
  rw [← legalB_iff, ← racyB_iff, h.1, h.2]; exact ⟨Iff.rfl, Iff.rfl⟩

end TIV.Sem.MM.Sound
