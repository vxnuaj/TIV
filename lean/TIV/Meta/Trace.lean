/-
Trace-level meta-theory of the weak memory model (MD-17). Nothing here mentions programs.
-/
import TIV.Sem.Memory

namespace TIV.Meta

open TIV.Sem

@[simp] theorem Kind.beq_eq (a b : Kind) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem isWriteTo_read {e : Event} (h : e.kind = .read) (x : Nat) : isWriteTo x e = false := by
  simp [isWriteTo, h]

theorem seqValue_append_read (tr : List Event) (e : Event) (init : Nat → Nat) (x : Nat)
    (h : e.kind = .read) : seqValue (tr ++ [e]) init x = seqValue tr init x := by
  simp [seqValue, List.filter_append, isWriteTo_read h]

theorem seqValue_append_write (tr : List Event) (w : Event) (init : Nat → Nat) (x : Nat)
    (h : w.kind = .write) :
    seqValue (tr ++ [w]) init x = if w.addr = x then w.val else seqValue tr init x := by
  by_cases hx : w.addr = x
  · have : isWriteTo x w = true := by simp [isWriteTo, h, hx]
    simp [seqValue, List.filter_append, this, hx]
  · have : isWriteTo x w = false := by simp [isWriteTo, hx]
    simp [seqValue, List.filter_append, this, hx]

/-- Lemma C. Let `p ++ r :: q` be a trace whose instance ids are monotone and whose dependencies
point to earlier instances, with `r` a read. If some trace `p ++ r' :: q'` with `r'` the same access
as `r` (any value) is race-free, then the value MD-17 requires for `r` is the sequential value of
its address after `p`. -/
theorem expectedRead_eq_seqValue (p q q' : List Event) (r r' : Event) (init : Nat → Nat)
    (hr : r.kind = .read)
    (hb1 : r'.blk = r.blk) (hi : r'.inst = r.inst) (ha : r'.addr = r.addr)
    (hdp : r'.deps = r.deps)
    (hdeps : ∀ e ∈ p ++ r :: q, ∀ d ∈ e.deps, d < e.inst)
    (hmono : (p ++ r :: q).Pairwise (fun a b => a.inst ≤ b.inst))
    (hrf : RaceFree (p ++ r' :: q')) :
    expectedRead (p ++ r :: q) init r = seqValue p init r.addr := by
  have hm := List.pairwise_append.mp hmono
  have hq : ∀ w ∈ q, hb w r = false := by
    intro w hw
    have hle : r.inst ≤ w.inst := (List.pairwise_cons.mp hm.2.1).1 w hw
    simp only [hb, rpo, waitsFor, Bool.and_eq_false_iff]
    right
    simp only [List.elem_eq_mem, decide_eq_false_iff_not]
    intro hmem
    have := hdeps r (by simp) _ hmem
    omega
  have hp : ∀ w ∈ p, isWriteTo r.addr w = true → hb w r = true := by
    intro w hw hwr
    have hrf' := (List.pairwise_append.mp hrf).2.2 w hw r' (by simp)
    have hc : conflict w r' = true := by
      simp [isWriteTo] at hwr
      simp [conflict, hwr.1, hwr.2, ha]
    rcases hrf' hc with h | h
    · simpa [hb, rpo, waitsFor, hb1, hdp] using h
    · exfalso
      have hle : w.inst ≤ r.inst := hm.2.2 w hw r (by simp)
      simp only [hb, rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
      have := hdeps w (by simp [hw]) _ h.2
      omega
  have hf : (p ++ r :: q).filter (fun w => isWriteTo r.addr w && hb w r) = p.filter (isWriteTo r.addr) := by
    rw [List.filter_append, List.filter_cons]
    simp only [isWriteTo_read hr, Bool.false_and, Bool.false_eq_true, ite_false]
    have h1 : q.filter (fun w => isWriteTo r.addr w && hb w r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      simp [hq w hw]
    rw [h1, List.append_nil]
    apply List.filter_congr
    intro w hw
    by_cases h : isWriteTo r.addr w = true
    · simp [h, hp w hw h]
    · simp at h; simp [h]
  simp only [expectedRead, seqValue, hf]

/-! ### Reordering -/

/-- The trace order never contradicts happens-before. Handler traces satisfy this (`Meta.good_final`). -/
def HbOrder (tr : List Event) : Prop := tr.Pairwise fun a b => hb b a = false

/-- Two permutations of one list that are both ordered by `R` (and never against it) are equal. -/
theorem perm_eq_of_pairwise {α} {R : α → α → Prop} :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise R → l2.Pairwise (fun x y => ¬ R y x) → l1 = l2
  | [], l2, h, _, _ => (List.Perm.nil_eq h)
  | a :: t1, [], h, _, _ => absurd h.symm (List.Perm.nil_eq · |>.symm |> fun e => by simp at e)
  | a :: t1, b :: t2, h, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      have ht := (List.perm_cons a).mp h
      rw [perm_eq_of_pairwise ht (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2]
    · exfalso
      have hb' : b ∈ t1 := by
        have : b ∈ a :: t1 := h.mem_iff.mpr (by simp)
        simp at this; rcases this with h' | h'
        · exact absurd h'.symm hab
        · exact h'
      have ha' : a ∈ t2 := by
        have : a ∈ b :: t2 := h.mem_iff.mp (by simp)
        simp at this; rcases this with h' | h'
        · exact absurd h' hab
        · exact h'
      exact (List.pairwise_cons.mp h2).1 a ha' ((List.pairwise_cons.mp h1).1 b hb')

theorem conflict_symm (a b : Event) : conflict a b = conflict b a := by
  unfold conflict; rw [Bool.or_comm, BEq.comm]

theorem raceFree_perm {l1 l2 : List Event} (hp : l1.Perm l2) (h : RaceFree l1) : RaceFree l2 := by
  unfold RaceFree at *
  refine (List.Perm.pairwise_iff ?_ hp).mp h
  intro a b hab hc
  rw [conflict_symm] at hc
  exact (hab hc).symm

/-- Reordering lemma: two linearizations of the same events, both consistent with happens-before,
agree on race freedom and on the final value of every address. -/
theorem reorder {l1 l2 : List Event} (hp : l1.Perm l2) (hrf : RaceFree l1)
    (ho1 : HbOrder l1) (ho2 : HbOrder l2) :
    RaceFree l2 ∧ ∀ init x, seqValue l1 init x = seqValue l2 init x := by
  have hrf2 := raceFree_perm hp hrf
  refine ⟨hrf2, fun init x => ?_⟩
  have chain : ∀ l : List Event, RaceFree l → HbOrder l →
      (l.filter (isWriteTo x)).Pairwise (fun a b => hb a b = true) := by
    intro l hr ho
    have h := (List.Pairwise.and hr ho).sublist (List.filter_sublist (p := isWriteTo x))
    refine h.imp_of_mem ?_
    intro a b ha hb' ⟨h1, h2⟩
    simp [List.mem_filter, isWriteTo] at ha hb'
    have hc : conflict a b = true := by simp [conflict, ha.2, hb'.2]
    rcases h1 hc with h | h
    · exact h
    · rw [h2] at h; contradiction
  have hrev : ∀ l : List Event, HbOrder l →
      (l.filter (isWriteTo x)).Pairwise (fun a b => ¬ hb b a = true) := by
    intro l ho
    exact (ho.sublist List.filter_sublist).imp (fun h => by simp [h])
  have heq := perm_eq_of_pairwise (hp.filter (isWriteTo x)) (chain l1 hrf ho1) (hrev l2 ho2)
  simp only [seqValue, heq]

/-- Token-reordering lemma: if no event of `B` waits for an event of `A`, exchanging the two blocks
of a race-free, happens-before-ordered trace keeps it race-free and keeps every final value. The
blocks then also have disjoint footprints. -/
theorem swap_independent (p A B q : List Event) (hind : ∀ a ∈ A, ∀ b ∈ B, hb a b = false)
    (hrf : RaceFree (p ++ (A ++ B) ++ q)) (ho : HbOrder (p ++ (A ++ B) ++ q)) :
    (∀ a ∈ A, ∀ b ∈ B, conflict a b = false) ∧ RaceFree (p ++ (B ++ A) ++ q) ∧
      ∀ init x, seqValue (p ++ (A ++ B) ++ q) init x = seqValue (p ++ (B ++ A) ++ q) init x := by
  have hp : (p ++ (A ++ B) ++ q).Perm (p ++ (B ++ A) ++ q) :=
    List.Perm.append_right q (List.Perm.append_left p List.perm_append_comm)
  have ho2 : HbOrder (p ++ (B ++ A) ++ q) := by
    unfold HbOrder at *
    simp only [List.pairwise_append, List.mem_append] at ho ⊢
    obtain ⟨⟨hpp, ⟨hA, hB, hAB⟩, hpAB⟩, hq, hx⟩ := ho
    refine ⟨⟨hpp, ⟨hB, hA, fun b hb a ha => hind a ha b hb⟩, fun x hx' y hy => ?_⟩, hq, fun x hx' y hy => ?_⟩
    · exact hpAB x hx' y (hy.symm)
    · rcases hx' with hx' | hx'
      · exact hx x (Or.inl hx') y hy
      · exact hx x (Or.inr hx'.symm) y hy
  refine ⟨?_, (reorder hp hrf ho ho2).1, (reorder hp hrf ho ho2).2⟩
  intro a ha b hb'
  have hpair : conflict a b = true → hb a b = true ∨ hb b a = true := by
    unfold RaceFree at hrf
    simp only [List.pairwise_append, List.mem_append] at hrf
    exact hrf.1.2.1.2.2 a ha b hb'
  have hord : hb b a = false := by
    unfold HbOrder at ho
    simp only [List.pairwise_append, List.mem_append] at ho
    exact ho.1.2.1.2.2 a ha b hb'
  cases hc : conflict a b
  · rfl
  · rcases hpair hc with h | h
    · rw [hind a ha b hb'] at h; contradiction
    · rw [hord] at h; contradiction

/-! ### Renaming instruction instances -/

def _root_.TIV.Sem.Event.rename (ρ : Nat → Nat) (e : Event) : Event := { e with inst := ρ e.inst, deps := e.deps.map ρ }

theorem hb_rename {ρ : Nat → Nat} (hinj : ∀ x y, ρ x = ρ y → x = y) (a b : Event) :
    hb (a.rename ρ) (b.rename ρ) = hb a b := by
  simp only [hb, rpo, waitsFor, Event.rename, List.elem_eq_mem]
  congr 1
  simp only [List.mem_map, decide_eq_decide]
  constructor
  · rintro ⟨y, hy, he⟩; rw [← hinj _ _ he]; exact hy
  · intro h; exact ⟨_, h, rfl⟩

theorem conflict_rename (ρ : Nat → Nat) (a b : Event) : conflict (a.rename ρ) (b.rename ρ) = conflict a b := rfl

theorem seqValue_rename (ρ : Nat → Nat) (l : List Event) (init : Nat → Nat) (x : Nat) :
    seqValue (l.map (Event.rename ρ)) init x = seqValue l init x := by
  have : (l.map (Event.rename ρ)).filter (isWriteTo x) = (l.filter (isWriteTo x)).map (Event.rename ρ) := by
    rw [List.filter_map]; rfl
  simp only [seqValue, this, List.getLast?_map]
  cases (l.filter (isWriteTo x)).getLast? <;> rfl

theorem raceFree_rename {ρ : Nat → Nat} (hinj : ∀ x y, ρ x = ρ y → x = y) (l : List Event) :
    RaceFree (l.map (Event.rename ρ)) ↔ RaceFree l := by
  simp only [RaceFree, List.pairwise_map, conflict_rename, hb_rename hinj]

theorem hbOrder_rename {ρ : Nat → Nat} (hinj : ∀ x y, ρ x = ρ y → x = y) (l : List Event) :
    HbOrder (l.map (Event.rename ρ)) ↔ HbOrder l := by
  simp only [HbOrder, List.pairwise_map, hb_rename hinj]

/-- Traces equal up to an injective renaming of instruction instances and a reordering. -/
def SameEvents (tQ tP : List Event) : Prop :=
  ∃ ρ : Nat → Nat, (∀ x y, ρ x = ρ y → x = y) ∧ (tP.map (Event.rename ρ)).Perm tQ

end TIV.Meta
