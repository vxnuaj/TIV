/-
Race freedom within one tile block with atomics. Every conflicting pair is ordered by
restricted program order, except an atomic lane's own read and write (an earlier read and a later
write of one instance with one RMW tag and scopes), which the full model makes morally strong.

The check sorts events by address, each tagged with its trace position, so the exemption can tell
the earlier event of a pair from the later one.
-/
import TIV.Meta.RaceFast

namespace TIV.Meta

open TIV.Sem

/-- An atomic lane's read `a` and its write `b`. -/
def RmwRW (a b : Event) : Bool :=
  a.kind == .read && b.kind == .write && a.inst == b.inst && a.rmw.isSome && a.rmw == b.rmw &&
    a.scope.isSome && b.scope.isSome

/-- Race freedom up to RMW pairs, by trace order. -/
def RaceFreeA (tr : List Event) : Prop :=
  tr.Pairwise fun a b => conflict a b = true → hb a b = true ∨ hb b a = true ∨ RmwRW a b = true

/-- The pair check on position-tagged events (symmetric). -/
def pairOKI (x y : Event × Nat) : Bool :=
  !conflict x.1 y.1 || hb x.1 y.1 || hb y.1 x.1 || (decide (x.2 < y.2) && RmwRW x.1 y.1) ||
    (decide (y.2 < x.2) && RmwRW y.1 x.1)

def addrLeI (a b : Event × Nat) : Bool := decide (a.1.addr ≤ b.1.addr)

def runCheckI : List (Event × Nat) → Bool
  | [] => true
  | a :: rest => (rest.takeWhile (fun b => b.1.addr == a.1.addr)).all (pairOKI a ·) && runCheckI rest

def raceFreeFastA (tr : List Event) : Bool := runCheckI (tr.zipIdx.mergeSort addrLeI)

theorem pairOKI_symm (x y : Event × Nat) : pairOKI x y = pairOKI y x := by
  simp only [pairOKI, conflict_symm x.1 y.1]
  cases conflict y.1 x.1 <;> cases hb x.1 y.1 <;> cases hb y.1 x.1 <;>
    cases decide (x.2 < y.2) <;> cases decide (y.2 < x.2) <;> cases RmwRW x.1 y.1 <;> cases RmwRW y.1 x.1 <;> rfl

theorem mem_takeWhile_of_sortedI (a : Event × Nat) :
    ∀ (rest : List (Event × Nat)), (a :: rest).Pairwise (fun x y => addrLeI x y = true) →
      ∀ b ∈ rest, b.1.addr = a.1.addr → b ∈ rest.takeWhile (fun b => b.1.addr == a.1.addr)
  | [], _, b, hb, _ => by simp at hb
  | c :: rest', hs, b, hb, he => by
    simp only [List.takeWhile_cons]
    by_cases hc : c.1.addr = a.1.addr
    · simp only [hc, beq_self_eq_true, ite_true, List.mem_cons]
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Or.inl rfl
      · right
        apply mem_takeWhile_of_sortedI a rest' _ b hb he
        exact (hs.sublist (List.Sublist.cons₂ a (List.sublist_cons_self c rest')))
    · exfalso
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hc he
      · have h1 : addrLeI a c = true := (List.pairwise_cons.mp hs).1 c (by simp)
        have h2 : addrLeI c b = true := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b hb
        simp only [addrLeI, decide_eq_true_eq] at h1 h2
        omega

theorem runCheckI_sound : ∀ (l : List (Event × Nat)), l.Pairwise (fun x y => addrLeI x y = true) →
    runCheckI l = true → l.Pairwise (fun x y => pairOKI x y = true)
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hs, h => by
    simp only [runCheckI, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hrun, hrest⟩ := h
    refine List.pairwise_cons.mpr ⟨?_, runCheckI_sound rest (List.pairwise_cons.mp hs).2 hrest⟩
    intro b hb
    by_cases heq : b.1.addr = a.1.addr
    · exact hrun b (mem_takeWhile_of_sortedI a rest hs b hb heq)
    · have : conflict a.1 b.1 = false := by
        simp only [conflict, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Or.inl (Ne.symm heq)
      simp [pairOKI, this]

theorem raceFreeFastA_sound (tr : List Event) (h : raceFreeFastA tr = true) : RaceFreeA tr := by
  have hs : (tr.zipIdx.mergeSort addrLeI).Pairwise (fun x y => addrLeI x y = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [addrLeI, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [addrLeI, Bool.or_eq_true, decide_eq_true_eq]; omega) tr.zipIdx
  have h1 := runCheckI_sound _ hs h
  have h2 : tr.zipIdx.Pairwise (fun x y => pairOKI x y = true) :=
    ((List.mergeSort_perm tr.zipIdx addrLeI).pairwise_iff (fun {x y} h => by rw [pairOKI_symm]; exact h)).mp h1
  unfold RaceFreeA
  rw [List.pairwise_iff_getElem] at h2 ⊢
  intro i j hi hj hij hc
  have hi' : i < tr.zipIdx.length := by simpa using hi
  have hj' : j < tr.zipIdx.length := by simpa using hj
  have := h2 i j hi' hj' hij
  simp only [List.getElem_zipIdx, pairOKI, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [Nat.zero_add] at this
  rcases this with ((((h | h) | h) | h) | h)
  · rw [hc] at h; cases h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.2)
  · omega

end TIV.Meta
