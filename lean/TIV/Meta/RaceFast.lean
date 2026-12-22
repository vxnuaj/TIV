/-
A fast, proved-sound race-freedom check. `RaceFree` as a `Pairwise` decision is quadratic in the
trace; sorting by address and comparing each event only with the following events at the same
address is near-linear when each address is accessed a few times. Soundness:
`raceFreeFast_sound : raceFreeFast tr = true → RaceFree tr`.
-/
import TIV.Meta.Trace

namespace TIV.Meta

open TIV.Sem

def addrLe (a b : Event) : Bool := decide (a.addr ≤ b.addr)

/-- On a list sorted by address: each event against the following run of equal addresses. -/
def runCheck : List Event → Bool
  | [] => true
  | a :: rest =>
    (rest.takeWhile (fun b => b.addr == a.addr)).all (fun b => !conflict a b || hb a b || hb b a) &&
      runCheck rest

def raceFreeFast (tr : List Event) : Bool := runCheck (tr.mergeSort addrLe)

theorem mem_takeWhile_of_sorted (a : Event) :
    ∀ (rest : List Event), (a :: rest).Pairwise (fun x y => addrLe x y = true) →
      ∀ b ∈ rest, b.addr = a.addr → b ∈ rest.takeWhile (fun b => b.addr == a.addr)
  | [], _, b, hb, _ => by simp at hb
  | c :: rest', hs, b, hb, he => by
    simp only [List.takeWhile_cons]
    by_cases hc : c.addr = a.addr
    · simp only [hc, beq_self_eq_true, ite_true, List.mem_cons]
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Or.inl rfl
      · right
        apply mem_takeWhile_of_sorted a rest' _ b hb he
        exact (hs.sublist (List.Sublist.cons₂ a (List.sublist_cons_self c rest')))
    · exfalso
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hc he
      · have h1 : addrLe a c = true := (List.pairwise_cons.mp hs).1 c (by simp)
        have h2 : addrLe c b = true := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b hb
        simp only [addrLe, decide_eq_true_eq] at h1 h2
        omega

theorem runCheck_sound : ∀ (l : List Event), l.Pairwise (fun x y => addrLe x y = true) →
    runCheck l = true → RaceFree l
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hs, h => by
    simp only [runCheck, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hrun, hrest⟩ := h
    refine List.pairwise_cons.mpr ⟨?_, runCheck_sound rest (List.pairwise_cons.mp hs).2 hrest⟩
    intro b hb hc
    have heq : b.addr = a.addr := by
      simp only [conflict, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.symm
    have := hrun b (mem_takeWhile_of_sorted a rest hs b hb heq)
    simp only [hc, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    exact this

theorem raceFreeFast_sound (tr : List Event) (h : raceFreeFast tr = true) : RaceFree tr := by
  have hs : (tr.mergeSort addrLe).Pairwise (fun x y => addrLe x y = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [addrLe, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [addrLe, Bool.or_eq_true, decide_eq_true_eq]; omega) tr
  exact raceFree_perm (List.mergeSort_perm tr addrLe) (runCheck_sound _ hs h)

end TIV.Meta
