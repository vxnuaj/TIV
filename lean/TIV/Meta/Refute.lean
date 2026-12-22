/-
Lean-checked counterexamples : a launch on which `P` is defined and `Q` completes
with a different final memory refutes refinement.
-/
import TIV.Meta.Verified

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

/-- Executable refutation check. -/
def refutesB (fm : FloatModel) (P Q : Op) (L : Launch) : Bool :=
  match handleNC (program fm P L) L.initState, handleNC (program fm Q L) L.initState with
  | some (.ok (), sP), some (.ok (), sQ) =>
    raceFreeFast sP.trace.toList && decide (obsMem L sP.trace.toList ≠ obsMem L sQ.trace.toList)
  | _, _ => false

/-- A canonical execution that is race-free is legal. -/
theorem canonical_legal (fm : FloatModel) (P : Op) (L : Launch) (o : Oracle) (ho : o.read = none)
    (hrf : RaceFree (run fm o P L).2.trace.toList) : LegalExecution fm P L o := by
  have hl := hbOracle_legal_run fm o P L
  have he := run_determinism fm (hbOracle L.init o) P L hl (Or.inr (by rw [canon_hbOracle _ _ ho]; exact hrf))
  rw [canon_hbOracle _ _ ho] at he
  unfold LegalExecution; rw [← he]; exact hl

/-- **Refutation.** If `P` is defined on `L` and `Q`'s canonical execution completes there with a
different final memory, `Q` does not refine `P` (under the contract admitting just `L`). -/
theorem not_refines_of_refutesB (fm : FloatModel) (P Q : Op) (L : Launch) (h : refutesB fm P Q L = true) :
    ¬ Refines fm P Q (· = L) := by
  unfold refutesB at h
  split at h
  · rename_i sP sQ hP hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hrfP, hne⟩ := h
    replace hrfP := raceFreeFast_sound _ hrfP
    intro hR
    have hDP : Defined fm P L := defined_of_eval fm P L _ hP rfl hrfP
    obtain ⟨hDQ, hobs⟩ := hR L rfl hDP
    -- Q's canonical execution is legal, completes, and has memory obsMem sQ
    have eQ : run fm Oracle.canonical Q L = (.ok (), sQ) := handleNC_sound _ rfl _ _ _ hQ
    have hlQ : LegalExecution fm Q L Oracle.canonical :=
      canonical_legal fm Q L _ rfl ((defined_iff_canonical fm Q L).mp hDQ Oracle.canonical rfl).2
    have hmQ : Observations fm Q L (obsMem L sQ.trace.toList) := ⟨_, hlQ, by rw [eQ], by rw [eQ]⟩
    obtain ⟨oP, hlP, _, hmP⟩ := hobs _ hmQ
    -- every legal execution of the defined P is its canonical one, which is sP
    have e1 := run_determinism fm oP P L hlP (Or.inl (hDP oP hlP).2)
    have e2 : run fm oP.canon P L = (.ok (), sP) := handleNC_sound _ rfl _ _ _ hP
    rw [e1, e2] at hmP
    exact hne hmP
  · cases h

end TIV.Meta
