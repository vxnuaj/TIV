/-
Program-level meta-theorems (spec §4.4 and §5.3), stated over the §5.1 objects
`LegalExecution`, `Defined` and `Observations` for every kernel `P` and launch `L`.
-/
import TIV.Sem.Exec
import TIV.Meta.Handler

namespace TIV.Meta

open TIV TIV.Sem

variable (fm : FloatModel)

theorem good_run (o : Oracle) (P : Op) (L : Launch) : Good (run fm o P L).2 :=
  good_final o _ _ (good_initial _)

/-- Determinism at the program level. -/
theorem run_determinism (o : Oracle) (P : Op) (L : Launch) (hl : LegalExecution fm P L o)
    (hr : RaceFree (run fm o P L).2.trace.toList ∨ RaceFree (run fm o.canon P L).2.trace.toList) :
    run fm o P L = run fm o.canon P L :=
  determinism o _ _ (good_initial _) hl hr

theorem hbOracle_legal_run (o : Oracle) (P : Op) (L : Launch) :
    LegalExecution fm P L (hbOracle L.init o) :=
  hbOracle_legal o _ _ (good_initial _) (by intro e he; simp at he)

/-- `Defined` is decided by the canonical executions: a kernel is defined exactly when, for every
choice of unspecified values and reduction orders, the canonical execution is free of immediate
undefined behavior and of data races. -/
theorem defined_iff_canonical (P : Op) (L : Launch) :
    Defined fm P L ↔ ∀ o : Oracle, o.read = none →
      (run fm o P L).1 = .ok () ∧ RaceFree (run fm o P L).2.trace.toList := by
  constructor
  · intro hD o ho
    have hl := hbOracle_legal_run fm o P L
    have h := hD _ hl
    have he := run_determinism fm _ P L hl (Or.inl h.2)
    rw [canon_hbOracle _ _ ho] at he
    rw [← he]; exact h
  · intro h o hl
    have hc := h o.canon rfl
    rw [run_determinism fm o P L hl (Or.inr hc.2)]
    exact hc

/-- **Cross-block noninterference.** In every legal execution of a defined kernel, events of
different tile blocks never conflict. -/
theorem noninterference (P : Op) (L : Launch) (hD : Defined fm P L) (o : Oracle)
    (hl : LegalExecution fm P L o) :
    (run fm o P L).2.trace.toList.Pairwise (fun a b => a.blk ≠ b.blk → conflict a b = false) := by
  refine (hD o hl).2.imp ?_
  intro a b h hne
  cases hc : conflict a b
  · rfl
  · exfalso
    rcases h hc with h | h <;>
      simp only [hb, rpo, Bool.and_eq_true, beq_iff_eq] at h
    · exact hne h.1
    · exact hne h.1.symm

/-- The executable memory map agrees with the trace-defined observation. -/
theorem memory_eq_obsMem (o : Oracle) (P : Op) (L : Launch) :
    (run fm o P L).memory L = obsMem L (run fm o P L).2.trace.toList := by
  have hg := good_run fm o P L
  have hi : (run fm o P L).2.init = L.init := handle_init o _ _
  simp only [Outcome.memory, obsMem]
  congr 1; funext a; congr 1; funext i
  rw [← hi, hg.1]

/-! ### Memory-skeleton congruence (spec §5.3) -/

/-- Refinement of `P` by `Q` under contract `C` (spec §5.2, refinement part). -/
def Refines (P Q : Op) (C : Launch → Prop) : Prop :=
  ∀ L, C L → Defined fm P L →
    Defined fm Q L ∧ ∀ m, Observations fm Q L m → Observations fm P L m

/-- **Memory-skeleton congruence.** Suppose that whenever `P` is defined, for every choice of
unspecified values and reduction orders, the canonical executions of `Q` and `P` end with the same
status and issue the same memory events up to an injective renaming of instruction instances and a
reordering. Then `Q` refines `P`. -/
theorem congruence (P Q : Op) (C : Launch → Prop)
    (h : ∀ L, C L → Defined fm P L → ∀ o : Oracle, o.read = none →
      (run fm o Q L).1 = (run fm o P L).1 ∧
      SameEvents (run fm o Q L).2.trace.toList (run fm o P L).2.trace.toList) :
    Refines fm P Q C := by
  intro L hC hD
  have hP := (defined_iff_canonical fm P L).mp hD
  have transfer : ∀ o : Oracle, o.read = none →
      RaceFree (run fm o Q L).2.trace.toList ∧
      ∀ x, seqValue (run fm o P L).2.trace.toList L.init x = seqValue (run fm o Q L).2.trace.toList L.init x := by
    intro o ho
    obtain ⟨_, ρ, hinj, hperm⟩ := h L hC hD o ho
    have hrfP := (hP o ho).2
    have hrfM := (raceFree_rename hinj _).mpr hrfP
    have hoM := (hbOrder_rename hinj _).mpr (hbOrder_of_good _ (good_run fm o P L))
    have hoQ := hbOrder_of_good _ (good_run fm o Q L)
    have hre := reorder hperm hrfM hoM hoQ
    refine ⟨hre.1, fun x => ?_⟩
    rw [← hre.2 L.init x, seqValue_rename]
  have hDQ : Defined fm Q L := by
    rw [defined_iff_canonical]
    intro o ho
    refine ⟨?_, (transfer o ho).1⟩
    rw [(h L hC hD o ho).1]; exact (hP o ho).1
  refine ⟨hDQ, ?_⟩
  rintro m ⟨oQ, hlQ, hokQ, hmQ⟩
  have hcQ := (defined_iff_canonical fm Q L).mp hDQ oQ.canon rfl
  have eQ := run_determinism fm oQ Q L hlQ (Or.inr hcQ.2)
  have hlP := hbOracle_legal_run fm oQ.canon P L
  have eP := run_determinism fm _ P L hlP (Or.inl (hD _ hlP).2)
  rw [canon_hbOracle _ _ rfl] at eP
  refine ⟨_, hlP, ?_, ?_⟩
  · rw [eP, ← (h L hC hD oQ.canon rfl).1, ← eQ]; exact hokQ
  · rw [eP, ← hmQ, eQ]
    simp only [obsMem, (transfer oQ.canon rfl).2]

end TIV.Meta
