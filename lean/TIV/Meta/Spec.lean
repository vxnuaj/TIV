/-
Specifications and the composition theorem.

A specification says, for a float model and a launch state, which final memories are correct (one
list of element bit patterns per allocation, as `Sem.obsMem`). Integer results are compared exactly;
float results are stated through the float model (MD-15), so a specification holds for a float model
or for all of them.

`Meets fm P C S`: on every launch the contract admits, `P` is defined and every final memory of a
legal execution satisfies `S`. The composition theorem: if `P` meets `S` and `Q` refines `P` (a
TIV certificate), then `Q` meets `S`. It is proved once, here, for the v1 model (`Refines`,
`TIVVerified`) and for the full memory model (`RefinesF`, `TIVVerifiedF`).
-/
import TIV.Meta.V1Transfer
import TIV.Meta.NonVacuous

namespace TIV.Meta.Spec

open TIV TIV.Sem TIV.Meta

/-- A specification: the correct final memories for a float model and a launch state. -/
abbrev Spec := FloatModel → Launch → List (List Nat) → Prop

/-- `P` meets `S` under contract `C` (v1 model). -/
def Meets (fm : FloatModel) (P : Op) (C : Launch → Prop) (S : Spec) : Prop :=
  ∀ L, C L → Defined fm P L ∧ ∀ m, Observations fm P L m → S fm L m

/-- **Composition (v1).** A refinement of `P` meets every specification `P` meets. -/
theorem meets_of_refines {fm : FloatModel} {P Q : Op} {C : Launch → Prop} {S : Spec}
    (h : Refines fm P Q C) (hP : Meets fm P C S) : Meets fm Q C S := by
  intro L hC
  obtain ⟨hD, hS⟩ := hP L hC
  obtain ⟨hDQ, hO⟩ := h L hC hD
  exact ⟨hDQ, fun m hm => hS m (hO m hm)⟩

/-- A weaker specification is met too. -/
theorem meets_mono {fm : FloatModel} {P : Op} {C : Launch → Prop} {S S' : Spec} (h : Meets fm P C S)
    (hS : ∀ L m, C L → S fm L m → S' fm L m) : Meets fm P C S' := by
  intro L hC
  obtain ⟨hD, hO⟩ := h L hC
  exact ⟨hD, fun m hm => hS L m hC (hO m hm)⟩

/-- **Composition with a TIV certificate (v1).** -/
theorem meets_of_verified {P Q : Op} {C : Launch → Prop} {S : Spec} (hv : TIVVerified P Q C)
    (hP : ∀ fm, Meets fm P C S) : ∀ fm, Meets fm Q C S :=
  fun fm => meets_of_refines (hv.1 fm) (hP fm)

/-- The final memory of the full model's final-value function, per allocation and element. -/
def memOf (L : Launch) (f : Nat → Nat) : List (List Nat) :=
  (layout L.allocs).toList.map fun a => (List.range a.data.size).map fun i => f (a.base + i * a.elem.size)

/-- `P` meets `S` under contract `C` in the full memory model. -/
def MeetsF (fm : FloatModel) (P : Op) (C : Launch → Prop) (S : Spec) : Prop :=
  ∀ L, C L → DefinedF fm P L ∧ ∀ f, ObsF fm P L f → S fm L (memOf L f)

/-- **Composition (full memory model).** -/
theorem meetsF_of_refinesF {fm : FloatModel} {P Q : Op} {C : Launch → Prop} {S : Spec}
    (h : RefinesF fm P Q C) (hP : MeetsF fm P C S) : MeetsF fm Q C S := by
  intro L hC
  obtain ⟨hD, hS⟩ := hP L hC
  obtain ⟨hDQ, hO⟩ := h L hC hD
  exact ⟨hDQ, fun f hf => hS f (hO f hf)⟩

/-- **Composition with a full-model certificate**, which covers kernels with atomics. -/
theorem meetsF_of_verifiedF {P Q : Op} {C : Launch → Prop} {S : Spec} (hv : V1.TIVVerifiedF P Q C)
    (hP : ∀ fm, MeetsF fm P C S) : ∀ fm, MeetsF fm Q C S :=
  fun fm => meetsF_of_refinesF (hv.1 fm) (hP fm)

/-- The same with the non-vacuous full-model certificate (`NV.TIVVerifiedFN`, the driver's
route for kernels with atomics). -/
theorem meetsF_of_verifiedFN {P Q : Op} {C : Launch → Prop} {S : Spec} (hv : NV.TIVVerifiedFN P Q C)
    (hP : ∀ fm, MeetsF fm P C S) : ∀ fm, MeetsF fm Q C S :=
  fun fm => meetsF_of_refinesF (hv.1 fm) (hP fm)

end TIV.Meta.Spec
