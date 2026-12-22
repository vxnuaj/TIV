/-
Refinement relative to a set of choices.

The oracle may give an unspecified lane any natural number (MD-3), wider than the lane's type, and the
symbolic term models need that freedom (`Meta.Param` lets unspecified lanes be junk). A physical GPU makes
only some of these choices. Every statement here is relative to an arbitrary set `S` of choices of
unspecified values and reduction orders (reads stay free): `DefinedOn`, `ObservationsOn`, `RefinesOn`.
The checker's guarantee holds relative to every such set (`check_refines_on`), in particular the
physically possible choices, because it is per choice: on every choice where `P` completes, `Q` runs
identically (`check_sound`). So the unbounded domain never lets an impossible value stand in for a
physical behavior of `Q`.
-/
import TIV.Meta.CheckSound
import TIV.Meta.Program

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

variable (fm : FloatModel)

/-- The oracle's choices of unspecified values and reduction orders lie in `S`. -/
def Chosen (S : (Nat → Nat) → (Nat → Nat → List Nat) → Prop) (o : Oracle) : Prop := S o.unspec o.reduceOrder

/-- `Defined` over the oracles whose choices lie in `S`. -/
def DefinedOn (S : (Nat → Nat) → (Nat → Nat → List Nat) → Prop) (P : Op) (L : Launch) : Prop :=
  ∀ o, Chosen S o → LegalExecution fm P L o → (run fm o P L).1 = .ok () ∧ RaceFree (run fm o P L).2.trace.toList

/-- `Observations` over the oracles whose choices lie in `S`. -/
def ObservationsOn (S : (Nat → Nat) → (Nat → Nat → List Nat) → Prop) (P : Op) (L : Launch) :
    List (List Nat) → Prop :=
  fun mem => ∃ o, Chosen S o ∧ LegalExecution fm P L o ∧ (run fm o P L).1 = .ok () ∧
    obsMem L (run fm o P L).2.trace.toList = mem

/-- `Refines` over the oracles whose choices lie in `S`. -/
def RefinesOn (S : (Nat → Nat) → (Nat → Nat → List Nat) → Prop) (P Q : Op) (C : Launch → Prop) : Prop :=
  ∀ L, C L → DefinedOn fm S P L →
    DefinedOn fm S Q L ∧ ∀ m, ObservationsOn fm S Q L m → ObservationsOn fm S P L m

theorem chosen_canon {S} {o : Oracle} (h : Chosen S o) : Chosen S o.canon := h

theorem chosen_hb {S} {o : Oracle} (init : Nat → Nat) (h : Chosen S o) : Chosen S (hbOracle init o) := h

/-- `DefinedOn` is decided by the canonical executions of the chosen oracles. -/
theorem definedOn_iff_canonical (S) (P : Op) (L : Launch) :
    DefinedOn fm S P L ↔ ∀ o : Oracle, Chosen S o → o.read = none →
      (run fm o P L).1 = .ok () ∧ RaceFree (run fm o P L).2.trace.toList := by
  constructor
  · intro hD o hS ho
    have hl := hbOracle_legal_run fm o P L
    have h := hD _ (chosen_hb L.init hS) hl
    have he := run_determinism fm _ P L hl (Or.inl h.2)
    rw [canon_hbOracle _ _ ho] at he
    rw [← he]; exact h
  · intro h o hS hl
    have hc := h o.canon (chosen_canon hS) rfl
    rw [run_determinism fm o P L hl (Or.inr hc.2)]
    exact hc

/-- **The checker's refinement holds relative to every set of choices**, the physically possible
ones in particular. -/
theorem check_refines_on (P Q : Op) (h : check P Q = true) (S) (C : Launch → Prop) :
    RefinesOn fm S P Q C := by
  intro L _ hD
  have hP := (definedOn_iff_canonical fm S P L).mp hD
  have same : ∀ o : Oracle, Chosen S o → o.read = none → run fm o Q L = run fm o P L := by
    intro o hS ho
    exact check_sound P Q h fm L o _ ⟨(), (hP o hS ho).1⟩
  have hDQ : DefinedOn fm S Q L := by
    rw [definedOn_iff_canonical]
    intro o hS ho
    rw [same o hS ho]; exact hP o hS ho
  refine ⟨hDQ, ?_⟩
  rintro m ⟨oQ, hSQ, hlQ, hokQ, hmQ⟩
  have hcQ := (definedOn_iff_canonical fm S Q L).mp hDQ oQ.canon (chosen_canon hSQ) rfl
  have eQ := run_determinism fm oQ Q L hlQ (Or.inr hcQ.2)
  have hlP := hbOracle_legal_run fm oQ.canon P L
  have eP := run_determinism fm _ P L hlP (Or.inl (hD _ (chosen_hb L.init (chosen_canon hSQ)) hlP).2)
  rw [canon_hbOracle _ _ rfl] at eP
  have hs := same oQ.canon (chosen_canon hSQ) rfl
  refine ⟨_, chosen_hb L.init (chosen_canon hSQ), hlP, ?_, ?_⟩
  · rw [eP, ← hs, ← eQ]; exact hokQ
  · rw [eP, ← hs, ← eQ]; exact hmQ

/-- The choices a GPU can make for lanes of width at most 64 (MD-3): every unspecified value fits in
64 bits. (A lane's own type may be narrower; any such `S` works with `check_refines_on`.) -/
def Fits64 : (Nat → Nat) → (Nat → Nat → List Nat) → Prop := fun u _ => ∀ k, u k < 2 ^ 64

example (P Q : Op) (h : check P Q = true) (C : Launch → Prop) : RefinesOn fm Fits64 P Q C :=
  check_refines_on fm P Q h Fits64 C

end TIV.Meta
