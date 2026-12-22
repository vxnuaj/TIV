/-
The certificate statement (spec §5.2) and non-vacuity by evaluation.
-/
import TIV.Meta.CheckSound
import TIV.Meta.RaceFast

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

/-- The canonical handler, refusing unspecified values and reduction orders (`none`). When it
succeeds, every canonical oracle gives the same execution (`handleNC_sound`). -/
def handleNC : Eff α → HS → Option (Except Fail α × HS)
  | .ret a, s => some (.ok a, s)
  | .fail e, s => some (.error e, s)
  | .fresh k, s => handleNC (k s.next) s.fresh
  | .read addr e deps k, s =>
    match access s.allocs addr e false with
    | some err => some (.error err, s)
    | none => handleNC (k (s.readEv addr deps).val) (s.pushRead (s.readEv addr deps) (s.readEv addr deps).val)
  | .write addr e v deps k, s =>
    match access s.allocs addr e true with
    | some err => some (.error err, s)
    | none => handleNC k (s.pushWrite addr v deps)
  | .unspec _, _ => none
  | .order _ _, _ => none
  | .setBlk b k, s => handleNC k { s with blk := b }
  | .attr a k, s => handleNC k { s with attr := a }
  | .tick k, s => handleNC (k ()) s

theorem handleNC_sound (o : Oracle) (ho : o.read = none) :
    ∀ (t : Eff α) (s : HS) (r : Except Fail α × HS), handleNC t s = some r → handle o t s = r := by
  intro t
  induction t with
  | ret a => intro s r h; simp [handleNC] at h; simp [handle, h]
  | fail e => intro s r h; simp [handleNC] at h; simp [handle, h]
  | fresh k ih => intro s r h; exact ih _ _ _ h
  | read a e d k ih =>
    intro s r h
    simp only [handleNC] at h
    simp only [handle]
    split
    · rename_i hacc; simp only [hacc] at h; cases h; rfl
    · rename_i hacc
      simp only [hacc] at h
      have : o.answer s (s.readEv a d) = (s.readEv a d).val := by simp [Oracle.answer, ho]
      rw [this]; exact ih _ _ _ h
  | write a e v d k ih =>
    intro s r h
    simp only [handleNC] at h
    simp only [handle]
    split
    · rename_i hacc; simp only [hacc] at h; cases h; rfl
    · rename_i hacc; simp only [hacc] at h; exact ih _ _ h
  | unspec k _ => intro s r h; simp [handleNC] at h
  | order n k _ => intro s r h; simp [handleNC] at h
  | setBlk b k ih => intro s r h; exact ih _ _ h
  | attr b_a k ih => intro s r h; exact ih _ _ h
  | tick k ih => intro s r h; exact ih _ _ _ h

/-- Non-vacuity by evaluation: if the canonical execution needs no choices, completes and is
race-free, the kernel is `Defined` on that launch. -/
theorem defined_of_eval (fm : FloatModel) (P : Op) (L : Launch) (r : Except Fail Unit × HS)
    (h : handleNC (program fm P L) L.initState = some r) (hok : r.1 = .ok ()) (hrf : RaceFree r.2.trace.toList) :
    Defined fm P L := by
  rw [defined_iff_canonical]
  intro o ho
  have := handleNC_sound o ho _ _ _ h
  show (handle o (program fm P L) L.initState).1 = _ ∧ RaceFree (handle o (program fm P L) L.initState).2.trace.toList
  rw [this]; exact ⟨hok, hrf⟩

instance (tr : List Event) : Decidable (RaceFree tr) := by
  unfold RaceFree; exact inferInstance

/-- Decidable form of the non-vacuity check. -/
def definedB (fm : FloatModel) (P : Op) (L : Launch) : Bool :=
  match handleNC (program fm P L) L.initState with
  | some (.ok (), s) => raceFreeFast s.trace.toList
  | _ => false

theorem defined_of_definedB (fm : FloatModel) (P : Op) (L : Launch) (h : definedB fm P L = true) :
    Defined fm P L := by
  unfold definedB at h
  split at h
  · rename_i s hs
    exact defined_of_eval fm P L _ hs rfl (raceFreeFast_sound _ h)
  · cases h

/-- **TIVVerified (spec §5.2).** `Q` refines `P` under `C` for every float model, and `P` is
defined on some launch satisfying `C` under the reference float model. -/
def TIVVerified (P Q : Op) (C : Launch → Prop) : Prop :=
  (∀ fm, Refines fm P Q C) ∧ ∃ L, C L ∧ Defined execModel P L

theorem verified (P Q : Op) (C : Launch → Prop) (h : check P Q = true) (L : Launch) (hC : C L)
    (hd : definedB execModel P L = true) : TIVVerified P Q C :=
  ⟨fun fm => check_refines P Q h fm C, L, hC, defined_of_definedB execModel P L hd⟩

end TIV.Meta

namespace TIV.Meta
open TIV.Sem TIV.Check

/-- `strict_ub`: the checker's refinement also holds when flagged integer overflow is immediate
undefined behavior (MD-2 strict variant). -/
theorem check_refines_strict (P Q : Op) (h : check P Q = true) (fm : FloatModel) (C : Launch → Prop) :
    Refines { fm with strictUB := true } P Q C := check_refines P Q h _ C

end TIV.Meta
