/-
`cbv` rule for `Check.pe` (pre-paper review, 6 Dec 2026). Not an attribute: certificates that need it
enable it locally with `attribute [local cbv_eval] TIV.Check.pe_app_cbv`.
-/
import TIV.Check

namespace TIV.Check

open TIV.Sem

/-! `cbv` simplifies the condition of a `Prop`-valued `if` as a proposition instead of deciding it,
and gets stuck on `termFact pts t = some ([], .int 1)` in `pe`. `pe_app_cbv` restates that arm with a
decided condition; certificates enable it with `attribute [local cbv_eval] Check.pe_app_cbv`
(pre-paper review, 6 Dec 2026: the canonicalizer `select`/`if` pairs at Tier K). -/

/-- The `app` arm of `pe`, with the fact test decided. -/
def peApp (pts : List Ty) (pc : List (Term × Bool)) (s : Sig) (args : List Term) (n k : Nat) : Option Val :=
  if (Term.app s args n k).closed then ((Term.app s args n k).eval execModel ⟨0, 1⟩ (fun _ => default)).toOption
  else if decide (termFact pts (.app s args n k) = some ([], .int 1)) && (decided pc (.app s args n k)).isSome then
    (decided pc (.app s args n k)).map bitVal
  else if peOp s then
    match peList pts pc args with
    | some vs =>
      match pureStep execModel s.toOp vs with
      | .ok rs => if rs.length = n then some (rs.getD k default) else none
      | .error _ => none
    | none => none
  else none

theorem pe_app_cbv (pts : List Ty) (pc : List (Term × Bool)) (s : Sig) (args : List Term) (n k : Nat) :
    pe pts pc (.app s args n k) = peApp pts pc s args n k := by
  unfold peApp; rw [pe]
  by_cases h : termFact pts (.app s args n k) = some ([], .int 1) <;>
    simp only [h, decide_true, decide_false, Bool.true_and, Bool.false_and, true_and, false_and,
      Bool.false_eq_true] <;> rfl

end TIV.Check
