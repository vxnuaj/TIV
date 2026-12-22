/-
Contracts on semantic launches (spec §6.2), and counterexamples under a contract (§6.2 statuses
`COUNTEREXAMPLE (OBS)` and `COUNTEREXAMPLE (UB)`).
-/
import TIV.Contract
import TIV.Meta.Refute

namespace TIV.Contract

open TIV TIV.Sem

def termValue (c : Contract) (ints : Nat → Option Nat) (signed : Bool) : Term → Option Int
  | .arg i => (ints i).map fun v => if signed then toSigned (c.width i) v else (v : Int)
  | .const k => some k
  | .elemCount a => (c.allocs.find? (·.id == a)).map fun x => (x.count : Int)
  | .add a b => do let x ← termValue c ints signed a; let y ← termValue c ints signed b; pure (x + y)

/-- `L` is an admissible launch state of contract `c` (spec §6.2): the grid, one allocation per
contract allocation with its element type, size and writability (contents are arbitrary, except the
fixed contents of module globals, `fixedOK`), the
argument bindings, the integer ranges and the relations. The model's allocation layout is 256-byte
aligned, so alignments above 256 are not admitted. -/
def Contract.admitsShape (c : Contract) (L : Launch) : Bool :=
  let ints : Nat → Option Nat := fun i => match L.args[i]? with | some (.int v) => some v | _ => none
  L.grid == c.grid &&
  L.allocs.length == c.allocs.length &&
  (c.allocs.zip L.allocs).all (fun (a, (e, vals, wr)) =>
    e == a.elem && vals.length == a.count && wr == a.writable && a.align ≤ 256) &&
  L.args.length == c.args.length &&
  (List.range L.args.length).all (fun i => c.args.any (·.1 == i)) &&
  c.args.all (fun (i, b) => match b, L.args[i]? with
    | .pointer a off, some (.ptr k off') =>
      off == off' && (c.allocs.findIdx? (·.id == a)) == some k
    | .integer w lo hi, some (.int v) =>
      v < 2 ^ w &&
        (match lo with | some l => decide (toSigned w v ≥ l) | none => true) &&
        (match hi with | some h => decide (toSigned w v ≤ h) | none => true)
    | _, _ => false) &&
  c.relations.all (fun r =>
    match termValue c ints r.signed r.lhs, termValue c ints r.signed r.rhs with
    | some x, some y => match r.op with | "le" => decide (x ≤ y) | "lt" => decide (x < y) | _ => x == y
    | _, _ => false)

/-- The allocations with fixed contents (module `global`s) hold them. -/
def Contract.fixedOK (c : Contract) (L : Launch) : Bool :=
  (c.allocs.zip L.allocs).all fun (a, (_, vals, _)) => match a.init with | some v => vals == v | none => true

def Contract.admitsLaunch (c : Contract) (L : Launch) : Bool := c.admitsShape L && c.fixedOK L

end TIV.Contract

namespace TIV.Meta

open TIV TIV.Sem

/-- **Counterexample (OBS) under a contract.** -/
theorem not_refines_of_refutesB_at (fm : FloatModel) (P Q : Op) (C : Launch → Prop) (L : Launch) (hC : C L)
    (h : refutesB fm P Q L = true) : ¬ Refines fm P Q C := by
  intro hR
  exact not_refines_of_refutesB fm P Q L h (fun L' hL' hD => by subst hL'; exact hR L' hC hD)

/-- Executable check for a `COUNTEREXAMPLE (UB)`: `P` is defined on `L`, and `Q`'s canonical
execution needs no choices and reaches immediate undefined behavior or a data race. -/
def refutesUB (fm : FloatModel) (P Q : Op) (L : Launch) : Bool :=
  definedB fm P L &&
    match handleNC (program fm Q L) L.initState with
    | some (.error (.ub _), _) => true
    | some (.ok (), s) => !decide (RaceFree s.trace.toList)
    | _ => false

/-- **Counterexample (UB) under a contract.** -/
theorem not_refines_of_refutesUB (fm : FloatModel) (P Q : Op) (C : Launch → Prop) (L : Launch) (hC : C L)
    (h : refutesUB fm P Q L = true) : ¬ Refines fm P Q C := by
  unfold refutesUB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, hQ⟩ := h
  intro hR
  have hDQ := (hR L hC (defined_of_definedB fm P L hP)).1
  have hc := (defined_iff_canonical fm Q L).mp hDQ Oracle.canonical rfl
  revert hQ
  cases hq : handleNC (program fm Q L) L.initState with
  | none => intro h; cases h
  | some r =>
    have e : run fm Oracle.canonical Q L = r := handleNC_sound _ rfl _ _ _ hq
    rw [e] at hc
    obtain ⟨res, s⟩ := r
    cases res with
    | error err =>
      intro _; exact absurd hc.1 (by simp)
    | ok u =>
      intro h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h hc.2

end TIV.Meta
