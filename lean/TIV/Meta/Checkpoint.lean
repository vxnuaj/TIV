import TIV.Meta.CheckSound
import TIV.Meta.RaceFast
import TIV.Meta.Frame

/-! # Checkpointed runs

A Tier K witness evaluates a whole kernel run by `cbv`, whose memory grows with the run's total work.
Splitting the run bounds it: `pre` executes the first `k` straight-line nodes of a tree with the
environment as a list of bindings (data, so a printed literal can be compared with it), and
`exec_split` says that executing the tree equals executing `pre`, then the rest of the tree from
the bindings and the state `pre` reaches. A certificate states each chunk's end state as a literal
and proves each chunk by a separate `cbv` call. -/

namespace TIV.Meta

open TIV TIV.Sem

/-- An environment given by bindings over a base: the first binding of an atom wins. -/
def envOf (b : AEnv) : List (Nat × Val) → AEnv
  | [] => b
  | (a, v) :: E => (envOf b E).set a v

/-- A lookup in a cons of bindings, for `cbv` when `envOf` is opaque (lookups stay lazy). -/
theorem envOf_cons (b : AEnv) (a : Nat) (v : Val) (E : List (Nat × Val)) (x : Nat) :
    envOf b ((a, v) :: E) x = if x = a then v else envOf b E x := rfl

/-- The values the first node of `t` produces from bindings `E` and state `s` (the certificate's
name for a value it cannot print as data, such as a float constant's lanes). -/
def nodeVals (fm : FloatModel) (cx : Ctx) (b : AEnv) (t : STree) (E : List (Nat × Val)) (s : HS) : List Val :=
  match t with
  | .pure sg args _ _ _ => match pureStep fm sg.toOp (args.map (envOf b E).get) with | .ok rs => rs | _ => []
  | .mem sg args _ _ _ => match handle Oracle.canonical (memStep fm sg.toOp (args.map (envOf b E).get)) s with
    | (.ok rs, _) => rs | _ => []
  | .mov srcs _ _ => srcs.map (envOf b E).get
  | .bid g _ _ => bidVals cx g
  | _ => []

/-- Bind `vs` to the atoms from `res`, as `bindN` does. -/
def bindL (E : List (Nat × Val)) (res : Nat) : List Val → List (Nat × Val)
  | [] => E
  | v :: vs => bindL ((res, v) :: E) (res + 1) vs

theorem envOf_bindL (b : AEnv) : ∀ (vs : List Val) (E : List (Nat × Val)) (res : Nat),
    envOf b (bindL E res vs) = bindN (envOf b E) res vs
  | [], E, res => rfl
  | v :: vs, E, res => by
    simp only [bindL, bindN]
    rw [envOf_bindL b vs ((res, v) :: E) (res + 1)]
    rfl

/-- The first `k` straight-line nodes of a tree, with the environment as bindings over `b`. -/
def pre (fm : FloatModel) (cx : Ctx) (b : AEnv) : Nat → STree → List (Nat × Val) → M (List (Nat × Val))
  | 0, _, E => pure E
  | k + 1, .bid g res t, E => pre fm cx b k t (bindL E res (bidVals cx g))
  | k + 1, .pure s args res n t, E =>
    match pureStep fm s.toOp (args.map (envOf b E).get) with
    | .ok rs => if rs.length = n then pre fm cx b k t (bindL E res rs) else .fail (.ub "result count")
    | .error e => .fail e.pure
  | k + 1, .mem s args res n t, E => do
    let rs ← memStep fm s.toOp (args.map (envOf b E).get)
    if rs.length = n then pre fm cx b k t (bindL E res rs) else liftM (ub "result count" : PM (List (Nat × Val)))
  | k + 1, .mov srcs res t, E => pre fm cx b k t (bindL E res (srcs.map (envOf b E).get))
  | _ + 1, _, E => pure E

/-- The tree after the first `k` straight-line nodes. -/
def dropS : Nat → STree → STree
  | 0, t => t
  | k + 1, .bid _ _ t => dropS k t
  | k + 1, .pure _ _ _ _ t => dropS k t
  | k + 1, .mem _ _ _ _ t => dropS k t
  | k + 1, .mov _ _ t => dropS k t
  | _ + 1, t => t

/-- **Splitting a run.** -/
theorem exec_split (o : Oracle) (fm : FloatModel) (cx : Ctx) (b : AEnv) :
    ∀ (k : Nat) (t : STree) (E : List (Nat × Val)) (s : HS),
      handle o (exec fm cx t (envOf b E)) s =
        match handle o (pre fm cx b k t E) s with
        | (.ok E', s') => handle o (exec fm cx (dropS k t) (envOf b E')) s'
        | (.error e, s') => (.error e, s')
  | 0, t, E, s => rfl
  | k + 1, .bid g res t, E, s => by
    simp only [exec, pre, dropS]
    rw [← envOf_bindL]
    exact exec_split o fm cx b k t _ s
  | k + 1, .pure sg args res n t, E, s => by
    simp only [exec, pre, dropS]
    cases hp : pureStep fm sg.toOp (args.map (envOf b E).get) with
    | error e => rfl
    | ok rs =>
      simp only
      by_cases hl : rs.length = n
      · rw [if_pos hl, if_pos hl, ← envOf_bindL]
        exact exec_split o fm cx b k t _ s
      · rw [if_neg hl, if_neg hl]; rfl
  | k + 1, .mem sg args res n t, E, s => by
    simp only [exec, pre, dropS]
    rw [handle_bind, handle_bind]
    cases hm : handle o (memStep fm sg.toOp (args.map (envOf b E).get)) s with
    | mk r s1 =>
      cases r with
      | error e => rfl
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl, ← envOf_bindL]
          exact exec_split o fm cx b k t _ s1
        · rw [if_neg hl, if_neg hl, handle_lift, handle_lift]; rfl
  | k + 1, .mov srcs res t, E, s => by
    simp only [exec, pre, dropS]
    rw [← envOf_bindL]
    exact exec_split o fm cx b k t _ s
  | _ + 1, .done _ _, E, s => rfl
  | _ + 1, .ite _ _ _, E, s => rfl
  | _ + 1, .loop .., E, s => rfl
  | _ + 1, .wloop .., E, s => rfl
  | _ + 1, .red .., E, s => rfl

/-- The bindings of atoms the tree reads, first binding of each atom only (`seen`: atoms already
decided). -/
def prune (t : STree) : List Nat → List (Nat × Val) → List (Nat × Val)
  | _, [] => []
  | seen, (a, v) :: E =>
    if seen.contains a then prune t seen E
    else if fvB t a then (a, v) :: prune t (a :: seen) E
    else prune t (a :: seen) E

theorem prune_agree (b : AEnv) (t : STree) : ∀ (E : List (Nat × Val)) (seen : List Nat) (x : Nat),
    fvB t x = true → seen.contains x = false → envOf b (prune t seen E) x = envOf b E x
  | [], _, _, _, _ => rfl
  | (a, v) :: E, seen, x, hx, hs => by
    simp only [prune, envOf, AEnv.set]
    by_cases hxa : x = a
    · subst hxa
      rw [hs]
      simp only [Bool.false_eq_true, if_false, hx, if_true, envOf, AEnv.set]
    · rw [if_neg hxa]
      have hs' : (a :: seen).contains x = false := by simp_all
      split
      · exact prune_agree b t E seen x hx hs
      · split
        · simp only [envOf, AEnv.set, if_neg hxa]; exact prune_agree b t E (a :: seen) x hx hs'
        · exact prune_agree b t E (a :: seen) x hx hs'

/-- Dead bindings can be dropped: the run reads only its tree's free atoms (`exec_frame`). -/
theorem exec_prune (fm : FloatModel) (cx : Ctx) (b : AEnv) (t : STree) (E : List (Nat × Val)) :
    exec fm cx t (envOf b E) = exec fm cx t (envOf b (prune t [] E)) :=
  exec_frame fm cx t _ _ fun a ha => (prune_agree b t E [] a ha rfl).symm

/-- A one-block launch's run is the body's run from the initial state. -/
theorem run_of_exec (fm : FloatModel) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (hg : L.grid = 1)
    (h : (match handle Oracle.canonical (exec fm { blk := 0, grid := 1 } K.body
        (bindN (fun _ => default) 0 (paramVals K L))) { L.initState with blk := 0 } with
      | (.ok (c, _), s) => (match c with | .ret | .next => raceFreeFast s.trace.toList | _ => false)
      | _ => false) = true) :
    (match handle Oracle.canonical (program fm P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true := by
  revert h
  cases hx : handle Oracle.canonical (exec fm { blk := 0, grid := 1 } K.body
      (bindN (fun _ => default) 0 (paramVals K L))) { L.initState with blk := 0 } with
  | mk r s =>
    cases r with
    | error e => intro h; cases h
    | ok a =>
      obtain ⟨c, vs⟩ := a
      intro h
      simp only [program, hK, hg, runBlocks, handle_bind]
      simp only [pure, handle]
      rw [hx]
      cases c <;> simp_all [handle, pure, liftM, handle_lift]

end TIV.Meta
