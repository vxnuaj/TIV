import TIV.Meta.Safe

/-! # The frame lemma: an execution reads only the free atoms of its tree

`fvB t a` says atom `a` is read by `t` before `t` binds it. Two environments that agree on the
free atoms give the same execution (`exec_frame`). Used to relate the two branches of an `if`
whose condition differs between two runs: what one branch binds and the other does not is never
read afterwards. -/

namespace TIV.Meta

open TIV TIV.Sem

/-- `a ∈ [lo, lo + n)`. -/
def inR (lo n a : Nat) : Bool := decide (lo ≤ a ∧ a < lo + n)

/-- Atoms `t` reads before binding them. -/
def fvB : STree → Nat → Bool
  | .done _ as, a => as.contains a
  | .bid _ res k, a => !(inR res 3 a) && fvB k a
  | .pure _ args res n k, a => args.contains a || (!(inR res n a) && fvB k a)
  | .mem _ args res n k, a => args.contains a || (!(inR res n a) && fvB k a)
  | .mov srcs res k, a => srcs.contains a || (!(inR res srcs.length a) && fvB k a)
  | .ite c t e, a => a == c || fvB t a || fvB e a
  | .loop _ lb ub st init iv body res n k, a =>
    a == lb || a == ub || a == st || init.contains a || (!(inR iv (init.length + 1) a) && fvB body a) ||
      (!(inR res n a) && fvB k a)
  | .wloop init bargs body res n k, a =>
    init.contains a || (!(inR bargs init.length a) && fvB body a) || (!(inR res n a) && fvB k a)
  | .red s args bargs body res k, a =>
    args.contains a || (!(inR bargs.head! bargs.length a) && fvB body a) || (!(inR res s.outs.length a) && fvB k a)

theorem map_get_congr {ν ν' : AEnv} {xs : List Nat} (h : ∀ a, a ∈ xs → ν a = ν' a) :
    xs.map ν.get = xs.map ν'.get :=
  List.map_congr_left fun a ha => h a ha

/-- Binding the same values keeps two environments in agreement on a tree's free atoms. -/
theorem agree_bindN {ν ν' : AEnv} {res : Nat} {vs : List Val} {k : STree} {n : Nat} (hn : vs.length = n)
    (h : ∀ a, (!(inR res n a) && fvB k a) = true → ν a = ν' a) :
    ∀ a, fvB k a = true → bindN ν res vs a = bindN ν' res vs a := by
  intro a ha
  rw [bindN_apply, bindN_apply, hn]
  split
  · rfl
  · next hr => exact h a (by simp [inR, hr, ha])

/-- **Frame lemma.** -/
theorem exec_frame (fm : FloatModel) (cx : Ctx) :
    ∀ (t : STree) (ν ν' : AEnv), (∀ a, fvB t a = true → ν a = ν' a) → exec fm cx t ν = exec fm cx t ν' := by
  intro t
  induction t with
  | done c as =>
    intro ν ν' h
    simp only [exec, map_get_congr (fun a ha => h a (by simpa [fvB] using ha))]
  | bid g res k ih =>
    intro ν ν' h
    simp only [exec]
    exact ih _ _ (agree_bindN (n := 3) (by cases g <;> simp [bidVals]) fun a ha => h a (by simpa [fvB] using ha))
  | pure s args res n k ih =>
    intro ν ν' h
    simp only [exec]
    rw [map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    split
    · next rs _ =>
      split
      · next hl => exact ih _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
      · rfl
    · rfl
  | mem s args res n k ih =>
    intro ν ν' h
    simp only [exec]
    rw [map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    congr 1
    funext rs
    split
    · next hl => exact ih _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
    · rfl
  | mov srcs res k ih =>
    intro ν ν' h
    simp only [exec]
    rw [map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    exact ih _ _ (agree_bindN (n := srcs.length) (by simp) fun a ha => h a (by simp [fvB, ha]))
  | ite c t e iht ihe =>
    intro ν ν' h
    simp only [exec, AEnv.get]
    rw [h c (by simp [fvB])]
    congr 1; funext ct; congr 1; funext b
    split
    · exact iht _ _ fun a ha => h a (by simp [fvB, ha])
    · exact ihe _ _ fun a ha => h a (by simp [fvB, ha])
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro ν ν' h
    simp only [exec, AEnv.get]
    rw [h lb (by simp [fvB]), h ub (by simp [fvB]), h st (by simp [fvB]),
      map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    congr 1; funext x
    obtain ⟨e, lo, hi, stp, maxv, bound⟩ := x
    dsimp only
    have hb : (fun i carried => if carried.length = init.length then
          exec fm cx body (bindN ν iv (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity")) =
        (fun i carried => if carried.length = init.length then
          exec fm cx body (bindN ν' iv (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity")) := by
      funext i carried
      split
      · next hl => exact ihb _ _ (agree_bindN (n := init.length + 1) (by simp [hl]) fun a ha => h a (by simp [fvB, ha]))
      · rfl
    rw [hb]
    congr 1; funext vs
    split
    · next hl => exact ihk _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
    · rfl
  | wloop init bargs body res n k ihb ihk =>
    intro ν ν' h
    simp only [exec]
    rw [map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    have hb : (fun carried => if carried.length = init.length then exec fm cx body (bindN ν bargs carried)
          else .fail (.ub "loop arity")) =
        (fun carried => if carried.length = init.length then exec fm cx body (bindN ν' bargs carried)
          else .fail (.ub "loop arity")) := by
      funext carried
      split
      · next hl => exact ihb _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
      · rfl
    rw [hb]
    congr 1; funext r
    split
    · rfl
    · split
      · next hl => exact ihk _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
      · rfl
  | red s args bargs body res k ihb ihk =>
    intro ν ν' h
    simp only [exec]
    rw [map_get_congr (fun a ha => h a (by simp [fvB, ha]))]
    have hb : (fun xs => if xs.length = bargs.length then exec fm cx body (bindN ν bargs.head! xs)
          else .fail (.ub "reduce arity")) =
        (fun xs => if xs.length = bargs.length then exec fm cx body (bindN ν' bargs.head! xs)
          else .fail (.ub "reduce arity")) := by
      funext xs
      split
      · next hl => exact ihb _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
      · rfl
    rw [hb]
    congr 1; funext vs
    split
    · next hl => exact ihk _ _ (agree_bindN hl fun a ha => h a (by simp [fvB, ha]))
    · rfl

end TIV.Meta
