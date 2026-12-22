/-
Soundness of the checker : `check P Q = true` implies that, for every float model,
launch and oracle, whenever `P` completes, `Q` behaves identically (same result, same final state,
hence the same trace and memory). With the program-level theorems this gives refinement.
-/
import TIV.Check
import TIV.Meta.Program

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

/-! ### Monad facts -/

theorem handle_bind (o : Oracle) (t : Eff α) (f : α → Eff β) (s : HS) :
    handle o (t >>= f) s = match handle o t s with
      | (.ok a, s') => handle o (f a) s'
      | (.error e, s') => (.error e, s') := by
  show handle o (Eff.bind t f) s = _
  induction t generalizing s with
  | ret a => rfl
  | fail e => rfl
  | fresh k ih => exact ih _ _
  | read a e d k ih =>
    simp only [Eff.bind, handle]; split
    · rfl
    · exact ih _ _
  | write a e v d k ih =>
    simp only [Eff.bind, handle]; split
    · rfl
    · exact ih _
  | unspec k ih => exact ih _ _
  | order n k ih => exact ih _ _
  | setBlk b k ih => exact ih _
  | attr b_a k ih => exact ih _
  | tick k ih => exact ih _ _

theorem handle_lift (o : Oracle) (x : PM α) (s : HS) :
    handle o (liftM x : Eff α) s = match x with
      | .ok a => (.ok a, s)
      | .error e => (.error e.pure, s) := by
  cases x <;> rfl

/-- `P` completes. -/
def Ok (r : Except Fail α × HS) : Prop := ∃ a, r.1 = .ok a

theorem ok_bind {o : Oracle} {t : Eff α} {f : α → Eff β} {s : HS} (h : Ok (handle o (t >>= f) s)) :
    ∃ a s', handle o t s = (.ok a, s') ∧ Ok (handle o (f a) s') := by
  rw [handle_bind] at h
  revert h
  rcases hh : handle o t s with ⟨r, s'⟩
  cases r with
  | ok a => intro h; exact ⟨a, s', rfl, h⟩
  | error e => intro h; obtain ⟨_, h⟩ := h; cases h

/-! ### Terms -/

mutual
  theorem eval_ext (fm : FloatModel) (cx : Ctx) (μ μ' : Nat → Val) (b : Nat)
      (hμ : ∀ i, i < b → μ' i = μ i) : ∀ t : Term, t.lt b = true → t.eval fm cx μ' = t.eval fm cx μ
    | .atom i, h => by simp [Term.lt] at h; simp [Term.eval, hμ i h]
    | .dflt, _ => rfl
    | .bid .., _ => rfl
    | .app s args n k, h => by
      simp only [Term.lt] at h
      simp only [Term.eval, evalList_ext fm cx μ μ' b hμ args h]
  theorem evalList_ext (fm : FloatModel) (cx : Ctx) (μ μ' : Nat → Val) (b : Nat)
      (hμ : ∀ i, i < b → μ' i = μ i) : ∀ ts : List Term, Term.ltList b ts = true →
      Term.evalList fm cx μ' ts = Term.evalList fm cx μ ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [Term.ltList, Bool.and_eq_true] at h
      simp only [Term.evalList, eval_ext fm cx μ μ' b hμ t h.1, evalList_ext fm cx μ μ' b hμ ts h.2]
end

mutual
  theorem lt_mono {b b' : Nat} (hb : b ≤ b') : ∀ t : Term, t.lt b = true → t.lt b' = true
    | .atom i, h => by simp [Term.lt] at h ⊢; omega
    | .dflt, _ => rfl
    | .bid .., _ => rfl
    | .app _ args _ _, h => by simp only [Term.lt] at h ⊢; exact ltList_mono hb args h
  theorem ltList_mono {b b' : Nat} (hb : b ≤ b') : ∀ ts : List Term, Term.ltList b ts = true → Term.ltList b' ts = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [Term.ltList, Bool.and_eq_true] at h ⊢
      exact ⟨lt_mono hb t h.1, ltList_mono hb ts h.2⟩
end

theorem ltList_iff (b : Nat) (ts : List Term) : Term.ltList b ts = true ↔ ∀ t ∈ ts, t.lt b = true := by
  induction ts with
  | nil => simp [Term.ltList]
  | cons t ts ih => simp [Term.ltList, ih]

theorem evalList_map (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) (m : SMap) (ν : AEnv)
    (h : ∀ a, (m a).eval fm cx μ = .ok (ν a)) (args : List Nat) :
    Term.evalList fm cx μ (args.map m) = .ok (args.map ν.get) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [Term.evalList, h a, ih, AEnv.get]; rfl

theorem eval_app_ok {fm : FloatModel} {cx : Ctx} {μ : Nat → Val} {s : Sig} {ts : List Term} {n k : Nat} {v : Val}
    (h : (Term.app s ts n k).eval fm cx μ = .ok v) :
    ∃ vs rs, Term.evalList fm cx μ ts = .ok vs ∧ pureStep fm s.toOp vs = .ok rs ∧ rs.length = n := by
  simp only [Term.eval, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i vs h1
    split at h
    · cases h
    · rename_i rs h2
      by_cases h3 : rs.length = n
      · exact ⟨vs, rs, h1, h2, h3⟩
      · simp [h3] at h

/-! ### Binding atoms -/

/-- Terms evaluate pointwise to values. -/
def EvalTo (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) (ts : List Term) (vs : List Val) : Prop :=
  ts.length = vs.length ∧ ∀ i (h1 : i < ts.length) (h2 : i < vs.length), ts[i].eval fm cx μ = .ok vs[i]

theorem evalTo_cons {fm cx μ} {t : Term} {ts : List Term} {v : Val} {vs : List Val} :
    EvalTo fm cx μ (t :: ts) (v :: vs) ↔ t.eval fm cx μ = .ok v ∧ EvalTo fm cx μ ts vs := by
  constructor
  · intro ⟨hl, h⟩
    refine ⟨h 0 (by simp) (by simp), by simpa using hl, fun i h1 h2 => ?_⟩
    have := h (i + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    exact this
  · intro ⟨h0, hl, h⟩
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simpa using h0
    | succ i => simpa using h i (by simp at h1; omega) (by simp at h2; omega)

/-- A symbolic map and a concrete environment agree everywhere. -/
def Agree (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) (m : SMap) (ν : AEnv) : Prop :=
  ∀ a, (m a).eval fm cx μ = .ok (ν a)

theorem agree_bind {fm cx μ} : ∀ {m : SMap} {ν : AEnv} {ts : List Term} {vs : List Val} (res : Nat),
    Agree fm cx μ m ν → EvalTo fm cx μ ts vs → Agree fm cx μ (bindT m res ts) (bindN ν res vs)
  | m, ν, [], [], _, h, _ => h
  | m, ν, t :: ts, v :: vs, res, h, hts => by
    obtain ⟨hv, hts⟩ := evalTo_cons.mp hts
    apply agree_bind (res + 1) _ hts
    intro x
    simp only [SMap.set, AEnv.set]
    split
    · exact hv
    · exact h x
  | _, _, [], _ :: _, _, _, hts => absurd hts.1 (by simp)
  | _, _, _ :: _, [], _, _, hts => absurd hts.1 (by simp)

theorem evalTo_map {fm cx μ} {m : SMap} {ν : AEnv} (h : Agree fm cx μ m ν) (args : List Nat) :
    EvalTo fm cx μ (args.map m) (args.map ν.get) :=
  ⟨by simp, fun i _ _ => by simp only [List.getElem_map, AEnv.get]; exact h _⟩

theorem evalList_of_evalTo {fm cx μ} : ∀ {ts : List Term} {vs : List Val}, EvalTo fm cx μ ts vs →
    Term.evalList fm cx μ ts = .ok vs
  | [], [], _ => rfl
  | t :: ts, v :: vs, h => by
    obtain ⟨hv, h⟩ := evalTo_cons.mp h
    simp [Term.evalList, hv, evalList_of_evalTo h]; rfl
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)

theorem evalTo_eq {fm cx μ} {ts : List Term} {vs vs' : List Val} (h : EvalTo fm cx μ ts vs)
    (h' : EvalTo fm cx μ ts vs') : vs = vs' := by
  have := (evalList_of_evalTo h).symm.trans (evalList_of_evalTo h')
  cases this; rfl

theorem evalTo_appTerms0 {fm cx μ} {s : Sig} {ts : List Term} {vs rs : List Val} {n : Nat}
    (h1 : Term.evalList fm cx μ ts = .ok vs) (h2 : pureStep fm s.toOp vs = .ok rs) (h3 : rs.length = n) :
    EvalTo fm cx μ (appTerms0 s ts n) rs := by
  refine ⟨by simp [appTerms0, h3], fun i hi1 hi2 => ?_⟩
  simp only [appTerms0, List.getElem_map, List.getElem_range, Term.eval, h1, h2, h3, bind, Except.bind]
  simp [pure, Except.pure, List.getElem?_eq_getElem hi2]

/-- A completed `assume` returns its operand. -/
theorem pureStep_assume {fm : FloatModel} {op : Op} (h : op.short = "assume") {v : Val} {rs : List Val}
    (hr : pureStep fm op [v] = .ok rs) : rs = [v] := by
  simp only [pureStep, h, List.getElem!_cons_zero] at hr
  revert hr
  generalize assumeStep _ v = c
  cases c with
  | error e => intro hr; cases hr
  | ok _ => intro hr; cases hr; rfl

theorem evalTo_appTerms {fm cx μ} {s : Sig} {ts : List Term} {vs rs : List Val} {n : Nat}
    (h1 : Term.evalList fm cx μ ts = .ok vs) (h2 : pureStep fm s.toOp vs = .ok rs) (h3 : rs.length = n) :
    EvalTo fm cx μ (appTerms s ts n) rs := by
  unfold appTerms
  split
  · rename_i x hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Term.evalList, bind, Except.bind] at h1
    revert h1
    cases hx : x.eval fm cx μ with
    | error e => intro h1; cases h1
    | ok v =>
      intro h1; cases h1
      rw [pureStep_assume hc.1 h2]
      exact evalTo_cons.mpr ⟨hx, ⟨rfl, fun i h _ => absurd h (by simp)⟩⟩
  · exact evalTo_appTerms0 h1 h2 h3

/-- Extend a valuation with values for the atoms `b, b+1, ...`. -/
def extend (μ : Nat → Val) (b : Nat) (vs : List Val) : Nat → Val :=
  fun i => if b ≤ i then vs.getD (i - b) (μ i) else μ i

theorem extend_lt (μ : Nat → Val) (b : Nat) (vs : List Val) : ∀ i, i < b → extend μ b vs i = μ i := by
  intro i hi; simp [extend]; omega

theorem evalTo_atoms (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) (b : Nat) (vs : List Val) :
    EvalTo fm cx (extend μ b vs) (atoms b vs.length) vs := by
  refine ⟨by simp [atoms], fun i hi1 hi2 => ?_⟩
  simp [atoms, Term.eval, extend, List.getElem?_eq_getElem hi2]
  rfl

theorem lt_bindT {b : Nat} {m : SMap} (hm : ∀ a, (m a).lt b = true) :
    ∀ {ts : List Term} (res : Nat), (∀ t ∈ ts, t.lt b = true) → ∀ a, (bindT m res ts a).lt b = true := by
  intro ts
  induction ts generalizing m with
  | nil => intro _ _; exact hm
  | cons t ts ih =>
    intro res hts
    apply @ih (m.set res t) _ (res + 1) (fun t' h' => hts t' (by simp [h']))
    intro x; simp only [SMap.set]; split
    · exact hts t (by simp)
    · exact hm x

theorem atoms_lt (b n : Nat) : ∀ t ∈ atoms b n, t.lt (b + n) = true := by
  intro t ht; simp [atoms] at ht; obtain ⟨i, hi, rfl⟩ := ht; simp [Term.lt]; omega

theorem appTerms_lt {b : Nat} {s : Sig} {ts : List Term} {n : Nat} (h : ∀ t ∈ ts, t.lt b = true) :
    ∀ t ∈ appTerms s ts n, t.lt b = true := by
  intro t ht
  have h0 : t ∈ appTerms0 s ts n → t.lt b = true := by
    intro ht; simp [appTerms0] at ht; obtain ⟨i, _, rfl⟩ := ht
    simp only [Term.lt]; exact (ltList_iff b ts).mpr h
  unfold appTerms at ht
  cases hc : (s.toOp.short == "assume" && n == 1) <;> rw [hc] at ht
  · exact h0 ht
  · match ts, h, h0, ht with
    | [x], h, _, ht => simp only [List.mem_singleton] at ht; subst ht; exact h _ (by simp)
    | [], _, h0, ht => exact h0 ht
    | _ :: _ :: _, _, h0, ht => exact h0 ht

/-! ### One step of execution -/

variable (fm : FloatModel) (cx : Ctx) (o : Oracle) (pts : List Ty)

theorem exec_pure_eq {s : Sig} {args : List Nat} {res n : Nat} {k : STree} {ν : AEnv} {rs : List Val}
    (h1 : pureStep fm s.toOp (args.map ν.get) = .ok rs) (h2 : rs.length = n) :
    exec fm cx (.pure s args res n k) ν = exec fm cx k (bindN ν res rs) := by
  simp [exec, h1, h2]

theorem exec_pure_ok {s : Sig} {args : List Nat} {res n : Nat} {k : STree} {ν : AEnv} {st : HS}
    (h : Ok (handle o (exec fm cx (.pure s args res n k) ν) st)) :
    ∃ rs, pureStep fm s.toOp (args.map ν.get) = .ok rs ∧ rs.length = n := by
  revert h
  simp only [exec]
  split
  · rename_i rs h1
    by_cases h2 : rs.length = n
    · intro _; exact ⟨rs, h1, h2⟩
    · simp only [h2, ite_false]; intro ⟨_, h⟩; cases h
  · intro ⟨_, h⟩; cases h

theorem handle_ite (c : Nat) (t e : STree) (ν : AEnv) (st : HS) :
    handle o (exec fm cx (.ite c t e) ν) st =
      match condBit (ν c).tileD with
      | .ok x => handle o (exec fm cx (if x % 2 == 1 then t else e) ν) st
      | .error err => (.error err.pure, st) := by
  simp only [exec, AEnv.get, asTile]
  show handle o (Eff.bind (liftM (pure (ν c).tileD : PM Tile)) _) st = _
  rw [show (Eff.bind (liftM (pure (ν c).tileD : PM Tile)) _ : Eff _) = (liftM (pure (ν c).tileD : PM Tile) >>= _) from rfl,
    handle_bind, handle_lift]
  simp only [pure, Except.pure]
  rw [handle_bind, handle_lift]
  cases condBit (ν c).tileD with
  | error err => rfl
  | ok x => cases hx : x % 2 == 1 <;> simp [hx]

theorem pureStep_const (s : Sig) (vs : List Val) (h : s.toOp.short = "constant") :
    pureStep fm s.toOp vs = constStep s.toOp := by
  unfold pureStep; simp only [h]

theorem constOk_sound {s : Sig} {ts : List Term} {n : Nat} (h : constOk s ts n = true) (μ : Nat → Val) :
    ∃ v, (Term.app s ts n 0).eval fm cx μ = .ok v := by
  simp only [constOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨hts, hsh⟩, hc⟩ := h
  subst hts
  revert hc
  cases hcs : constStep s.toOp with
  | error _ => intro hc; simp at hc
  | ok rs =>
    intro hc
    simp only [beq_iff_eq] at hc
    refine ⟨rs.getD 0 default, ?_⟩
    simp [Term.eval, Term.evalList, pureStep_const fm s [] hsh, hcs, hc, bind, Except.bind, pure, Except.pure]

theorem constCond_sound {t : Term} {b : Bool} (h : constCond t = some b) (μ : Nat → Val) :
    ∃ v x, t.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b := by
  match t, h with
  | .app s [] n k, h =>
    simp only [constCond] at h
    split at h
    · rename_i hsh
      simp only [beq_iff_eq] at hsh
      revert h
      cases hcs : constStep s.toOp with
      | error _ => intro h; simp at h
      | ok rs =>
        intro h
        by_cases hn : rs.length = n
        · simp only [hn, ite_true] at h
          revert h
          cases hb : condBit (rs.getD k default).tileD with
          | error _ => intro h; simp at h
          | ok x =>
            intro h; simp at h
            refine ⟨rs.getD k default, x, ?_, hb, h⟩
            simp [Term.eval, Term.evalList, pureStep_const fm s [] hsh, hcs, hn, bind, Except.bind, pure, Except.pure]
        · simp [hn] at h
    · simp at h

theorem pureStep_indep (fm fm' : FloatModel) (op : Op) (vs : List Val) (h : indepNames.contains op.short = true) :
    pureStep fm op vs = pureStep fm' op vs := by
  simp only [indepNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [pureStep, h]

mutual
  theorem eval_closed (fm fm' : FloatModel) (cx cx' : Ctx) (μ μ' : Nat → Val) :
      ∀ t : Term, t.closed = true → t.eval fm cx μ = t.eval fm' cx' μ'
    | .atom _, h => by simp [Term.closed] at h
    | .dflt, _ => rfl
    | .bid .., h => by simp [Term.closed] at h
    | .app s args n k, h => by
      simp only [Term.closed, Bool.and_eq_true] at h
      simp only [Term.eval, evalList_closed fm fm' cx cx' μ μ' args h.2]
      cases Term.evalList fm' cx' μ' args with
      | error _ => rfl
      | ok vs => simp only [bind, Except.bind, pureStep_indep fm fm' s.toOp vs h.1]
  theorem evalList_closed (fm fm' : FloatModel) (cx cx' : Ctx) (μ μ' : Nat → Val) :
      ∀ ts : List Term, Term.closedList ts = true → Term.evalList fm cx μ ts = Term.evalList fm' cx' μ' ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [Term.closedList, Bool.and_eq_true] at h
      simp only [Term.evalList, eval_closed fm fm' cx cx' μ μ' t h.1, evalList_closed fm fm' cx cx' μ μ' ts h.2]
end

/-! ### Term facts are sound -/

/-- A value satisfies a fact: a tile of that shape and element type, `numel` lanes, no poison,
integer bits within the width. -/
def Fits (v : Val) (f : List Nat × ElemTy) : Prop :=
  ∃ t, v = .tile t ∧ t.shape = f.1 ∧ t.elem = f.2 ∧ t.lanes.size = numel f.1 ∧
    ∀ i (h : i < t.lanes.size), ∃ x, t.lanes[i] = .v x ∧ ∀ w, f.2 = .int w → x < 2 ^ w

theorem fitsB_sound {v : Val} {f : List Nat × ElemTy} (h : fitsB v = some f) : Fits v f := by
  cases v with
  | tile t =>
    simp only [fitsB] at h
    by_cases hc : (decide (t.lanes.size = numel t.shape) && t.lanes.all (laneFits t.elem)) = true
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at hc
      refine ⟨t, rfl, rfl, rfl, hc.1, fun i hi => ?_⟩
      have := hc.2 i hi
      cases hl : t.lanes[i] with
      | poison => rw [hl] at this; cases this
      | v x =>
        rw [hl] at this
        refine ⟨x, rfl, fun w hw => ?_⟩
        simp only at hw
        simp only [laneFits, hw, decide_eq_true_eq] at this; exact this
    · rw [if_neg hc] at h; cases h
  | _ => simp [fitsB] at h

/-- Zipping two fitting lane arrays with a lane function that maps values to fitting values. -/
theorem zip_fits {a b : Array Lane} {n : Nat} (ha : a.size = n) (hb : b.size = n)
    (hav : ∀ i (h : i < a.size), ∃ x, a[i] = .v x) (hbv : ∀ i (h : i < b.size), ∃ x, b[i] = .v x)
    {f : Lane → Lane → Lane} {P : Nat → Prop} (hf : ∀ x y, ∃ z, f (.v x) (.v y) = .v z ∧ P z) :
    ((a.zip b).map fun p => f p.1 p.2).size = n ∧
      ∀ i (h : i < ((a.zip b).map fun p => f p.1 p.2).size), ∃ z, ((a.zip b).map fun p => f p.1 p.2)[i] = .v z ∧ P z := by
  refine ⟨by simp [Array.size_zip, ha, hb], fun i h => ?_⟩
  simp only [Array.size_map, Array.size_zip] at h
  obtain ⟨x, hx⟩ := hav i (by omega)
  obtain ⟨y, hy⟩ := hbv i (by omega)
  obtain ⟨z, hz, hp⟩ := hf x y
  refine ⟨z, ?_, hp⟩
  simp only [Array.getElem_map, Array.getElem_zip, hx, hy, hz]

theorem tileD_tile (t : Tile) : (Val.tile t).tileD = t := rfl

theorem ofInt_lt (w : Nat) (x : Int) : ofInt w x < 2 ^ w := by
  unfold ofInt
  have hp : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  have h1 := Int.emod_lt_of_pos x hp
  have h2 := Int.emod_nonneg x (by omega : (2 : Int) ^ w ≠ 0)
  have e : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  omega

theorem intBin_fit (nm : String) (w x y : Nat) : ∃ z, intBin nm "none" w x y = .v z ∧ z < 2 ^ w := by
  unfold intBin
  have h1 : ("none" == "no_signed_wrap" || "none" == "no_wrap") = false := by decide
  have h2 : ("none" == "no_unsigned_wrap" || "none" == "no_wrap") = false := by decide
  simp only [h1, h2, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl, ofInt_lt _ _⟩

theorem zip_intBin (nm : String) (w : Nat) {a b : Array Lane} {n : Nat} (ha : a.size = n) (hb : b.size = n)
    (hav : ∀ i (h : i < a.size), ∃ x, a[i] = .v x) (hbv : ∀ i (h : i < b.size), ∃ x, b[i] = .v x) :
    ((a.zip b).map fun p => lift2 (intBin nm "none" w) p.1 p.2).size = n ∧
      ∀ i (h : i < ((a.zip b).map fun p => lift2 (intBin nm "none" w) p.1 p.2).size),
        ∃ z, ((a.zip b).map fun p => lift2 (intBin nm "none" w) p.1 p.2)[i] = .v z ∧ z < 2 ^ w :=
  zip_fits ha hb hav hbv fun x y => intBin_fit nm w x y

theorem fits_lanes {v : Val} {f : List Nat × ElemTy} (h : Fits v f) :
    v.tileD.lanes.size = numel f.1 ∧ ∀ i (h : i < v.tileD.lanes.size), ∃ x, v.tileD.lanes[i] = .v x := by
  obtain ⟨t, rfl, -, -, hs, hl⟩ := h
  exact ⟨hs, fun i h => (hl i h).elim fun x hx => ⟨x, hx.1⟩⟩

theorem cmpi_fits (fm : FloatModel) (op : Op) (h : op.short = "cmpi") (va vb : Val) (a : List Nat) (ea : ElemTy)
    (hfa : Fits va (a, ea)) (hfb : Fits vb (a, ea)) (ho : (op.outs.getD 0 (.other "?")).tileD = (a, .int 1))
    (rs : List Val) (hr : pureStep fm op [va, vb] = .ok rs) : Fits (rs.getD 0 default) (a, .int 1) := by
  obtain ⟨sa, la⟩ := fits_lanes hfa
  obtain ⟨sb, lb⟩ := fits_lanes hfb
  simp only [pureStep, h, asTile, tyTile, ho, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, pure,
    Except.pure, bind, Except.bind, Except.ok.injEq] at hr
  subst hr
  obtain ⟨hs, hl⟩ := zip_fits sa sb la lb (P := fun z => z < 2 ^ 1) (f := lift2 fun x y =>
    .v (if cmpPred ((enumV op "comparison_predicate").getD "") (interp (isSigned op) va.tileD.elem.width x)
      (interp (isSigned op) va.tileD.elem.width y) then 1 else 0)) (fun x y => ⟨_, rfl, by split <;> decide⟩)
  refine ⟨_, rfl, rfl, rfl, hs, fun i hi => ?_⟩
  obtain ⟨z, hz, hp⟩ := hl i hi
  exact ⟨z, hz, fun w hw => by cases hw; exact hp⟩

theorem arith_fits (fm : FloatModel) (op : Op) (h : ["addi", "subi", "muli", "andi", "ori", "xori"].contains op.short = true)
    (hf : (enumV op "overflow").getD "none" = "none") (va vb : Val) (a : List Nat) (w : Nat)
    (hfa : Fits va (a, .int w)) (hfb : Fits vb (a, .int w))
    (rs : List Val) (hr : pureStep fm op [va, vb] = .ok rs) : Fits (rs.getD 0 default) (a, .int w) := by
  obtain ⟨ta, rfl, ha1, ha2, sa, la⟩ := hfa
  obtain ⟨sb, lb⟩ := fits_lanes hfb
  simp only at ha1 ha2 sa sb
  have key : ∀ nm, op.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
      Fits (rs.getD 0 default) (a, .int w) := by
    intro nm hn hm
    have hlanes : ∀ i (h : i < ta.lanes.size), ∃ x, ta.lanes[i] = .v x := fun i h => (la i h).elim fun x hx => ⟨x, hx.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [pureStep, hn, asTile, hf, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile,
        strict_none, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      have zf := zip_intBin op.short ta.elem.width sa sb hlanes lb
      rw [hn] at zf
      refine ⟨_, rfl, ha1, ha2, zf.1, fun i hi => ?_⟩
      obtain ⟨z, hz, hp⟩ := zf.2 i hi
      exact ⟨z, hz, fun w' hw => by cases hw; rw [ha2] at hp; exact hp⟩
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h <;> exact key _ h (by simp)

theorem exti_fits (fm : FloatModel) (op : Op) (h : op.short = "exti") (va : Val) (a : List Nat) (ea eo : ElemTy)
    (hfa : Fits va (a, ea)) (ho : (op.outs.getD 0 (.other "?")).tileD = (a, eo))
    (rs : List Val) (hr : pureStep fm op [va] = .ok rs) : Fits (rs.getD 0 default) (a, eo) := by
  obtain ⟨sa, la⟩ := fits_lanes hfa
  simp only at sa
  simp only [pureStep, h, asTile, tyTile, ho, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
    Except.ok.injEq] at hr
  subst hr
  refine ⟨_, rfl, rfl, rfl, by simp [sa], fun i hi => ?_⟩
  have hi' : i < va.tileD.lanes.size := by simpa using hi
  obtain ⟨x, hx⟩ := la i hi'
  dsimp only
  refine ⟨ofInt eo.width (interp (isSigned op) va.tileD.elem.width x), by simp only [Array.getElem_map, hx], fun w hw => ?_⟩
  subst hw; exact ofInt_lt _ _

theorem select_fits (fm : FloatModel) (op : Op) (h : op.short = "select") (vc vx vy : Val) (fc : List Nat × ElemTy)
    (a : List Nat) (e : ElemTy) (hfc : Fits vc fc) (hfx : Fits vx (a, e)) (hfy : Fits vy (a, e))
    (rs : List Val) (hr : pureStep fm op [vc, vx, vy] = .ok rs) : Fits (rs.getD 0 default) (a, e) := by
  obtain ⟨sc, lc⟩ := fits_lanes hfc
  obtain ⟨tx, rfl, hx1, hx2, sx, lx⟩ := hfx
  obtain ⟨ty, rfl, hy1, hy2, sy, ly⟩ := hfy
  simp only at hx1 hx2 sx hy1 hy2 sy
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile] at hr
  split at hr
  · rename_i hsz
    obtain ⟨c0, hc0⟩ := lc 0 (by omega)
    rw [getElem!_pos _ 0 (by omega), hc0] at hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    simp only [List.getD_cons_zero]
    split
    · exact ⟨tx, rfl, hx1, hx2, sx, lx⟩
    · exact ⟨ty, rfl, hy1, hy2, sy, ly⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    refine ⟨_, rfl, hx1, hx2, by simp [sx], fun i hi0 => ?_⟩
    have hi : i < tx.lanes.size := by simpa using hi0
    dsimp only
    simp only [Array.getElem_map, Array.getElem_range]
    have hcv : ∃ cv, vc.tileD.lanes[i]! = .v cv := by
      by_cases hci : i < vc.tileD.lanes.size
      · obtain ⟨cv, hcv⟩ := lc i hci; exact ⟨cv, by rw [getElem!_pos _ i hci, hcv]⟩
      · exact ⟨0, by rw [getElem!_neg _ i hci]; rfl⟩
    obtain ⟨cv, hcv⟩ := hcv
    rw [hcv]
    simp only
    split
    · obtain ⟨z, hz, hb⟩ := lx i hi
      exact ⟨z, by rw [getElem!_pos _ i hi, hz], hb⟩
    · have hiy : i < ty.lanes.size := by omega
      obtain ⟨z, hz, hb⟩ := ly i hiy
      exact ⟨z, by rw [getElem!_pos _ i hiy, hz], hb⟩

theorem len1 {l : List α} (h : l.length = 1) : ∃ a, l = [a] := List.length_eq_one_iff.mp h
theorem len2 {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with | [a, b], _ => exact ⟨a, b, rfl⟩
theorem len3 {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem reshape_fits (fm : FloatModel) (op : Op) (h : op.short = "reshape") (va : Val) (fa : List Nat × ElemTy)
    (hfa : Fits va fa) (o : List Nat × ElemTy) (ho : (op.outs.getD 0 (.other "?")).tileD = o)
    (hn : numel o.1 = numel fa.1) (he : o.2 = fa.2) (rs : List Val) (hr : pureStep fm op [va] = .ok rs) :
    Fits (rs.getD 0 default) o := by
  obtain ⟨t, rfl, -, hte, hs, hl⟩ := hfa
  simp only [pureStep, h, asTile, tyTile, ho, List.getElem!_cons_zero, tileD_tile, pure, Except.pure, bind,
    Except.bind, Except.ok.injEq] at hr
  subst hr
  refine ⟨_, rfl, rfl, rfl, by simp [hs, hn], fun i hi => ?_⟩
  obtain ⟨x, hx, hb⟩ := hl i hi
  exact ⟨x, hx, fun w hw => hb w (by rw [← he]; exact hw)⟩

theorem broadcast_fits (fm : FloatModel) (op : Op) (h : op.short = "broadcast") (va : Val) (fa : List Nat × ElemTy)
    (hfa : Fits va fa) (o : List Nat × ElemTy) (ho : (op.outs.getD 0 (.other "?")).tileD = o)
    (he : o.2 = fa.2) (rs : List Val) (hr : pureStep fm op [va] = .ok rs) :
    Fits (rs.getD 0 default) o := by
  obtain ⟨t, rfl, -, hte, hs, hl⟩ := hfa
  simp only [pureStep, h, asTile, tyTile, ho, List.getElem!_cons_zero, tileD_tile, pure, Except.pure, bind,
    Except.bind, Except.ok.injEq] at hr
  subst hr
  refine ⟨_, rfl, rfl, rfl, by simp [mkTile], fun i hi => ?_⟩
  simp only [mkTile, Array.getElem_map, Array.getElem_range]
  generalize flatten t.shape _ = j
  by_cases hj : j < t.lanes.size
  · obtain ⟨x, hx, hb⟩ := hl j hj
    exact ⟨x, by rw [getElem!_pos _ j hj, hx], fun w hw => hb w (by rw [← he]; exact hw)⟩
  · exact ⟨0, by rw [getElem!_neg _ j hj]; rfl, fun w _ => Nat.two_pow_pos w⟩

theorem minmax_fits (fm : FloatModel) (op : Op) (h : op.short = "mini" ∨ op.short = "maxi") (va vb : Val)
    (fa : List Nat × ElemTy) (hfa : Fits va fa) (hfb : Fits vb fa) (rs : List Val) (hr : pureStep fm op [va, vb] = .ok rs) :
    Fits (rs.getD 0 default) fa := by
  obtain ⟨ta, rfl, hs1, he1, sa, la⟩ := hfa
  obtain ⟨tb, rfl, -, -, sb, lb⟩ := hfb
  have key : ∀ i (hi : i < ((ta.lanes.zip tb.lanes).map fun p => lift2 (fun x y =>
      Lane.v (if (op.short == "mini") == (interp (isSigned op) ta.elem.width x ≤ interp (isSigned op) ta.elem.width y)
        then x else y)) p.1 p.2).size),
      ∃ z, ((ta.lanes.zip tb.lanes).map fun p => lift2 (fun x y =>
        Lane.v (if (op.short == "mini") == (interp (isSigned op) ta.elem.width x ≤ interp (isSigned op) ta.elem.width y)
          then x else y)) p.1 p.2)[i] = .v z ∧ ∀ w, fa.2 = .int w → z < 2 ^ w := by
    intro i hi
    simp only [Array.size_map, Array.size_zip] at hi
    obtain ⟨x, hx, hbx⟩ := la i (by omega)
    obtain ⟨y, hy, hby⟩ := lb i (by omega)
    refine ⟨if (op.short == "mini") == decide (interp (isSigned op) ta.elem.width x ≤ interp (isSigned op) ta.elem.width y)
      then x else y, by simp only [Array.getElem_map, Array.getElem_zip, hx, hy, lift2], fun w hw => ?_⟩
    split
    · exact hbx w hw
    · exact hby w hw
  rcases h with h | h <;>
  · simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile, pure,
      Except.pure, bind, Except.bind, Except.ok.injEq] at hr
    subst hr
    refine ⟨_, rfl, hs1, he1, by simp [zipLanes, Array.size_zip, sa, sb], fun i hi => ?_⟩
    have := key i (by simpa [zipLanes] using hi)
    simpa [zipLanes, h] using this

theorem trunci_fits (fm : FloatModel) (op : Op) (h : op.short = "trunci") (hf : (enumV op "overflow").getD "none" = "none")
    (va : Val) (fa : List Nat × ElemTy) (hfa : Fits va fa) (o : List Nat × ElemTy)
    (ho : (op.outs.getD 0 (.other "?")).tileD = o) (hn : numel o.1 = numel fa.1) (hi : isIntE o.2 = true)
    (rs : List Val) (hr : pureStep fm op [va] = .ok rs) : Fits (rs.getD 0 default) o := by
  obtain ⟨t, rfl, -, hte, hs, hl⟩ := hfa
  obtain ⟨w, hw⟩ : ∃ w, o.2 = .int w := by revert hi; cases o.2 <;> simp [isIntE]
  have hlanes : ∀ i (h : i < t.lanes.size), ∃ x, t.lanes[i] = .v x := fun i h => (hl i h).elim fun x hx => ⟨x, hx.1⟩
  simp only [pureStep, h, asTile, tyTile, ho, hf, List.getElem!_cons_zero, tileD_tile, pure_bind,
    strict_none, Bool.false_eq_true, ↓reduceIte] at hr
  simp only [pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  refine ⟨_, rfl, rfl, rfl, by simp [hs, hn], fun i hi => ?_⟩
  simp only [Array.size_map] at hi
  obtain ⟨x, hx⟩ := hlanes i hi
  refine ⟨mask o.2.width x, by simp only [Array.getElem_map, hx, truncLane_none], fun w' hw' => ?_⟩
  rw [hw'] at hw ⊢; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Operand facts hold of operand values. -/
def FitsL (fs : List (Option (List Nat × ElemTy))) (vs : List Val) : Prop :=
  fs.length = vs.length ∧ ∀ (i : Nat) (g : List Nat × ElemTy), fs[i]? = some (some g) → Fits vs[i]! g

theorem fact1_some {fs : List (Option (List Nat × ElemTy))} {a} (h : fact1 fs = some a) : fs = [some a] := by
  unfold fact1 at h; split at h <;> simp_all

theorem fact2_some {fs : List (Option (List Nat × ElemTy))} {a b} (h : fact2 fs = some (a, b)) : fs = [some a, some b] := by
  unfold fact2 at h; split at h <;> simp_all

theorem factSel_some {fs : List (Option (List Nat × ElemTy))} {a b} (h : factSel fs = some (a, b)) :
    ∃ c, fs = [some c, some a, some b] := by
  unfold factSel at h; split at h <;> simp_all

theorem opFact_sound (fm : FloatModel) (s : Sig) (fs : List (Option (List Nat × ElemTy))) (n k : Nat)
    (f : List Nat × ElemTy) (hs : opFact s fs n k = some f) (vs : List Val) (hv : FitsL fs vs)
    (rs : List Val) (hr : pureStep fm s.toOp vs = .ok rs) : Fits (rs.getD k default) f := by
  unfold opFact at hs
  by_cases hnk : n = 1 ∧ k = 0
  · rw [if_pos hnk] at hs
    obtain ⟨-, rfl⟩ := hnk
    have ho : (s.toOp.outs.getD 0 (.other "?")).tileD = (s.outs.getD 0 (.other "?")).tileD := rfl
    simp only at hs
    by_cases h1 : s.toOp.short = "cmpi"
    · rw [if_pos h1] at hs
      cases h2 : fact2 fs with
      | none => rw [h2] at hs; cases hs
      | some p =>
        obtain ⟨fa, fb⟩ := p
        rw [h2] at hs
        simp only at hs
        by_cases hc : fa = fb ∧ (s.outs.getD 0 (.other "?")).tileD = (fa.1, .int 1)
        · rw [if_pos hc] at hs; cases hs
          obtain ⟨hab, hc2⟩ := hc
          cases hab
          have e := fact2_some h2; subst e
          obtain ⟨va, vb, rfl⟩ := len2 hv.1.symm
          have fa' := hv.2 0 fa rfl
          have fb' := hv.2 1 fa rfl
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at fa' fb'
          rw [hc2]
          exact cmpi_fits fm s.toOp h1 va vb fa.1 fa.2 fa' fb' (by rw [ho, hc2]) rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "exti"
    · rw [if_pos h1] at hs
      cases h2 : fact1 fs with
      | none => rw [h2] at hs; cases hs
      | some fa =>
        rw [h2] at hs
        simp only at hs
        by_cases hc : isIntE fa.2 = true ∧ (s.outs.getD 0 (.other "?")).tileD.1 = fa.1 ∧
            isIntE (s.outs.getD 0 (.other "?")).tileD.2 = true
        · rw [if_pos hc] at hs; cases hs
          have e := fact1_some h2; subst e
          obtain ⟨va, rfl⟩ := len1 hv.1.symm
          have fa' := hv.2 0 fa rfl
          simp only [List.getElem!_cons_zero] at fa'
          have e2 : (s.outs.getD 0 (.other "?")).tileD = (fa.1, (s.outs.getD 0 (.other "?")).tileD.2) :=
            Prod.ext hc.2.1 rfl
          rw [e2]
          exact exti_fits fm s.toOp h1 va fa.1 fa.2 _ fa' (by rw [ho]; exact e2) rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "trunci" ∧ (enumV s.toOp "overflow").getD "none" = "none"
    · rw [if_pos h1] at hs
      cases h2 : fact1 fs with
      | none => rw [h2] at hs; cases hs
      | some fa =>
        rw [h2] at hs
        simp only at hs
        by_cases hc : isIntE fa.2 = true ∧ numel (s.outs.getD 0 (.other "?")).tileD.1 = numel fa.1 ∧
            isIntE (s.outs.getD 0 (.other "?")).tileD.2 = true
        · rw [if_pos hc] at hs; cases hs
          have e := fact1_some h2; subst e
          obtain ⟨va, rfl⟩ := len1 hv.1.symm
          have fa' := hv.2 0 fa rfl
          simp only [List.getElem!_cons_zero] at fa'
          exact trunci_fits fm s.toOp h1.1 h1.2 va fa fa' _ ho hc.2.1 hc.2.2 rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "reshape"
    · rw [if_pos h1] at hs
      cases h2 : fact1 fs with
      | none => rw [h2] at hs; cases hs
      | some fa =>
        rw [h2] at hs
        simp only at hs
        by_cases hc : numel (s.outs.getD 0 (.other "?")).tileD.1 = numel fa.1 ∧ (s.outs.getD 0 (.other "?")).tileD.2 = fa.2
        · rw [if_pos hc] at hs; cases hs
          have e := fact1_some h2; subst e
          obtain ⟨va, rfl⟩ := len1 hv.1.symm
          have fa' := hv.2 0 fa rfl
          simp only [List.getElem!_cons_zero] at fa'
          exact reshape_fits fm s.toOp h1 va fa fa' _ ho hc.1 hc.2 rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "broadcast"
    · rw [if_pos h1] at hs
      cases h2 : fact1 fs with
      | none => rw [h2] at hs; cases hs
      | some fa =>
        rw [h2] at hs
        simp only at hs
        by_cases hc : (s.outs.getD 0 (.other "?")).tileD.2 = fa.2
        · rw [if_pos hc] at hs; cases hs
          have e := fact1_some h2; subst e
          obtain ⟨va, rfl⟩ := len1 hv.1.symm
          have fa' := hv.2 0 fa rfl
          simp only [List.getElem!_cons_zero] at fa'
          exact broadcast_fits fm s.toOp h1 va fa fa' _ ho hc rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "mini" ∨ s.toOp.short = "maxi"
    · rw [if_pos h1] at hs
      cases h2 : fact2 fs with
      | none => rw [h2] at hs; cases hs
      | some p =>
        obtain ⟨fa, fb⟩ := p
        rw [h2] at hs
        simp only at hs
        by_cases hc : fa = fb ∧ isIntE fa.2 = true
        · rw [if_pos hc] at hs; simp only [Option.some.injEq] at hs; subst hs
          obtain ⟨hab, -⟩ := hc
          cases hab
          have e := fact2_some h2; subst e
          obtain ⟨va, vb, rfl⟩ := len2 hv.1.symm
          have fa' := hv.2 0 fa rfl
          have fb' := hv.2 1 fa rfl
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at fa' fb'
          exact minmax_fits fm s.toOp h1 va vb fa fa' fb' rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : s.toOp.short = "select"
    · rw [if_pos h1] at hs
      cases h2 : factSel fs with
      | none => rw [h2] at hs; cases hs
      | some p =>
        obtain ⟨fx, fy⟩ := p
        rw [h2] at hs
        simp only at hs
        by_cases hc : fx = fy
        · rw [if_pos hc] at hs; simp only [Option.some.injEq] at hs; subst hs; cases hc
          obtain ⟨fc, e⟩ := factSel_some h2; subst e
          obtain ⟨vc, vx, vy, rfl⟩ := len3 hv.1.symm
          have fc' := hv.2 0 fc rfl
          have fx' := hv.2 1 fx rfl
          have fy' := hv.2 2 fx rfl
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at fc' fx' fy'
          exact select_fits fm s.toOp h1 vc vx vy fc fx.1 fx.2 fc' fx' fy' rs hr
        · rw [if_neg hc] at hs; cases hs
    rw [if_neg h1] at hs
    by_cases h1 : ["addi", "subi", "muli", "andi", "ori", "xori"].contains s.toOp.short = true ∧
        (enumV s.toOp "overflow").getD "none" = "none"
    · rw [if_pos h1] at hs
      cases h2 : fact2 fs with
      | none => rw [h2] at hs; cases hs
      | some p =>
        obtain ⟨fa, fb⟩ := p
        rw [h2] at hs
        simp only at hs
        by_cases hc : fa = fb ∧ isIntE fa.2 = true
        · rw [if_pos hc] at hs; simp only [Option.some.injEq] at hs; subst hs
          obtain ⟨hab, hi⟩ := hc
          cases hab
          have e := fact2_some h2; subst e
          obtain ⟨va, vb, rfl⟩ := len2 hv.1.symm
          have fa' := hv.2 0 fa rfl
          have fb' := hv.2 1 fa rfl
          simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at fa' fb'
          obtain ⟨sh, e⟩ := fa
          obtain ⟨w, rfl⟩ : ∃ w, e = .int w := by cases e <;> simp_all [isIntE]
          exact arith_fits fm s.toOp h1.1 h1.2 va vb sh w fa' fb' rs hr
        · rw [if_neg hc] at hs; cases hs
    · rw [if_neg h1] at hs; cases hs
  · rw [if_neg hnk] at hs; cases hs

theorem closedOk_sound {t : Term} (h : closedOk t = true) (μ : Nat → Val) : ∃ v, t.eval fm cx μ = .ok v := by
  simp only [closedOk, Bool.and_eq_true] at h
  obtain ⟨hc, he⟩ := h
  rw [eval_closed fm execModel cx ⟨0, 1⟩ μ (fun _ => default) t hc]
  revert he
  cases t.eval execModel ⟨0, 1⟩ (fun _ => default) with
  | ok v => intro _; exact ⟨v, rfl⟩
  | error _ => intro he; cases he

theorem pureStep_infallible (fm : FloatModel) (op : Op) (vs : List Val) (h : infNames.contains op.short = true) :
    ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
  simp only [infNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [pureStep, h, asTile, tyTile] <;>
    first
    | (refine ⟨_, rfl, ?_⟩; rfl)
    | (simp only [pure_bind]
       split
       · split <;> exact ⟨_, rfl, rfl⟩
       · exact ⟨_, rfl, rfl⟩)


/-- Float arithmetic always completes with one result, for every float model. -/
theorem float_infallible (fm : FloatModel) (op : Op) (vs : List Val) (h : floatOpNames.contains op.short = true) :
    ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
  simp only [floatOpNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact ⟨_, by simp only [pureStep, h]; rfl, rfl⟩

/-- A completed `make_tensor_view` returns one tensor view. -/
theorem pureStep_mtv_tview {op : Op} {vs rs : List Val} (h : op.short = "make_tensor_view")
    (hr : pureStep fm op vs = .ok rs) : ∃ tv, rs = [.tview tv] := by
  unfold pureStep at hr
  simp only [h, bind, Except.bind, pure, Except.pure] at hr
  repeat' split at hr
  all_goals first
    | (cases hr; done)
    | (simp only [Except.ok.injEq] at hr; exact ⟨_, hr.symm⟩)
    | (simp at hr; done)

/-- A plain partition view of a tensor view completes. -/
theorem pureStep_mpv_ok {op : Op} {tv : TensorView} (h : op.short = "make_partition_view")
    (hs : mpvStatic op = true) : ∃ rs, pureStep fm op [.tview tv] = .ok rs ∧ rs.length = 1 := by
  unfold mpvStatic at hs
  split at hs
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    unfold pureStep
    simp [h, hp, h1, h2, h3, pure, Except.pure]
  · cases hs

theorem intBin_none (n : String) (w a b : Nat) : intBin n "none" w a b ≠ .poison := by
  unfold intBin; simp

theorem lanes_noPoison {n : String} {w : Nat} {a b : Tile} (ha : (a.lanes.any Lane.isPoison) = false)
    (hb : (b.lanes.any Lane.isPoison) = false) :
    (zipLanes a b (lift2 (intBin n "none" w))).any Lane.isPoison = false := by
  have ha' : ∀ i (h : i < a.lanes.size), a.lanes[i].isPoison = false := by
    intro i h; cases hx : a.lanes[i].isPoison
    · rfl
    · have : a.lanes.any Lane.isPoison = true := Array.any_eq_true.mpr ⟨i, h, hx⟩
      rw [ha] at this; cases this
  have hb' : ∀ i (h : i < b.lanes.size), b.lanes[i].isPoison = false := by
    intro i h; cases hx : b.lanes[i].isPoison
    · rfl
    · have : b.lanes.any Lane.isPoison = true := Array.any_eq_true.mpr ⟨i, h, hx⟩
      rw [hb] at this; cases this
  cases hr : (zipLanes a b (lift2 (intBin n "none" w))).any Lane.isPoison
  · rfl
  · exfalso
    obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp hr
    unfold zipLanes at hi hp
    simp only [Array.size_map, Array.size_zip] at hi
    simp only [Array.getElem_map, Array.getElem_zip] at hp
    have h1 := ha' i (by omega)
    have h2 := hb' i (by omega)
    revert hp h1 h2
    cases a.lanes[i] <;> cases b.lanes[i] <;> simp [lift2, Lane.isPoison]
    rename_i x y
    cases hh : intBin n "none" w x y
    · rfl
    · exact absurd hh (intBin_none n w x y)

theorem arith_infallible (fm : FloatModel) (op : Op) (vs : List Val)
    (h : arithNames.contains op.short = true)
    (hf : (enumV op "overflow").getD "none" = "none") :
    ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
  have key : ∀ nm, op.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
      ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
    intro nm hn hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [pureStep, hn, asTile, hf, pure_bind, strict_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
  simp only [arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h <;> exact key _ h (by simp)

/-- Flagged integer arithmetic cannot fail when overflow gives poison (MD-2). -/
theorem arith_infallible_lax (fm : FloatModel) (op : Op) (vs : List Val)
    (h : arithNames.contains op.short = true) (hs : fm.strictUB = false) :
    ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
  have key : ∀ nm, op.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
      ∃ rs, pureStep fm op vs = .ok rs ∧ rs.length = 1 := by
    intro nm hn hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [pureStep, hn, asTile, hs, pure_bind, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, rfl⟩
  simp only [arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h <;> exact key _ h (by simp)

theorem loopIter_congr (bP bQ : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i cs st, Ok (handle o (bP i cs) st) → handle o (bQ i cs) st = handle o (bP i cs) st) :
    ∀ N iv cs st, Ok (handle o (loopIter bP stp hi maxv N iv cs) st) →
      handle o (loopIter bQ stp hi maxv N iv cs) st = handle o (loopIter bP stp hi maxv N iv cs) st := by
  intro N
  induction N with
  | zero => intro _ _ _ _; rfl
  | succ N ih =>
    intro iv cs st hok
    simp only [loopIter] at hok ⊢
    split
    · rfl
    · rename_i hlt
      simp only [hlt, ite_false] at hok
      show handle o ((bQ iv cs) >>= _) st = handle o ((bP iv cs) >>= _) st
      change Ok (handle o ((bP iv cs) >>= _) st) at hok
      obtain ⟨⟨c, vs⟩, st', h1, h2⟩ := ok_bind hok
      rw [handle_bind, handle_bind, hb iv cs st ⟨_, by rw [h1]⟩, h1]
      simp only at h2 ⊢
      cases c with
      | cont =>
        by_cases hw : iv + stp > maxv
        · simp only [hw, ite_true]
          rw [handle_bind, handle_bind, handle_lift]; rfl
        · simp only [hw, ite_false] at h2 ⊢
          exact ih _ _ _ h2
      | _ => rfl

/-! ### The comparison invariant -/

theorem eval_app_eq {fm cx μ} {s : Sig} {ts : List Term} {vs rs : List Val} {n k : Nat}
    (h1 : Term.evalList fm cx μ ts = .ok vs) (h2 : pureStep fm s.toOp vs = .ok rs) (h3 : rs.length = n) :
    (Term.app s ts n k).eval fm cx μ = .ok (rs.getD k default) := by
  simp [Term.eval, h1, h2, h3, bind, Except.bind, pure, Except.pure]

theorem map_lt {b : Nat} {m : SMap} (h : ∀ a, (m a).lt b = true) (args : List Nat) :
    ∀ t ∈ args.map m, t.lt b = true := by
  intro t ht; simp at ht; obtain ⟨a, _, rfl⟩ := ht; exact h a

theorem evalTo_bid (g : Bool) (μ : Nat → Val) :
    EvalTo fm cx μ ((List.range 3).map (.bid g)) (bidVals cx g) := by
  refine ⟨by cases g <;> simp [bidVals], fun i h1 h2 => ?_⟩
  simp [Term.eval, List.getElem?_eq_getElem h2]; rfl

theorem bid_lt (b : Nat) (g : Bool) : ∀ t ∈ (List.range 3).map (Term.bid g), t.lt b = true := by
  intro t ht; simp at ht; obtain ⟨_, _, rfl⟩ := ht; rfl

theorem bindN_apply : ∀ (vs : List Val) (ν : AEnv) (res a : Nat),
    bindN ν res vs a = if res ≤ a ∧ a < res + vs.length then vs.getD (a - res) default else ν a
  | [], ν, res, a => by simp [bindN]; omega
  | v :: vs, ν, res, a => by
    simp only [bindN]
    rw [bindN_apply vs]
    simp only [AEnv.set, List.length_cons]
    by_cases h1 : res + 1 ≤ a ∧ a < res + 1 + vs.length
    · rw [if_pos h1, if_pos (by omega)]
      have : a - res = (a - (res + 1)) + 1 := by omega
      rw [this]; rfl
    · rw [if_neg h1]
      by_cases h2 : a = res
      · subst h2; simp
      · rw [if_neg h2, if_neg (by omega)]

/-- Entry parameters hold values of their declared scalar types. -/
def PF (pts : List Ty) (μ : Nat → Val) : Prop :=
  ∀ a e, a < pts.length → pts[a]! = .tile [] e → Fits (μ a) ([], e)

mutual
  theorem termFact_sound (pts : List Ty) (μ : Nat → Val) (hp : PF pts μ) :
      ∀ (t : Term) (f : List Nat × ElemTy) (v : Val), termFact pts t = some f → t.eval fm cx μ = .ok v → Fits v f
    | .atom a, f, v, hf, hv => by
      simp only [termFact] at hf
      split at hf
      · rename_i ha
        split at hf
        · rename_i e he
          simp only [Option.some.injEq] at hf; subst hf
          simp only [Term.eval, pure, Except.pure, Except.ok.injEq] at hv; subst hv
          exact hp a e ha he
        · cases hf
      · cases hf
    | .dflt, f, v, hf, _ => by simp [termFact] at hf
    | .bid .., f, v, hf, _ => by simp [termFact] at hf
    | .app s args n k, f, v, hf, hv => by
      simp only [termFact] at hf
      split at hf
      · rename_i hc
        rw [eval_closed fm execModel cx ⟨0, 1⟩ μ (fun _ => default) _ hc] at hv
        rw [hv] at hf
        exact fitsB_sound hf
      · obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
        have hv' := eval_app_eq (k := k) h1 h2 h3
        rw [hv] at hv'; cases hv'
        exact opFact_sound fm s _ n k f hf vs (termFactList_sound pts μ hp args vs h1) rs h2
  theorem termFactList_sound (pts : List Ty) (μ : Nat → Val) (hp : PF pts μ) :
      ∀ (ts : List Term) (vs : List Val), Term.evalList fm cx μ ts = .ok vs → FitsL (termFactList pts ts) vs
    | [], vs, h => by
      simp only [Term.evalList, pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨rfl, fun i g hg => by simp [termFactList] at hg⟩
    | t :: ts, vs, h => by
      simp only [Term.evalList, bind, Except.bind] at h
      cases ht : t.eval fm cx μ with
      | error e => rw [ht] at h; cases h
      | ok v =>
        rw [ht] at h
        cases hts : Term.evalList fm cx μ ts with
        | error e => rw [hts] at h; cases h
        | ok vs' =>
          rw [hts] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have ih := termFactList_sound pts μ hp ts vs' hts
          refine ⟨by simp [termFactList, ih.1], fun i g hg => ?_⟩
          match i with
          | 0 =>
            simp only [termFactList, List.getElem?_cons_zero, Option.some.injEq] at hg
            exact termFact_sound pts μ hp t g v hg ht
          | i + 1 =>
            simp only [termFactList, List.getElem?_cons_succ] at hg
            simpa using ih.2 i g hg
end

theorem scalarTile_fits (e : ElemTy) (x : Nat) (hx : ∀ w, e = .int w → x < 2 ^ w) : Fits (scalarTile e x) ([], e) :=
  ⟨_, rfl, rfl, rfl, rfl, fun i h => by
    have : i = 0 := by simp at h; omega
    subst this; exact ⟨x, rfl, hx⟩⟩

theorem mask_lt (w x : Nat) : mask w x < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- The entry parameters' values fit their declared scalar types. -/
theorem paramVals_fit (K : Kernel) (L : Launch) : PF K.params (bindN (fun _ => default) 0 (paramVals K L)) := by
  intro a e ha he
  rw [bindN_apply]
  have hl : (paramVals K L).length = K.params.length := by simp [paramVals]
  rw [if_pos (by omega)]
  simp only [Nat.sub_zero]
  have he' : K.params[a] = .tile [] e := by rw [← getElem!_pos K.params a ha]; exact he
  simp only [paramVals, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem ha, he',
    Option.map_some, Option.getD_some]
  cases L.args[a]?.getD (.int 0) with
  | ptr i off =>
    apply scalarTile_fits
    intro w hw; subst hw; exact mask_lt _ _
  | int b =>
    apply scalarTile_fits
    intro w hw; subst hw; exact mask_lt _ _

theorem pf_ext {pts : List Ty} {μ : Nat → Val} {nx : Nat} (h : PF pts μ) (hl : pts.length ≤ nx) (vs : List Val) :
    PF pts (extend μ nx vs) := by
  intro a e ha he
  rw [extend_lt μ nx vs a (by omega)]
  exact h a e ha he

structure Inv (μ : Nat → Val) (nx : Nat) (P : Side) (νP : AEnv) (Q : Side) (νQ : AEnv)
    (pc : List (Term × Bool)) (D : List Term) : Prop where
  aP : Agree fm cx μ P.map νP
  aQ : Agree fm cx μ Q.map νQ
  lP : ∀ a, (P.map a).lt nx = true
  lQ : ∀ a, (Q.map a).lt nx = true
  hpc : ∀ p ∈ pc, p.1.lt nx = true ∧
    ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2
  hD : ∀ t ∈ D, t.lt nx = true ∧ ∃ v, t.eval fm cx μ = .ok v
  hp : PF pts μ
  hpl : pts.length ≤ nx

/-- What `cmp` establishes: whenever `P` completes, `Q` behaves identically. -/
def Sound (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term) : Prop :=
  ∀ μ νP νQ, Inv fm cx pts μ nx P νP Q νQ pc D → ∀ st, Ok (handle o (exec fm cx P.tree νP) st) →
    handle o (exec fm cx Q.tree νQ) st = handle o (exec fm cx P.tree νP) st

theorem agree_extend {μ : Nat → Val} {nx : Nat} {m : SMap} {ν : AEnv} (vs : List Val)
    (h : Agree fm cx μ m ν) (hl : ∀ a, (m a).lt nx = true) : Agree fm cx (extend μ nx vs) m ν := by
  intro a; rw [eval_ext fm cx μ (extend μ nx vs) nx (extend_lt μ nx vs) _ (hl a)]; exact h a

/-- Moving to fresh shared atoms keeps the path facts. -/
theorem inv_facts_extend {μ : Nat → Val} {nx k : Nat} {pc : List (Term × Bool)} {D : List Term} (vs : List Val)
    (hpc : ∀ p ∈ pc, p.1.lt nx = true ∧
      ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    (hD : ∀ t ∈ D, t.lt nx = true ∧ ∃ v, t.eval fm cx μ = .ok v) :
    (∀ p ∈ pc, p.1.lt (nx + k) = true ∧
      ∃ v x, p.1.eval fm cx (extend μ nx vs) = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) ∧
    (∀ t ∈ D, t.lt (nx + k) = true ∧ ∃ v, t.eval fm cx (extend μ nx vs) = .ok v) := by
  constructor
  · intro p hp
    obtain ⟨hl, rest⟩ := hpc p hp
    refine ⟨lt_mono (by omega) _ hl, ?_⟩
    rw [eval_ext fm cx μ (extend μ nx vs) nx (extend_lt μ nx vs) _ hl]; exact rest
  · intro t ht
    obtain ⟨hl, rest⟩ := hD t ht
    refine ⟨lt_mono (by omega) _ hl, ?_⟩
    rw [eval_ext fm cx μ (extend μ nx vs) nx (extend_lt μ nx vs) _ hl]; exact rest

theorem agree_eval {μ : Nat → Val} {m : SMap} {ν : AEnv} (h : Agree fm cx μ m ν) {a : Nat} {v : Val}
    (hv : (m a).eval fm cx μ = .ok v) : ν a = v := by
  rw [h a] at hv; cases hv; rfl

/-- The `viewOk` rule: the partition view's operand is a tensor view, so the step completes. -/
theorem viewOk_step {μ : Nat → Val} {m : SMap} {ν : AEnv} (hA : Agree fm cx μ m ν) {s : Sig} {args : List Nat}
    {n : Nat} (h : viewOk s (args.map m) n = true) :
    n = 1 ∧ ∃ rs, pureStep fm s.toOp (args.map ν.get) = .ok rs ∧ rs.length = 1 := by
  unfold viewOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hsh, hn1⟩, hst⟩, hts⟩ := h
  refine ⟨hn1, ?_⟩
  match args, hts with
  | [a], hts =>
    simp only [List.map_cons, List.map_nil] at hts
    split at hts
    · rename_i s2 a2 hma
      simp only [beq_iff_eq] at hts
      simp only [List.cons.injEq, and_true] at hma
      have he := hA a
      rw [hma] at he
      obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok he
      obtain ⟨tv, rfl⟩ := pureStep_mtv_tview fm hts h2
      rw [eval_app_eq h1 h2 h3] at he
      have hv : ν a = .tview tv := by simp only [List.getD_cons_zero, Except.ok.injEq] at he; exact he.symm
      simp only [List.map_cons, List.map_nil, AEnv.get, hv]
      exact pureStep_mpv_ok fm hsh hst
    · cases hts
  | [], hts => simp at hts
  | _ :: _ :: _, hts => simp at hts

theorem values_eq {μ : Nat → Val} {mP mQ : SMap} {νP νQ : AEnv} (hP : Agree fm cx μ mP νP) (hQ : Agree fm cx μ mQ νQ)
    {as bs : List Nat} (h : as.map mP = bs.map mQ) : as.map νP.get = bs.map νQ.get := by
  have h1 := evalTo_map hP as
  have h2 := evalTo_map hQ bs
  rw [← h] at h2
  exact evalTo_eq h1 h2

/-- Branching on a condition whose bit is known. -/
theorem ite_known {μ : Nat → Val} {m : SMap} {ν : AEnv} (hA : Agree fm cx μ m ν) {c : Nat} {t e : STree} {b : Bool}
    (hf : ∃ v x, (m c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b)
    (st : HS) : handle o (exec fm cx (.ite c t e) ν) st = handle o (exec fm cx (if b then t else e) ν) st := by
  obtain ⟨v, x, hv, hx, hb⟩ := hf
  rw [handle_ite, agree_eval fm cx hA hv, hx]
  simp only [hb]

theorem condBit_ok {t : Tile} {x : Nat} (h : condBit t = .ok x) :
    t.lanes.size = 1 ∧ t.lanes[0]! = .v x := by
  unfold condBit scalarBits noPoison at h
  by_cases hsz : t.lanes.size = 1
  · rw [if_pos hsz] at h
    cases hp : t.lanes.any Lane.isPoison
    · rw [hp] at h
      change Except.ok t.lanes[0]!.bits = Except.ok x at h
      cases h
      refine ⟨hsz, ?_⟩
      have h0 : ¬ (t.lanes[0]'(by omega)).isPoison = true := by
        intro hq; rw [Array.any_eq_true.mpr ⟨0, by omega, hq⟩] at hp; cases hp
      rw [getElem!_pos t.lanes 0 (by omega)]
      cases hl : t.lanes[0]'(by omega) with
      | poison => rw [hl] at h0; simp [Lane.isPoison] at h0
      | v b => rfl
    · rw [hp] at h; cases h
  · rw [if_neg hsz] at h; simp [ub] at h

theorem pureStep_select_decided (op : Op) (h : op.short = "select") (vc vx vy : Val) (bits : Nat)
    (hc : condBit vc.tileD = .ok bits) :
    pureStep fm op [vc, vx, vy] = .ok [if bits % 2 == 1 then vx else vy] := by
  obtain ⟨hsz, hlane⟩ := condBit_ok hc
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, hsz, ite_true, hlane]
  rfl

theorem decided_sound {μ : Nat → Val} {pc : List (Term × Bool)} {t : Term} {b : Bool}
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    (h : decided pc t = some b) :
    ∃ v x, t.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b := by
  unfold decided at h
  split at h
  · rename_i h1; cases h; exact constCond_sound fm cx h1 μ
  split at h
  · rename_i _ h2; cases h; exact constCond_sound fm cx h2 μ
  split at h
  · rename_i _ _ h3; cases h; exact hpc _ (of_decide_eq_true h3)
  split at h
  · rename_i _ _ _ h4; cases h; exact hpc _ (of_decide_eq_true h4)
  · cases h

theorem selDecided_some {pc : List (Term × Bool)} {s : Sig} {ts : List Term} {n : Nat} {t : Term}
    (h : selDecided pc s ts n = some t) :
    s.toOp.short = "select" ∧ n = 1 ∧ ∃ c x y b, ts = [c, x, y] ∧ decided pc c = some b ∧ t = if b then x else y := by
  unfold selDecided at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    match ts, h with
    | [c, x, y], h =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact ⟨hc.1, hc.2, c, x, y, b, rfl, hb, rfl⟩
  · cases h

/-- Executing a decided `select` binds its chosen operand. -/
theorem select_step {μ : Nat → Val} {m : SMap} {ν : AEnv} (hA : Agree fm cx μ m ν)
    {pc : List (Term × Bool)}
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    {s : Sig} {args : List Nat} {res n : Nat} {k : STree} {t : Term}
    (h : selDecided pc s (args.map m) n = some t) :
    t ∈ args.map m ∧ ∃ v, t.eval fm cx μ = .ok v ∧ exec fm cx (.pure s args res n k) ν = exec fm cx k (bindN ν res [v]) := by
  obtain ⟨hsh, hn, c, x, y, b, hts, hb, rfl⟩ := selDecided_some h
  match args, hts with
  | [ac, ax, ay], hts =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hts
    obtain ⟨rfl, rfl, rfl, -⟩ := hts
    obtain ⟨v, bits, hv, hcb, hpar⟩ := decided_sound fm cx hpc hb
    have hvc : ν ac = v := agree_eval fm cx hA hv
    have hstep := pureStep_select_decided fm _ hsh (ν.get ac) (ν.get ax) (ν.get ay) bits (by simpa [AEnv.get, hvc] using hcb)
    refine ⟨by cases b <;> simp, if b then ν ax else ν ay, ?_, ?_⟩
    · cases b <;> simp [hA ax, hA ay]
    · subst hn
      rw [exec_pure_eq fm cx (by simpa using hstep) (by simp)]
      congr 2
      cases b <;> simp_all [AEnv.get]

theorem combFold_congr (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, Ok (handle o (cP xs) st) → handle o (cQ xs) st = handle o (cP xs) st) :
    ∀ es accs st, Ok (handle o (combFold cP es accs) st) →
      handle o (combFold cQ es accs) st = handle o (combFold cP es accs) st := by
  intro es
  induction es with
  | nil => intro _ _ _; rfl
  | cons e es ih =>
    intro accs st hok
    simp only [combFold] at hok ⊢
    obtain ⟨⟨c, vs⟩, st', h1, h2⟩ := ok_bind hok
    rw [handle_bind, handle_bind, hb _ st ⟨_, by rw [h1]⟩, h1]
    simp only at h2 ⊢
    cases c with
    | yld => exact ih _ _ h2
    | _ => rfl

theorem mapE_congr {α β : Type} (f g : α → M β)
    (hb : ∀ x st, Ok (handle o (f x) st) → handle o (g x) st = handle o (f x) st) :
    ∀ xs st, Ok (handle o (mapE f xs) st) → handle o (mapE g xs) st = handle o (mapE f xs) st := by
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro st hok
    simp only [mapE] at hok ⊢
    obtain ⟨y, st1, h1, h2⟩ := ok_bind hok
    rw [handle_bind, handle_bind, hb x st ⟨_, by rw [h1]⟩, h1]
    simp only at h2 ⊢
    obtain ⟨ys, st2, h3, _⟩ := ok_bind h2
    rw [handle_bind, handle_bind, ih st1 ⟨_, by rw [h3]⟩]

theorem reduceRun_congr (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, Ok (handle o (cP xs) st) → handle o (cQ xs) st = handle o (cP xs) st) :
    ∀ st, Ok (handle o (reduceRun op vals cP) st) → handle o (reduceRun op vals cQ) st = handle o (reduceRun op vals cP) st := by
  intro st hok
  simp only [reduceRun] at hok ⊢
  obtain ⟨ord, st1, h1, h2⟩ := ok_bind hok
  rw [handle_bind, handle_bind, h1]
  simp only at h2 ⊢
  obtain ⟨accss, st2, h3, _⟩ := ok_bind h2
  rw [handle_bind, handle_bind,
    mapE_congr o _ _ (fun p st' hp => combFold_congr o cP cQ hb _ _ st' hp) _ st1 ⟨_, by rw [h3]⟩]

theorem scanRun_congr (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, Ok (handle o (cP xs) st) → handle o (cQ xs) st = handle o (cP xs) st) :
    ∀ st, Ok (handle o (scanRun op vals cP) st) → handle o (scanRun op vals cQ) st = handle o (scanRun op vals cP) st := by
  intro st hok
  simp only [scanRun] at hok ⊢
  obtain ⟨ord, st1, h1, h2⟩ := ok_bind hok
  rw [handle_bind, handle_bind, h1]
  simp only at h2 ⊢
  obtain ⟨accss, st2, h3, _⟩ := ok_bind h2
  rw [handle_bind, handle_bind,
    mapE_congr o _ _ (fun p st' hp => combFold_congr o cP cQ hb _ _ st' hp) _ st1 ⟨_, by rw [h3]⟩]

theorem redRun_congr (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, Ok (handle o (cP xs) st) → handle o (cQ xs) st = handle o (cP xs) st) :
    ∀ st, Ok (handle o (redRun op vals cP) st) → handle o (redRun op vals cQ) st = handle o (redRun op vals cP) st := by
  unfold redRun
  split
  · exact scanRun_congr o op vals cP cQ hb
  · exact reduceRun_congr o op vals cP cQ hb

theorem loopWhile_congr (bP bQ : List Val → M (SCtrl × List Val))
    (hb : ∀ cs st, Ok (handle o (bP cs) st) → handle o (bQ cs) st = handle o (bP cs) st) :
    ∀ N cs st, Ok (handle o (loopWhile bP N cs) st) →
      handle o (loopWhile bQ N cs) st = handle o (loopWhile bP N cs) st := by
  intro N
  induction N with
  | zero => intro _ _ _; rfl
  | succ N ih =>
    intro cs st hok
    simp only [loopWhile] at hok ⊢
    show handle o ((bQ cs) >>= _) st = handle o ((bP cs) >>= _) st
    change Ok (handle o ((bP cs) >>= _) st) at hok
    obtain ⟨⟨c, vs⟩, st', h1, h2⟩ := ok_bind hok
    rw [handle_bind, handle_bind, hb cs st ⟨_, by rw [h1]⟩, h1]
    simp only at h2 ⊢
    cases c with
    | cont => exact ih _ _ h2
    | _ => rfl

theorem exec_mem_eq (s' : Sig) (args : List Nat) (res n : Nat) (k : STree) (ν : AEnv) :
    exec fm cx (.mem s' args res n k) ν = (memStep fm s'.toOp (args.map ν.get) >>= fun rs =>
      if rs.length = n then exec fm cx k (bindN ν res rs) else liftM (ub "result count" : PM (SCtrl × List Val))) := rfl

theorem bind_congr_ok {t : Eff α} {f g : α → Eff β} {s : HS}
    (h : ∀ a s', handle o t s = (.ok a, s') → Ok (handle o (f a) s') → handle o (g a) s' = handle o (f a) s')
    (hok : Ok (handle o (t >>= f) s)) : handle o (t >>= g) s = handle o (t >>= f) s := by
  obtain ⟨a, s', h1, h2⟩ := ok_bind hok
  rw [handle_bind, handle_bind, h1]
  exact h a s' h1 h2

theorem bind_congr_left {t t' : Eff α} {f : α → Eff β} {s : HS}
    (h : Ok (handle o t s) → handle o t' s = handle o t s)
    (hok : Ok (handle o (t >>= f) s)) : handle o (t' >>= f) s = handle o (t >>= f) s := by
  obtain ⟨a, s', h1, _⟩ := ok_bind hok
  rw [handle_bind, handle_bind, h ⟨a, by rw [h1]⟩]

/-- `q` refines `p` lane-wise: every non-poison lane of `p` is the same lane of `q`. -/
def LRef (q p : Val) : Prop := ∀ (i x : Nat), p.tileD.lanes[i]! = Lane.v x → q.tileD.lanes[i]! = Lane.v x

theorem storeLanes_ref (p v v' : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat)
    (hr : ∀ (i x : Nat), v.lanes[i]! = Lane.v x → v'.lanes[i]! = Lane.v x) :
    ∀ is st, Ok (handle o (storeLanes p v m pe deps is) st) →
      handle o (storeLanes p v' m pe deps is) st = handle o (storeLanes p v m pe deps is) st := by
  intro is
  induction is with
  | nil => intro _ _; rfl
  | cons i is ih =>
    intro st hok
    simp only [storeLanes] at hok ⊢
    by_cases hc : laneActive m i = true
    · simp only [hc, ite_true] at hok ⊢
      cases hv : v.lanes[i]! with
      | poison =>
        rw [hv] at hok
        obtain ⟨a, s', h1, _⟩ := ok_bind hok
        simp only [storeLane] at h1
        rw [handle_lift] at h1; simp [ub] at h1
      | v x =>
        rw [hv] at hok
        rw [hr i x hv]
        exact bind_congr_ok o (fun _ s' _ h2 => ih s' h2) hok
    · simp only [hc] at hok ⊢
      simp only [Bool.false_eq_true, ite_false] at hok ⊢
      first
      | exact ih st hok
      | exact bind_congr_ok o (fun _ s' _ h2 => ih s' h2) hok

/-- A refining stored value passes the poison check whenever the original does. -/
theorem storeValOk_ref (p v v' : Tile) (m : Option Tile)
    (hr : ∀ (i x : Nat), v.lanes[i]! = Lane.v x → v'.lanes[i]! = Lane.v x)
    (h : storeValOk p v m = .ok ()) : storeValOk p v' m = storeValOk p v m := by
  rw [h]
  unfold storeValOk at h ⊢
  split at h
  · cases h
  · rename_i hn
    rw [if_neg]; rfl
    intro hany
    apply hn
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hany ⊢
    obtain ⟨i, hi, ha, hp⟩ := hany
    refine ⟨i, hi, ha, ?_⟩
    cases hv : v.lanes[i]! with
    | poison => rfl
    | v x => rw [hr i x hv] at hp; cases hp

theorem storeStep_ref (p v v' : Tile) (ms ds : List Val)
    (hr : ∀ (i x : Nat), v.lanes[i]! = Lane.v x → v'.lanes[i]! = Lane.v x) (st : HS)
    (hok : Ok (handle o (storeStep p v ms ds) st)) :
    handle o (storeStep p v' ms ds) st = handle o (storeStep p v ms ds) st := by
  unfold storeStep at hok ⊢
  refine bind_congr_ok o (fun a s1 _ h1 => ?_) hok
  obtain ⟨m, pe, deps⟩ := a
  have hv : storeValOk p v m = .ok () := by
    obtain ⟨u, s1', h1a, -⟩ := ok_bind h1
    rw [handle_lift] at h1a
    cases hc : storeValOk p v m with
    | ok u' => cases u'; rfl
    | error e => rw [hc] at h1a; cases h1a
  simp only at h1 ⊢
  rw [storeValOk_ref p v v' m hr hv]
  refine bind_congr_ok o (fun _ s1' _ h1' => ?_) h1
  refine bind_congr_ok o (fun inst s2 _ h2 => ?_) h1'
  exact bind_congr_left o (fun h3 => storeLanes_ref o p v v' m pe deps hr _ s2 h3) h2

theorem splitSegs_foldl {α} (r : List Nat) (pre : List (List α)) (xs : List α) :
    (r.foldl (fun (acc : List (List α) × List α) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) (pre, xs)).1 =
      pre ++ (r.foldl (fun (acc : List (List α) × List α) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) ([], xs)).1 := by
  induction r generalizing pre xs with
  | nil => simp
  | cons n r ih =>
    simp only [List.foldl_cons, List.nil_append]
    rw [ih, ih (pre := [xs.take n])]
    simp

theorem splitSegs_11 {α} (r : List Nat) (a b : α) (tl : List α) :
    splitSegs (1 :: 1 :: r) (a :: b :: tl) = [a] :: [b] :: splitSegs r tl := by
  unfold splitSegs
  simp only [List.foldl_cons]
  rw [splitSegs_foldl]
  simp

theorem memStep_store_ref (op : Op) (h : op.short = "store_ptr_tko") (hw : isWeakOp op = true) (r : List Nat) (hs : segsOf op = 1 :: 1 :: r)
    (a vP vQ : Val) (tl : List Val) (hr : LRef vQ vP) (st : HS)
    (hok : Ok (handle o (memStep fm op (a :: vP :: tl)) st)) :
    handle o (memStep fm op (a :: vQ :: tl)) st = handle o (memStep fm op (a :: vP :: tl)) st := by
  simp only [memStep, h, hw, hs, splitSegs_11, if_true] at hok ⊢
  exact storeStep_ref o _ _ _ _ _ (fun i x hx => hr i x hx) st hok


theorem lanes_default {a : Array Lane} {i : Nat} (h : ¬ i < a.size) : a[i]! = Lane.v 0 := by
  rw [getElem!_neg a i h]; rfl

/-- Each non-poison lane of a `select` result is that lane of one of the operands. -/
theorem select_lane (op : Op) (h : op.short = "select") (vc vx vy : Val) (rs : List Val)
    (hrs : pureStep fm op [vc, vx, vy] = .ok rs) (i z : Nat)
    (hz : (rs.getD 0 default).tileD.lanes[i]! = Lane.v z) :
    vx.tileD.lanes[i]! = Lane.v z ∨ vy.tileD.lanes[i]! = Lane.v z := by
  simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ] at hrs
  split at hrs
  · split at hrs
    · simp only [pure, Except.pure, Except.ok.injEq] at hrs
      subst hrs
      simp only [List.getD_cons_zero, tileD_tile] at hz
      by_cases hi : i < vx.tileD.lanes.size
      · rw [getElem!_pos _ i (by simpa using hi)] at hz; simp at hz
      · left; rw [lanes_default hi]; rw [lanes_default (by simpa using hi)] at hz; exact hz
    · simp only [pure, Except.pure, Except.ok.injEq] at hrs
      subst hrs
      simp only [List.getD_cons_zero] at hz
      split at hz
      · left; exact hz
      · right; exact hz
  · simp only [pure, Except.pure, Except.ok.injEq] at hrs
    subst hrs
    simp only [List.getD_cons_zero, tileD_tile] at hz
    by_cases hi : i < vx.tileD.lanes.size
    · rw [getElem!_pos _ i (by simpa using hi)] at hz
      simp only [Array.getElem_map, Array.getElem_range] at hz
      split at hz
      · cases hz
      · split at hz
        · left; exact hz
        · right; exact hz
    · left; rw [lanes_default hi]; rw [lanes_default (by simpa using hi)] at hz; exact hz

theorem evalList3 {fm cx μ} {c x y : Term} {vs : List Val} (h : Term.evalList fm cx μ [c, x, y] = .ok vs) :
    ∃ vc vx vy, vs = [vc, vx, vy] ∧ c.eval fm cx μ = .ok vc ∧ x.eval fm cx μ = .ok vx ∧ y.eval fm cx μ = .ok vy := by
  simp only [Term.evalList, bind, Except.bind, pure, Except.pure] at h
  cases hc : c.eval fm cx μ with
  | error e => rw [hc] at h; cases h
  | ok vc =>
    rw [hc] at h
    cases hx : x.eval fm cx μ with
    | error e => rw [hx] at h; cases h
    | ok vx =>
      rw [hx] at h
      cases hy : y.eval fm cx μ with
      | error e => rw [hy] at h; cases h
      | ok vy =>
        rw [hy] at h
        simp only [Except.ok.injEq] at h
        exact ⟨vc, vx, vy, h.symm, rfl, rfl, rfl⟩

theorem lref_sound : ∀ (f : Nat) (q p : Term) (vq vp : Val), lref f q p = true →
    q.eval fm cx μ = .ok vq → p.eval fm cx μ = .ok vp → LRef vq vp := by
  intro f
  induction f with
  | zero =>
    intro q p vq vp h hq hp
    simp only [lref, decide_eq_true_eq] at h
    subst h; rw [hq] at hp; cases hp; exact fun _ _ h => h
  | succ f ih =>
    intro q p vq vp h hq hp
    simp only [lref, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; rw [hq] at hp; cases hp; exact fun _ _ h => h
    · split at h
      · rename_i s c x y
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hs, hx⟩, hy⟩ := h
        obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hp
        have hv := eval_app_eq (k := 0) h1 h2 h3
        rw [hp] at hv; cases hv
        obtain ⟨vc, vx, vy, rfl, -, ex, ey⟩ := evalList3 h1
        intro i z hz
        rcases select_lane fm s.toOp hs vc vx vy rs h2 i z hz with h4 | h4
        · exact ih q x vq vx hx hq ex i z h4
        · exact ih q y vq vy hy hq ey i z h4
      · cases h

/-- If `t` completes, every term of its straight-line prefix evaluates. -/
theorem prefix_ok : ∀ (t : STree) (m : SMap) (nx : Nat) (μ : Nat → Val) (ν : AEnv) (s : HS),
    Agree fm cx μ m ν → (∀ a, (m a).lt nx = true) → Ok (handle o (exec fm cx t ν) s) →
    ∀ u ∈ prefixTerms t m nx, u.lt nx = true → ∃ v, u.eval fm cx μ = .ok v := by
  intro t
  induction t with
  | pure s' args res n k ih =>
    intro m nx μ ν s hA hl hok u hu hul
    obtain ⟨rs, h1, h2⟩ := exec_pure_ok fm cx o hok
    have h0 := evalList_of_evalTo (evalTo_map hA args)
    simp only [prefixTerms, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨_, eval_app_eq h0 h1 h2⟩
    · change Ok (handle o (exec fm cx (.pure s' args res n k) ν) s) at hok
      rw [exec_pure_eq fm cx h1 h2] at hok
      exact ih _ nx μ _ s (agree_bind res hA (evalTo_appTerms h0 h1 h2))
        (lt_bindT hl res (appTerms_lt (map_lt hl args))) hok u hu hul
  | mov srcs res k ih =>
    intro m nx μ ν s hA hl hok u hu hul
    simp only [prefixTerms] at hu
    exact ih _ nx μ _ s (agree_bind res hA (evalTo_map hA srcs)) (lt_bindT hl res (map_lt hl srcs)) hok u hu hul
  | bid g res k ih =>
    intro m nx μ ν s hA hl hok u hu hul
    simp only [prefixTerms] at hu
    exact ih _ nx μ _ s (agree_bind res hA (evalTo_bid fm cx g μ)) (lt_bindT hl res (bid_lt nx g)) hok u hu hul
  | mem _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | done _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | ite _ _ _ _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | loop _ _ _ _ _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | wloop _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | red _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu

/-- `P` at a loop that runs at least once: if `P` completes, the first iteration's prefix terms
evaluate. -/
theorem firstIter_sound (P : Side) (nx : Nat) (μ : Nat → Val) (νP : AEnv) (hA : Agree fm cx μ P.map νP)
    (hl : ∀ a, (P.map a).lt nx = true) (s : HS) (hok : Ok (handle o (exec fm cx P.tree νP) s))
    (u : Term) (hu : u ∈ firstIter P nx) (hul : u.lt nx = true) : ∃ v, u.eval fm cx μ = .ok v := by
  rcases P with ⟨tP, mP⟩
  cases tP with
  | loop uP lb ubd st init iv body res n k =>
    simp only [firstIter] at hu
    split at hu
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, hro⟩ := hc
      have ev : ∀ a, (mP a).closed = true → (mP a).eval execModel ⟨0, 1⟩ (fun _ => default) = .ok (νP a) := by
        intro a ha; rw [← eval_closed fm execModel cx ⟨0, 1⟩ μ (fun _ => default) _ ha]; exact hA a
      simp only [runsOnce, ev lb c1, ev ubd c2, ev st c3] at hro
      cases hfb : forBounds uP (νP lb) (νP ubd) (νP st) with
      | error _ => rw [hfb] at hro; cases hro
      | ok r =>
        obtain ⟨e, lo, hi, stp, maxv, bound⟩ := r
        rw [hfb] at hro
        simp only [decide_eq_true_eq] at hro
        have hb := hro.2
        replace hro := hro.1
        change Ok (handle o (exec fm cx (.loop uP lb ubd st init iv body res n k) νP) s) at hok
        simp only [exec] at hok
        rw [handle_bind, handle_lift] at hok
        simp only [AEnv.get, hfb] at hok
        obtain ⟨vs, s1, h1, -⟩ := ok_bind hok
        obtain ⟨bound', rfl⟩ : ∃ b', bound = b' + 1 := ⟨bound - 1, by omega⟩
        simp only [loopIter, show ¬ (lo ≥ hi) by omega, ite_false] at h1
        rw [handle] at h1
        obtain ⟨r, s2, h3, -⟩ := ok_bind (⟨vs, by rw [h1]⟩ : Ok (handle o _ s))
        simp only [List.length_map, ite_true] at h3
        have hbody : Ok (handle o (exec fm cx body (bindN νP iv (scalarTile e (ofInt e.width lo) :: init.map νP.get))) s) :=
          ⟨r, by rw [h3]⟩
        let cs := scalarTile e (ofInt e.width lo) :: init.map νP.get
        have hat := evalTo_atoms fm cx μ nx cs
        rw [show cs.length = init.length + 1 by simp [cs]] at hat
        obtain ⟨v, hv⟩ := prefix_ok fm cx o body _ (nx + init.length + 1) (extend μ nx cs) _ s
          (agree_bind iv (agree_extend fm cx cs hA hl) hat)
          (lt_bindT (fun a => lt_mono (by omega) _ (hl a)) iv (by
            have := atoms_lt nx (init.length + 1); simpa [Nat.add_assoc] using this))
          hbody u hu (lt_mono (by omega) _ hul)
        refine ⟨v, ?_⟩
        rw [← eval_ext fm cx μ (extend μ nx cs) nx (extend_lt μ nx cs) u hul]; exact hv
    · simp at hu
  | _ => simp [firstIter] at hu

theorem and_bit (a b : Nat) : ((a &&& b) % 2 == 1) = ((a % 2 == 1) && (b % 2 == 1)) := by
  have := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at this
  rw [show ((a &&& b) % 2 == 1) = decide ((a &&& b) % 2 = 1) from rfl, this]; rfl

theorem or_bit (a b : Nat) : ((a ||| b) % 2 == 1) = ((a % 2 == 1) || (b % 2 == 1)) := by
  have := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at this
  rw [show ((a ||| b) % 2 == 1) = decide ((a ||| b) % 2 = 1) from rfl, this]; rfl

theorem ofInt_bit (w z : Nat) (hw : 1 ≤ w) : ofInt w (z : Int) % 2 = z % 2 := by
  unfold ofInt
  have e : ((z : Int) % (2 ^ w : Int)) = ((z % 2 ^ w : Nat) : Int) := by norm_cast
  rw [e, Int.toNat_natCast]
  exact Nat.mod_mod_of_dvd z (by simpa using Nat.pow_dvd_pow 2 hw)

theorem intBin_andi (w x y : Nat) : intBin "andi" "none" w x y = .v (ofInt w ((x &&& y : Nat) : Int)) := by
  unfold intBin; rfl

theorem intBin_ori (w x y : Nat) : intBin "ori" "none" w x y = .v (ofInt w ((x ||| y : Nat) : Int)) := by
  unfold intBin; rfl

theorem condBit_one {t : Tile} {z : Nat} (hs : t.lanes.size = 1) (hz : t.lanes[0]! = .v z) : condBit t = .ok z := by
  have hnp : t.lanes.any Lane.isPoison = false := by
    rw [Array.any_eq_false]
    intro i hi
    have : i = 0 := by omega
    subst this
    rw [← getElem!_pos t.lanes 0 hi, hz]; simp [Lane.isPoison]
  have hnp' : t.lanes.any (fun a => a.isPoison) = false := hnp
  have hz' : t.lanes[0]'(by omega) = .v z := by rw [← getElem!_pos t.lanes 0 (by omega)]; exact hz
  have hnp'' : t.lanes.any (fun a => a.isPoison) 0 1 = false := by rw [← hs]; exact hnp'
  simp [condBit, scalarBits, noPoison, hs, hnp'', hz, hz', Lane.bits, bind, Except.bind, pure, Except.pure]

theorem fits_scalar {v : Val} {e : ElemTy} (h : Fits v ([], e)) :
    ∃ t x, v = .tile t ∧ t.elem = e ∧ t.lanes.size = 1 ∧ t.lanes[0]! = .v x ∧ condBit t = .ok x := by
  obtain ⟨t, rfl, -, he, hs, hl⟩ := h
  simp only [numel, List.foldl_nil] at hs
  obtain ⟨x, hx, -⟩ := hl 0 (by omega)
  have hx' : t.lanes[0]! = .v x := by rw [getElem!_pos t.lanes 0 (by omega)]; exact hx
  exact ⟨t, x, rfl, he, hs, hx', condBit_one hs hx'⟩

theorem evalList2 {fm cx μ} {x y : Term} {vs : List Val} (h : Term.evalList fm cx μ [x, y] = .ok vs) :
    ∃ vx vy, vs = [vx, vy] ∧ x.eval fm cx μ = .ok vx ∧ y.eval fm cx μ = .ok vy := by
  simp only [Term.evalList, bind, Except.bind, pure, Except.pure] at h
  cases hx : x.eval fm cx μ with
  | error e => rw [hx] at h; cases h
  | ok vx =>
    rw [hx] at h
    cases hy : y.eval fm cx μ with
    | error e => rw [hy] at h; cases h
    | ok vy =>
      rw [hy] at h
      simp only [Except.ok.injEq] at h
      exact ⟨vx, vy, h.symm, rfl, rfl⟩

/-- The result of `andi`/`ori` on two fitting one-lane operands (`pureStep` arm). -/
theorem andior_step (fm : FloatModel) (op : Op) (nm : String) (hop : op.short = nm) (hnm : nm = "andi" ∨ nm = "ori")
    (hf : (enumV op "overflow").getD "none" = "none") (tx ty : Tile) (rs : List Val)
    (hr : pureStep fm op [.tile tx, .tile ty] = .ok rs) :
    rs = [.tile { tx with lanes := zipLanes tx ty (lift2 (intBin nm "none" tx.elem.width)) }] := by
  rcases hnm with rfl | rfl <;>
  · simp only [pureStep, hop, asTile, hf, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile,
      strict_none, Bool.false_eq_true, ↓reduceIte] at hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    exact hr.symm

theorem andior_cond (fm : FloatModel) (op : Op) (nm : String) (hop : op.short = nm) (hnm : nm = "andi" ∨ nm = "ori")
    (hf : (enumV op "overflow").getD "none" = "none") (vx vy : Val) (w w' : Nat) (hw : 1 ≤ w)
    (fx : Fits vx ([], .int w)) (fy : Fits vy ([], .int w')) (rs : List Val) (hr : pureStep fm op [vx, vy] = .ok rs) :
    ∃ z xa ya, condBit vx.tileD = .ok xa ∧ condBit vy.tileD = .ok ya ∧ condBit (rs.getD 0 default).tileD = .ok z ∧
      (z % 2 == 1) = (if nm = "andi" then (xa % 2 == 1) && (ya % 2 == 1) else (xa % 2 == 1) || (ya % 2 == 1)) := by
  obtain ⟨tx, xa, rfl, hex, hsx, hlx, hcx⟩ := fits_scalar fx
  obtain ⟨ty, ya, rfl, -, hsy, hly, hcy⟩ := fits_scalar fy
  have h0x : tx.lanes[0] = .v xa := by rw [← getElem!_pos tx.lanes 0 (by omega)]; exact hlx
  have h0y : ty.lanes[0] = .v ya := by rw [← getElem!_pos ty.lanes 0 (by omega)]; exact hly
  have e := andior_step fm op nm hop hnm hf tx ty rs hr
  subst e
  have hsz : (zipLanes tx ty (lift2 (intBin nm "none" tx.elem.width))).size = 1 := by
    simp [zipLanes, Array.size_zip, hsx, hsy]
  have hlane : (zipLanes tx ty (lift2 (intBin nm "none" tx.elem.width)))[0]! = lift2 (intBin nm "none" w) (.v xa) (.v ya) := by
    rw [getElem!_pos _ 0 (by omega)]
    simp only [zipLanes, Array.getElem_map, Array.getElem_zip, h0x, h0y, hex, ElemTy.width]
  rcases hnm with rfl | rfl
  · rw [show lift2 (intBin "andi" "none" w) (.v xa) (.v ya) = .v (ofInt w ((xa &&& ya : Nat) : Int)) from intBin_andi w xa ya] at hlane
    refine ⟨_, xa, ya, hcx, hcy, condBit_one hsz hlane, ?_⟩
    simp only [if_true]
    have := ofInt_bit w (xa &&& ya) hw
    rw [show (ofInt w ((xa &&& ya : Nat) : Int) % 2 == 1) = ((xa &&& ya) % 2 == 1) by rw [this]]
    exact and_bit xa ya
  · rw [show lift2 (intBin "ori" "none" w) (.v xa) (.v ya) = .v (ofInt w ((xa ||| ya : Nat) : Int)) from intBin_ori w xa ya] at hlane
    refine ⟨_, xa, ya, hcx, hcy, condBit_one hsz hlane, ?_⟩
    simp only [show ("ori" = "andi") = False by decide, if_false]
    have := ofInt_bit w (xa ||| ya) hw
    rw [show (ofInt w ((xa ||| ya : Nat) : Int) % 2 == 1) = ((xa ||| ya) % 2 == 1) by rw [this]]
    exact or_bit xa ya

theorem decided2_sound {μ : Nat → Val} {pc : List (Term × Bool)} {t : Term} {b : Bool}
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    (hp : PF pts μ) (hev : ∃ v, t.eval fm cx μ = .ok v) (h : decided2 pts pc t = some b) :
    ∃ v x, t.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b := by
  match t, h, hev with
  | .app s [x, y] 1 0, h, ⟨v, hv⟩ =>
    simp only [decided2, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc
      obtain ⟨⟨hf, bx⟩, byy⟩ := hc
      obtain ⟨wx, hwx, hfx⟩ : ∃ w, 1 ≤ w ∧ termFact pts x = some ([], .int w) := by
        revert bx; generalize termFact pts x = fxx
        intro bx; match fxx, bx with | some ([], .int w), bx => exact ⟨w, by simpa [bitFact] using bx, rfl⟩
      obtain ⟨wy, -, hfy⟩ : ∃ w, 1 ≤ w ∧ termFact pts y = some ([], .int w) := by
        revert byy; generalize termFact pts y = fyy
        intro byy; match fyy, byy with | some ([], .int w), byy => exact ⟨w, by simpa [bitFact] using byy, rfl⟩
      obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
      have hv' := eval_app_eq (k := 0) h1 h2 h3
      rw [hv] at hv'; cases hv'
      obtain ⟨vx, vy, rfl, ex, ey⟩ := evalList2 h1
      have fx := termFact_sound fm cx pts μ hp x _ vx hfx ex
      have fy := termFact_sound fm cx pts μ hp y _ vy hfy ey
      have dx : ∀ bb, decided pc x = some bb → ∃ xa, condBit vx.tileD = .ok xa ∧ (xa % 2 == 1) = bb := by
        intro bb hb
        obtain ⟨v', x', e', c', b'⟩ := decided_sound fm cx hpc hb
        rw [ex] at e'; cases e'; exact ⟨x', c', b'⟩
      have dy : ∀ bb, decided pc y = some bb → ∃ ya, condBit vy.tileD = .ok ya ∧ (ya % 2 == 1) = bb := by
        intro bb hb
        obtain ⟨v', x', e', c', b'⟩ := decided_sound fm cx hpc hb
        rw [ey] at e'; cases e'; exact ⟨x', c', b'⟩
      split at h
      · rename_i hand
        obtain ⟨z, xa, ya, cx', cy', cz, hz⟩ := andior_cond fm s.toOp "andi" hand (Or.inl rfl) hf vx vy wx wy hwx fx fy rs h2
        simp only [if_true] at hz
        refine ⟨_, z, hv, cz, ?_⟩
        rw [hz]
        split at h
        · rename_i hor
          simp only [Option.some.injEq] at h; subst h
          rcases Bool.or_eq_true_iff.mp hor with hx | hy
          · obtain ⟨xa', c1, b1⟩ := dx false (by simpa using hx)
            rw [cx'] at c1; cases c1; rw [b1]; rfl
          · obtain ⟨ya', c1, b1⟩ := dy false (by simpa using hy)
            rw [cy'] at c1; cases c1; rw [b1]; simp
        · split at h
          · rename_i hand2
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hand2
            obtain ⟨xa', c1, b1⟩ := dx true hand2.1
            obtain ⟨ya', c2, b2⟩ := dy true hand2.2
            rw [cx'] at c1; cases c1; rw [cy'] at c2; cases c2; rw [b1, b2]; rfl
          · cases h
      · split at h
        · rename_i hand hor0
          obtain ⟨z, xa, ya, cx', cy', cz, hz⟩ := andior_cond fm s.toOp "ori" hor0 (Or.inr rfl) hf vx vy wx wy hwx fx fy rs h2
          simp only [show ("ori" = "andi") = False by decide, if_false] at hz
          refine ⟨_, z, hv, cz, ?_⟩
          rw [hz]
          split at h
          · rename_i hor
            simp only [Option.some.injEq] at h; subst h
            rcases Bool.or_eq_true_iff.mp hor with hx | hy
            · obtain ⟨xa', c1, b1⟩ := dx true (by simpa using hx)
              rw [cx'] at c1; cases c1; rw [b1]; rfl
            · obtain ⟨ya', c1, b1⟩ := dy true (by simpa using hy)
              rw [cy'] at c1; cases c1; rw [b1]; simp
          · split at h
            · rename_i hand2
              simp only [Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hand2
              obtain ⟨xa', c1, b1⟩ := dx false hand2.1
              obtain ⟨ya', c2, b2⟩ := dy false hand2.2
              rw [cx'] at c1; cases c1; rw [cy'] at c2; cases c2; rw [b1, b2]; rfl
            · cases h
        · cases h
    · cases h

theorem arith_indep (fm fm' : FloatModel) (op : Op) (vs : List Val) (h : arithNames.contains op.short = true)
    (hf : (enumV op "overflow").getD "none" = "none") : pureStep fm op vs = pureStep fm' op vs := by
  have key : ∀ nm, op.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
      pureStep fm op vs = pureStep fm' op vs := by
    intro nm hn hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [pureStep, hn, asTile, hf, pure_bind, strict_none, Bool.false_eq_true, ↓reduceIte]
  simp only [arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h <;> exact key _ h (by simp)

theorem peOp_indep (fm fm' : FloatModel) (s : Sig) (vs : List Val) (h : peOp s = true) :
    pureStep fm s.toOp vs = pureStep fm' s.toOp vs := by
  simp only [peOp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact pureStep_indep fm fm' s.toOp vs h
  · exact arith_indep fm fm' s.toOp vs h1 h2

theorem bit_fits {v : Val} {x : Nat} (hf : Fits v ([], .int 1)) (hc : condBit v.tileD = .ok x) (b : Bool)
    (hb : (x % 2 == 1) = b) : v = bitVal b := by
  obtain ⟨t, rfl, hsh, he, hs, hl⟩ := hf
  simp only at hsh he hs
  simp only [numel, List.foldl_nil] at hs
  obtain ⟨y, hy, hyb⟩ := hl 0 (by omega)
  have hy' : t.lanes[0]! = .v y := by rw [getElem!_pos t.lanes 0 (by omega)]; exact hy
  rw [tileD_tile, condBit_one hs hy'] at hc
  cases hc
  have hy2 : x < 2 := by simpa using hyb 1 rfl
  have hlanes : t.lanes = #[.v x] := by
    apply Array.ext (by simp [hs])
    intro i h1 _
    have : i = 0 := by omega
    subst this
    simpa using hy
  rcases t with ⟨sh, el, ln⟩
  simp only at hsh he hlanes
  subst hsh he hlanes
  simp only [bitVal, Val.tile.injEq, Tile.mk.injEq, true_and]
  cases b <;> simp at hb ⊢ <;> omega

mutual
  theorem pe_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
      (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) :
      ∀ (t : Term) (v v' : Val), pe pts pc t = some v → t.eval fm cx μ = .ok v' → v' = v
    | .app s args n k, v, v', h, hv => by
      unfold pe at h
      split at h
      · rename_i hc
        rw [eval_closed fm execModel cx ⟨0, 1⟩ μ (fun _ => default) _ hc] at hv
        rw [hv] at h; simpa [Except.toOption] using h
      split at h
      · rename_i _ hc
        obtain ⟨hf, hd⟩ := hc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hd
        rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨v2, x, e2, c2, b2⟩ := decided_sound fm cx hpc hb
        rw [hv] at e2; cases e2
        exact bit_fits (termFact_sound fm cx pts μ hp _ _ _ hf hv) c2 b b2
      split at h
      · rename_i _ _ hop
        cases hl : peList pts pc args with
        | none => rw [hl] at h; cases h
        | some vs =>
          rw [hl] at h
          simp only at h
          obtain ⟨vs', rs, h1, h2, h3⟩ := eval_app_ok hv
          have hv' := eval_app_eq (k := k) h1 h2 h3
          rw [hv] at hv'; cases hv'
          have e := peList_sound hp hpc args vs vs' hl h1
          subst e
          rw [peOp_indep fm execModel s vs' hop, ] at h2
          rw [h2] at h
          simp only [h3, ite_true, Option.some.injEq] at h
          exact h
      · cases h
    | .atom _, _, _, h, _ => by simp [pe] at h
    | .dflt, _, _, h, _ => by simp [pe] at h
    | .bid .., _, _, h, _ => by simp [pe] at h
  theorem peList_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
      (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) :
      ∀ (ts : List Term) (vs vs' : List Val), peList pts pc ts = some vs → Term.evalList fm cx μ ts = .ok vs' → vs' = vs
    | [], vs, vs', h, hv => by
      simp only [peList, Option.some.injEq] at h
      simp only [Term.evalList, pure, Except.pure, Except.ok.injEq] at hv
      rw [← h, ← hv]
    | t :: ts, vs, vs', h, hv => by
      simp only [peList] at h
      cases h1 : pe pts pc t with
      | none => rw [h1] at h; cases h
      | some v =>
        cases h2 : peList pts pc ts with
        | none => rw [h1, h2] at h; cases h
        | some ws =>
          rw [h1, h2] at h
          simp only [Option.some.injEq] at h; subst h
          simp only [Term.evalList, bind, Except.bind] at hv
          cases ht : t.eval fm cx μ with
          | error e => rw [ht] at hv; cases hv
          | ok v0 =>
            rw [ht] at hv
            cases hts : Term.evalList fm cx μ ts with
            | error e => rw [hts] at hv; cases hv
            | ok ws0 =>
              rw [hts] at hv
              simp only [pure, Except.pure, Except.ok.injEq] at hv; subst hv
              rw [pe_sound hp hpc t v v0 h1 ht, peList_sound hp hpc ts ws ws0 h2 hts]
end

mutual
  theorem subApps_eval {μ : Nat → Val} : ∀ (t : Term) (v : Val), t.eval fm cx μ = .ok v →
      ∀ c ∈ subApps t, ∃ w, c.eval fm cx μ = .ok w
    | .app s args n k, v, hv, c, hc => by
      simp only [subApps, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨v, hv⟩
      · obtain ⟨vs, rs, h1, -, -⟩ := eval_app_ok hv
        exact subAppsL_eval args vs h1 c hc
    | .atom _, _, _, c, hc => by simp [subApps] at hc
    | .dflt, _, _, c, hc => by simp [subApps] at hc
    | .bid .., _, _, c, hc => by simp [subApps] at hc
  theorem subAppsL_eval {μ : Nat → Val} : ∀ (ts : List Term) (vs : List Val), Term.evalList fm cx μ ts = .ok vs →
      ∀ c ∈ subAppsL ts, ∃ w, c.eval fm cx μ = .ok w
    | [], _, _, c, hc => by simp [subAppsL] at hc
    | t :: ts, vs, h, c, hc => by
      simp only [Term.evalList, bind, Except.bind] at h
      cases ht : t.eval fm cx μ with
      | error e => rw [ht] at h; cases h
      | ok v =>
        rw [ht] at h
        cases hts : Term.evalList fm cx μ ts with
        | error e => rw [hts] at h; cases h
        | ok ws =>
          simp only [subAppsL, List.mem_append] at hc
          rcases hc with hc | hc
          · exact subApps_eval t v ht c hc
          · exact subAppsL_eval ts ws hts c hc
end

theorem valEq_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    {a b : Term} {va vb : Val} (h : valEq pts pc a b = true) (ha : a.eval fm cx μ = .ok va) (hb : b.eval fm cx μ = .ok vb) :
    va = vb := by
  unfold valEq at h
  split at h
  · rename_i x y hx hy
    simp only [decide_eq_true_eq] at h; subst h
    rw [pe_sound fm cx pts hp hpc a _ va hx ha, pe_sound fm cx pts hp hpc b _ vb hy hb]
  · cases h

theorem splitEq_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    {a b : Term} {va vb : Val} (h : splitEq pts pc a b = true) (ha : a.eval fm cx μ = .ok va) (hb : b.eval fm cx μ = .ok vb) :
    va = vb := by
  unfold splitEq at h
  rw [orL_eq] at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact valEq_sound fm cx pts hp hpc h ha hb
  · obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp h
    simp only [List.mem_filter, beq_iff_eq] at hc
    obtain ⟨hmem, hf⟩ := hc
    obtain ⟨w, hw⟩ : ∃ w, c.eval fm cx μ = .ok w := by
      rcases List.mem_append.mp hmem with hm | hm
      · exact subApps_eval fm cx a va ha c hm
      · exact subApps_eval fm cx b vb hb c hm
    have hf' : termFact pts c = some ([], .int 1) := of_decide_eq_true hf
    obtain ⟨t, x, rfl, -, -, -, hcx⟩ := fits_scalar (termFact_sound fm cx pts μ hp c _ w hf' hw)
    simp only [Bool.and_eq_true] at hcs
    have ext : ∀ bb, (x % 2 == 1) = bb → ∀ p ∈ (c, bb) :: pc,
        ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2 := by
      intro bb hbb p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨_, x, hw, by rw [tileD_tile]; exact hcx, hbb⟩
      · exact hpc p hp'
    cases hx : (x % 2 == 1)
    · exact valEq_sound fm cx pts hp (ext false hx) hcs.2 ha hb
    · exact valEq_sound fm cx pts hp (ext true hx) hcs.1 ha hb

theorem interp_inj (sg : Bool) (w x y : Nat) (hx : x < 2 ^ w) (hy : y < 2 ^ w) (h : interp sg w x = interp sg w y) :
    x = y := by
  unfold interp at h
  cases sg
  · simp at h; omega
  · simp only [ite_true, toSigned] at h
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hx hy; omega
    · have e1 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
      have e3 : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
        rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]; simp [Nat.mul_comm]
      split at h <;> split at h <;> omega

theorem fits_scalar_ext {va vb : Val} {e : ElemTy} (ha : Fits va ([], e)) (hb : Fits vb ([], e))
    (h : va.tileD.lanes[0]! = vb.tileD.lanes[0]!) : va = vb := by
  obtain ⟨ta, rfl, sa, ea, za, -⟩ := ha
  obtain ⟨tb, rfl, sb, eb, zb, -⟩ := hb
  simp only [numel, List.foldl_nil] at za zb
  simp only [tileD_tile] at h
  rcases ta with ⟨sha, ela, la⟩
  rcases tb with ⟨shb, elb, lb⟩
  simp only at sa ea za sb eb zb h
  subst sa ea sb eb
  have : la = lb := by
    apply Array.ext (by omega)
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rw [← getElem!_pos la 0 h1, ← getElem!_pos lb 0 h2, h]
  rw [this]

/-- The condition bit of `cmpi` on two one-lane operands. -/
theorem cmpi_scalar (fm : FloatModel) (op : Op) (h : op.short = "cmpi") (ta tb : Tile) (rs : List Val)
    (ha : ta.lanes.size = 1) (hb : tb.lanes.size = 1) (xa xb : Nat) (hxa : ta.lanes[0]! = .v xa) (hxb : tb.lanes[0]! = .v xb)
    (hr : pureStep fm op [.tile ta, .tile tb] = .ok rs) :
    condBit (rs.getD 0 default).tileD = .ok (if cmpPred ((enumV op "comparison_predicate").getD "")
      (interp (isSigned op) ta.elem.width xa) (interp (isSigned op) ta.elem.width xb) then 1 else 0) := by
  simp only [pureStep, h, asTile, tyTile, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile, pure,
    Except.pure, bind, Except.bind, Except.ok.injEq] at hr
  subst hr
  have h0a : ta.lanes[0] = .v xa := by rw [← getElem!_pos ta.lanes 0 (by omega)]; exact hxa
  have h0b : tb.lanes[0] = .v xb := by rw [← getElem!_pos tb.lanes 0 (by omega)]; exact hxb
  simp only [List.getD_cons_zero, tileD_tile]
  apply condBit_one
  · simp [zipLanes, Array.size_zip, ha, hb]
  · rw [getElem!_pos _ 0 (by simp [zipLanes, Array.size_zip, ha, hb])]
    simp only [List.getD_cons_zero, tileD_tile, zipLanes, Array.getElem_map, Array.getElem_zip, h0a, h0b, lift2]

theorem eqFact_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2)
    {a b : Term} {va vb : Val} (h : eqFact pts pc a b = true) (ha : a.eval fm cx μ = .ok va) (hb : b.eval fm cx μ = .ok vb) :
    va = vb := by
  obtain ⟨p, hp', hpp⟩ := List.any_eq_true.mp h
  rcases p with ⟨t, bb⟩
  rw [Bool.and_eq_true] at hpp
  obtain ⟨hbb, ht⟩ := hpp
  simp only at hbb; subst hbb
  match t, ht with
  | .app s [x, y] 1 0, ht =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hs, hpred⟩, rfl, rfl⟩, hw⟩ := ht
    obtain ⟨wa, wb, hfa, hfb, hww⟩ : ∃ wa wb, termFact pts x = some ([], .int wa) ∧ termFact pts y = some ([], .int wb) ∧ wa = wb := by
      revert hw
      cases h1 : termFact pts x with
      | none => simp
      | some f1 =>
        cases h2 : termFact pts y with
        | none => simp
        | some f2 =>
          match f1, f2 with
          | ([], .int w1), ([], .int w2) => intro hw; exact ⟨w1, w2, rfl, rfl, by simpa using hw⟩
          | ([], .int _), ([], .float _) => simp
          | ([], .int _), ([], .ptr _ _) => simp
          | ([], .int _), (_ :: _, _) => simp
          | ([], .float _), _ => simp
          | ([], .ptr _ _), _ => simp
          | (_ :: _, _), _ => simp
    subst hww
    have fa := termFact_sound fm cx pts μ hp x _ va hfa ha
    have fb := termFact_sound fm cx pts μ hp y _ vb hfb hb
    obtain ⟨v, bit, hv, hc, hbit⟩ := hpc _ hp'
    obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
    have hv' := eval_app_eq (k := 0) h1 h2 h3
    rw [hv] at hv'; cases hv'
    obtain ⟨va', vb', rfl, ea, eb⟩ := evalList2 h1
    rw [ha] at ea; cases ea; rw [hb] at eb; cases eb
    obtain ⟨ta, xa, rfl, hea, hsa, hla, -⟩ := fits_scalar fa
    obtain ⟨tb, xb, rfl, -, hsb, hlb, -⟩ := fits_scalar fb
    have hc2 := cmpi_scalar fm s.toOp hs ta tb rs hsa hsb xa xb hla hlb h2
    rw [hc] at hc2; cases hc2
    rw [hpred] at hbit
    simp only [cmpPred] at hbit
    split at hbit
    · rename_i heq
      simp only [beq_iff_eq] at heq
      have bxa : xa < 2 ^ wa := by
        obtain ⟨t1, e1, -, -, -, l1⟩ := fa
        cases e1
        obtain ⟨z, hz, hb'⟩ := l1 0 (by omega)
        rw [← getElem!_pos ta.lanes 0 (by omega), hla] at hz; cases hz; exact hb' wa rfl
      have bxb : xb < 2 ^ wa := by
        obtain ⟨t1, e1, -, -, -, l1⟩ := fb
        cases e1
        obtain ⟨z, hz, hb'⟩ := l1 0 (by omega)
        rw [← getElem!_pos tb.lanes 0 (by omega), hlb] at hz; cases hz; exact hb' wa rfl
      rw [hea] at heq
      have := interp_inj _ _ _ _ bxa bxb heq
      subst this
      exact fits_scalar_ext fa fb (by simp only [tileD_tile, hla, hlb])
    · simp at hbit

theorem evalList_cons_ok {fm cx μ} {t : Term} {ts : List Term} {vs : List Val}
    (h : Term.evalList fm cx μ (t :: ts) = .ok vs) :
    ∃ v vs', vs = v :: vs' ∧ t.eval fm cx μ = .ok v ∧ Term.evalList fm cx μ ts = .ok vs' := by
  simp only [Term.evalList, bind, Except.bind] at h
  cases ht : t.eval fm cx μ with
  | error e => rw [ht] at h; cases h
  | ok v =>
    rw [ht] at h
    cases hts : Term.evalList fm cx μ ts with
    | error e => rw [hts] at h; cases h
    | ok vs' =>
      rw [hts] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨v, vs', h.symm, rfl, rfl⟩

/-- A relation on terms that only relates terms with equal values (under valid path facts). -/
def RelSound (μ : Nat → Val) (r : List (Term × Bool) → Term → Term → Bool) : Prop :=
  ∀ pc, (∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) →
    ∀ a b va vb, r pc a b = true → a.eval fm cx μ = .ok va → b.eval fm cx μ = .ok vb → va = vb

theorem evalList_zip_rel {μ : Nat → Val} {r : List (Term × Bool) → Term → Term → Bool} (hr : RelSound fm cx μ r)
    {pc : List (Term × Bool)} (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) :
    ∀ (as bs : List Term) (vas vbs : List Val), as.length = bs.length → (as.zip bs).all (fun p => r pc p.1 p.2) = true →
      Term.evalList fm cx μ as = .ok vas → Term.evalList fm cx μ bs = .ok vbs → vas = vbs
  | [], [], vas, vbs, _, _, ha, hb => by
    simp only [Term.evalList, pure, Except.pure, Except.ok.injEq] at ha hb; rw [← ha, ← hb]
  | a :: as, b :: bs, vas, vbs, hl, h, ha, hb => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v1, w1, rfl, ea, ea'⟩ := evalList_cons_ok ha
    obtain ⟨v2, w2, rfl, eb, eb'⟩ := evalList_cons_ok hb
    rw [hr pc hpc a b v1 v2 h.1 ea eb, evalList_zip_rel hr hpc as bs w1 w2 (by simpa using hl) h.2 ea' eb']
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl

theorem congrEq_sound {μ : Nat → Val} {r : List (Term × Bool) → Term → Term → Bool} (hr : RelSound fm cx μ r) :
    RelSound fm cx μ (congrEq r) := by
  intro pc hpc a b va vb h ha hb
  unfold congrEq at h
  split at h
  · rename_i s as n k s' bs n' k'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, hl⟩, hall⟩ := h
    obtain ⟨vas, rs, e1, e2, e3⟩ := eval_app_ok ha
    obtain ⟨vbs, rs', e1', e2', e3'⟩ := eval_app_ok hb
    have := evalList_zip_rel fm cx hr hpc as bs vas vbs hl hall e1 e1'
    subst this
    rw [e2] at e2'; cases e2'
    have h1 := eval_app_eq (k := k) e1 e2 e3
    rw [ha] at h1; cases h1
    have h2 := eval_app_eq (k := k) e1' e2 e3'
    rw [hb] at h2; cases h2; rfl
  · cases h

theorem selEqR_sound {μ : Nat → Val} (hp : PF pts μ) {r : List (Term × Bool) → Term → Term → Bool}
    (hr : RelSound fm cx μ r) : RelSound fm cx μ (selEqR pts r) := by
  intro pc hpc a b va vb h ha hb
  unfold selEqR at h
  split at h
  · rename_i s c x y
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, hfc⟩, h1⟩, h2⟩ := h
    obtain ⟨vs, rs, e1, e2, e3⟩ := eval_app_ok ha
    have hv' := eval_app_eq (k := 0) e1 e2 e3
    rw [ha] at hv'; cases hv'
    obtain ⟨vc, r1, rfl, ec, er1⟩ := evalList_cons_ok e1
    obtain ⟨vx, vy, rfl, ex, ey⟩ := evalList2 er1
    obtain ⟨t, bit, rfl, -, -, -, hcb⟩ := fits_scalar (termFact_sound fm cx pts μ hp c _ vc hfc ec)
    rw [pureStep_select_decided fm s.toOp hs _ vx vy bit (by rw [tileD_tile]; exact hcb)] at e2
    cases e2
    have ext : ∀ bb, (bit % 2 == 1) = bb → ∀ p ∈ (c, bb) :: pc,
        ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2 := by
      intro bb hbb p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨_, bit, ec, by rw [tileD_tile]; exact hcb, hbb⟩
      · exact hpc p hp'
    cases hb' : (bit % 2 == 1)
    · simp only [List.getD_cons_zero, Bool.false_eq_true, ite_false]
      exact hr _ (ext false hb') y b vy vb h2 ey hb
    · simp only [List.getD_cons_zero, ite_true]
      exact hr _ (ext true hb') x b vx vb h1 ex hb
  · cases h

/-- Symbolic equality is sound: both sides evaluate to the same value. -/
theorem seq_sound {μ : Nat → Val} (hp : PF pts μ) : ∀ f, RelSound fm cx μ (seq pts f) := by
  intro f
  induction f with
  | zero =>
    intro pc hpc a b va vb h ha hb
    simp only [seq, orL_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · rw [ha] at hb; cases hb; rfl
    · exact valEq_sound fm cx pts hp hpc h ha hb
  | succ f ih =>
    intro pc hpc a b va vb h ha hb
    simp only [seq, orL_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h | h | h | h | h | h
    · rw [ha] at hb; cases hb; rfl
    · exact valEq_sound fm cx pts hp hpc h ha hb
    · exact eqFact_sound fm cx pts hp hpc h ha hb
    · exact (eqFact_sound fm cx pts hp hpc h hb ha).symm
    · exact congrEq_sound fm cx ih pc hpc a b va vb h ha hb
    · exact selEqR_sound fm cx pts hp ih pc hpc a b va vb h ha hb
    · exact (selEqR_sound fm cx pts hp ih pc hpc b a vb va h hb ha).symm

theorem argsEq_sound {μ : Nat → Val} {pc : List (Term × Bool)} (hp : PF pts μ)
    (hpc : ∀ p ∈ pc, ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) :
    ∀ (ts1 ts2 : List Term) (vs1 vs2 : List Val), argsEq pts pc ts1 ts2 = true →
      Term.evalList fm cx μ ts1 = .ok vs1 → Term.evalList fm cx μ ts2 = .ok vs2 → vs1 = vs2
  | [], [], vs1, vs2, _, h1, h2 => by
    simp only [Term.evalList, pure, Except.pure, Except.ok.injEq] at h1 h2; rw [← h1, ← h2]
  | a :: as, b :: bs, vs1, vs2, h, h1, h2 => by
    simp only [argsEq, orL_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hrest⟩ := h
    simp only [Term.evalList, bind, Except.bind] at h1 h2
    cases ha : a.eval fm cx μ with
    | error e => rw [ha] at h1; cases h1
    | ok va =>
      cases hb : b.eval fm cx μ with
      | error e => rw [hb] at h2; cases h2
      | ok vb =>
        rw [ha] at h1; rw [hb] at h2
        cases has : Term.evalList fm cx μ as with
        | error e => rw [has] at h1; cases h1
        | ok ws1 =>
          cases hbs : Term.evalList fm cx μ bs with
          | error e => rw [hbs] at h2; cases h2
          | ok ws2 =>
            rw [has] at h1; rw [hbs] at h2
            simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
            subst h1 h2
            have e1 : va = vb := by
              rcases hab with rfl | hs | hs
              · rw [ha] at hb; cases hb; rfl
              · exact splitEq_sound fm cx pts hp hpc hs ha hb
              · exact seq_sound fm cx pts hp 6 pc hpc a b va vb hs ha hb
            rw [e1, argsEq_sound hp hpc as bs ws1 ws2 hrest has hbs]
  | [], _ :: _, _, _, h, _, _ => by simp [argsEq] at h
  | _ :: _, [], _, _, h, _, _ => by simp [argsEq] at h

/-- `n` iterations of a loop body from induction value `i`. -/
def iterL (body : Int → List Val → M (SCtrl × List Val)) : Int → Nat → List Val → M (List Val)
  | _, 0, cs => pure cs
  | i, n + 1, cs => Eff.tick fun _ => do
    let (c, vs) ← body i cs
    match c with
    | .cont => iterL body (i + 1) n vs
    | _ => liftM (ub "for body must end with continue" : PM (List Val))

/-- A unit-step `for` whose upper bound does not exceed the maximum value runs `hi - lo`
iterations, given enough fuel; the wraparound check never fires. -/
theorem loopIter_iterL (body : Int → List Val → M (SCtrl × List Val)) (hi maxv : Int) (hm : hi ≤ maxv) :
    ∀ (n : Nat) (lo : Int) (N : Nat) (cs : List Val), n = (hi - lo).toNat → n < N →
      loopIter body 1 hi maxv N lo cs = iterL body lo n cs := by
  intro n
  induction n with
  | zero =>
    intro lo N cs hn hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    simp only [loopIter, iterL, show lo ≥ hi by omega, ite_true]
  | succ n ih =>
    intro lo N cs hn hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    simp only [loopIter, iterL, show ¬ (lo ≥ hi) by omega, ite_false]
    congr 1
    funext u
    congr 1
    funext r
    obtain ⟨c, vs⟩ := r
    simp only
    cases c with
    | cont =>
      simp only [show ¬ (lo + 1 > maxv) by omega, ite_false]
      rw [ih (lo + 1) N' vs (by omega) (by omega)]
    | _ => rfl

theorem handle_tick (o : Oracle) (k : Unit → Eff α) (s : HS) : handle o (Eff.tick k) s = handle o (k ()) s := rfl

/-- Splitting an iteration sequence. -/
theorem iterL_split (o : Oracle) (body : Int → List Val → M (SCtrl × List Val)) :
    ∀ (a c : Nat) (i : Int) (cs : List Val) (s : HS),
      handle o (iterL body i (a + c) cs) s = handle o (iterL body i a cs >>= fun cs' => iterL body (i + a) c cs') s := by
  intro a
  induction a with
  | zero => intro c i cs s; simp [iterL, handle_bind]; rfl
  | succ a ih =>
    intro c i cs s
    rw [show a + 1 + c = (a + c) + 1 by omega]
    simp only [iterL]
    rw [handle_bind, handle_tick, handle_tick, handle_bind, handle_bind]
    split
    · rename_i r s' hr
      obtain ⟨cc, vs⟩ := r
      simp only
      cases cc with
      | cont =>
        simp only
        rw [ih c (i + 1) vs s', handle_bind, show i + 1 + (a : Int) = i + ((a + 1 : Nat) : Int) by omega]
      | _ =>
        simp only
        rw [handle_lift]; rfl
    · rfl

/-- Bodies that agree (whenever the reference one completes) on every iteration of the range give
the same execution. -/
theorem iterL_congr (o : Oracle) (bP bQ : Int → List Val → M (SCtrl × List Val)) :
    ∀ (n : Nat) (i : Int), (∀ j cs st, i ≤ j → j < i + n → Ok (handle o (bP j cs) st) →
        handle o (bQ j cs) st = handle o (bP j cs) st) →
      ∀ cs st, Ok (handle o (iterL bP i n cs) st) → handle o (iterL bQ i n cs) st = handle o (iterL bP i n cs) st := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro i hb cs st hok
    simp only [iterL] at hok ⊢
    rw [handle_tick] at hok ⊢
    rw [handle_tick]
    obtain ⟨r, st', h1, h2⟩ := ok_bind hok
    rw [handle_bind, handle_bind, hb i cs st (Int.le_refl _) (by omega) ⟨r, by rw [h1]⟩, h1]
    obtain ⟨cc, vs⟩ := r
    simp only at h2 ⊢
    cases cc with
    | cont =>
      exact ih (i + 1) (fun j cs' st'' h1 h2 hok' => hb j cs' st'' (by omega) (by omega) hok') vs st' h2
    | _ => rfl

theorem scalarBits_one {t : Tile} {z : Nat} (what : String) (hs : t.lanes.size = 1) (hz : t.lanes[0]! = .v z) :
    scalarBits what t = .ok z := by
  have hnp : t.lanes.any (fun a => a.isPoison) 0 1 = false := by
    rw [← hs, show (fun a : Lane => a.isPoison) = Lane.isPoison from rfl, Array.any_eq_false]
    intro i hi
    have : i = 0 := by omega
    subst this
    rw [← getElem!_pos t.lanes 0 hi, hz]; simp [Lane.isPoison]
  have hz' : t.lanes[0]'(by omega) = .v z := by rw [← getElem!_pos t.lanes 0 (by omega)]; exact hz
  simp [scalarBits, noPoison, hnp, hz', Lane.bits, bind, Except.bind, pure, Except.pure, hs]

theorem forBounds_scalar (u : Bool) (ta tb tc : Tile) (w xa xb xc : Nat) (he : ta.elem = .int w)
    (ha : ta.lanes.size = 1) (hb : tb.lanes.size = 1) (hc : tc.lanes.size = 1)
    (hxa : ta.lanes[0]! = .v xa) (hxb : tb.lanes[0]! = .v xb) (hxc : tc.lanes[0]! = .v xc)
    (hpos : 0 < toSigned w xc) :
    forBounds u (.tile ta) (.tile tb) (.tile tc) = .ok (.int w, interp (!u) w xa, interp (!u) w xb, toSigned w xc,
      (if u then 2 ^ w - 1 else 2 ^ (w - 1) - 1 : Int), ((interp (!u) w xb - interp (!u) w xa) / toSigned w xc).toNat + 2) := by
  simp only [forBounds, asTile, tileD_tile, pure_bind, scalarBits_one _ ha hxa, scalarBits_one _ hb hxb,
    scalarBits_one _ hc hxc, bind, Except.bind, he, ElemTy.width, show ¬ (toSigned w xc ≤ 0) by omega, if_false,
    pure, Except.pure]

theorem interp_ofInt (sg : Bool) (w : Nat) (hw : 1 ≤ w) (j : Int)
    (hlo : (if sg then -(2 ^ (w - 1) : Int) else 0) ≤ j) (hhi : j ≤ (if sg then 2 ^ (w - 1) - 1 else 2 ^ w - 1 : Int)) :
    interp sg w (ofInt w j) = j := by
  have e3 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, Int.pow_succ]; simp [Int.mul_comm]
  have hp : (0 : Int) < 2 ^ (w - 1) := by exact_mod_cast Nat.two_pow_pos (w - 1)
  unfold interp ofInt
  cases sg
  · simp only [Bool.false_eq_true, ite_false] at hlo hhi ⊢
    rw [Int.emod_eq_of_lt hlo (by omega)]; simp; omega
  · simp only [ite_true] at hlo hhi ⊢
    unfold toSigned
    by_cases hj : 0 ≤ j
    · rw [Int.emod_eq_of_lt hj (by omega)]
      have : ¬ (j.toNat ≥ 2 ^ (w - 1)) := by
        have : j < (2 : Int) ^ (w - 1) := by omega
        intro h; have h' : ((2 ^ (w - 1) : Nat) : Int) ≤ (j.toNat : Int) := by exact_mod_cast h
        rw [Int.toNat_of_nonneg hj] at h'; push_cast at h'; omega
      rw [if_neg this]; exact Int.toNat_of_nonneg hj
    · have hm : j % (2 : Int) ^ w = j + 2 ^ w := by
        rw [← Int.add_emod_right j ((2 : Int) ^ w)]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]
      have hnn : 0 ≤ j + 2 ^ w := by omega
      have : (j + 2 ^ w).toNat ≥ 2 ^ (w - 1) := by
        have h' : ((j + 2 ^ w).toNat : Int) = j + 2 ^ w := Int.toNat_of_nonneg hnn
        have : ((2 ^ (w - 1) : Nat) : Int) ≤ ((j + 2 ^ w).toNat : Int) := by rw [h']; push_cast; omega
        exact_mod_cast this
      rw [if_pos this, Int.toNat_of_nonneg hnn]
      omega

theorem interp_range (sg : Bool) (w x : Nat) (hw : 1 ≤ w) (hx : x < 2 ^ w) :
    (if sg then -(2 ^ (w - 1) : Int) else 0) ≤ interp sg w x ∧ interp sg w x ≤ (if sg then 2 ^ (w - 1) - 1 else 2 ^ w - 1 : Int) := by
  have e3 : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]; simp [Nat.mul_comm]
  have e1 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have e2 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by norm_cast
  unfold interp
  cases sg
  · simp; omega
  · simp only [if_true, toSigned]
    split <;> omega

theorem minmax_scalar (fm : FloatModel) (op : Op) (nm : String) (h : op.short = nm) (hnm : nm = "mini" ∨ nm = "maxi")
    (ta tb : Tile) (xa xb : Nat) (ha : ta.lanes.size = 1) (hb : tb.lanes.size = 1)
    (hxa : ta.lanes[0]! = .v xa) (hxb : tb.lanes[0]! = .v xb) (rs : List Val)
    (hr : pureStep fm op [.tile ta, .tile tb] = .ok rs) :
    ∃ t, rs.getD 0 default = .tile t ∧ t.shape = ta.shape ∧ t.elem = ta.elem ∧ t.lanes.size = 1 ∧
      t.lanes[0]! = .v (if (nm == "mini") == (interp (isSigned op) ta.elem.width xa ≤ interp (isSigned op) ta.elem.width xb)
        then xa else xb) := by
  have h0a : ta.lanes[0] = .v xa := by rw [← getElem!_pos ta.lanes 0 (by omega)]; exact hxa
  have h0b : tb.lanes[0] = .v xb := by rw [← getElem!_pos tb.lanes 0 (by omega)]; exact hxb
  rcases hnm with rfl | rfl <;>
  · simp only [pureStep, h, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, tileD_tile, pure,
      Except.pure, bind, Except.bind, Except.ok.injEq] at hr
    subst hr
    refine ⟨_, rfl, rfl, rfl, by simp [zipLanes, Array.size_zip, ha, hb], ?_⟩
    rw [getElem!_pos _ 0 (by simp [zipLanes, Array.size_zip, ha, hb])]
    simp only [zipLanes, Array.getElem_map, Array.getElem_zip, h0a, h0b, lift2]

theorem iterL_len (o : Oracle) (m : Nat) (X : Int → List Val → M (SCtrl × List Val)) (i : Int) (c : Nat)
    (cs : List Val) (st : HS)
    (hok : Ok (handle o (iterL (fun j carried => if carried.length = m then X j carried else .fail (.ub "loop arity"))
      i (c + 1) cs) st)) : cs.length = m := by
  by_cases hne : cs.length = m
  · exact hne
  exfalso
  simp only [iterL] at hok
  rw [handle_tick] at hok
  obtain ⟨_, _, h1, -⟩ := ok_bind hok
  simp only [hne, ite_false] at h1
  simp [handle] at h1

theorem forBounds_pos (u : Bool) (ta tb tc : Tile) (w xa xb xc : Nat) (he : ta.elem = .int w)
    (ha : ta.lanes.size = 1) (hb : tb.lanes.size = 1) (hc : tc.lanes.size = 1)
    (hxa : ta.lanes[0]! = .v xa) (hxb : tb.lanes[0]! = .v xb) (hxc : tc.lanes[0]! = .v xc) {r}
    (h : forBounds u (.tile ta) (.tile tb) (.tile tc) = .ok r) : 0 < toSigned w xc := by
  by_cases hp : 0 < toSigned w xc
  · exact hp
  exfalso
  simp only [forBounds, asTile, tileD_tile, bind, Except.bind, pure, Except.pure, scalarBits_one _ ha hxa,
    scalarBits_one _ hb hxb, scalarBits_one _ hc hxc, he, ElemTy.width, show toSigned w xc ≤ 0 by omega, if_true] at h
  simp [ub] at h

theorem isMinMaxOf_eq {nm : String} {u : Bool} {t K H : Term} (h : isMinMaxOf nm u t K H = true) :
    ∃ s, t = .app s [K, H] 1 0 ∧ s.toOp.short = nm ∧ isSigned s.toOp = !u := by
  unfold isMinMaxOf at h
  split at h
  · rename_i s a b
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h
    exact ⟨s, rfl, h1, h2⟩
  · cases h

/-- The value of `mini`/`maxi` of two scalar terms, as a fitting scalar with known bits. -/
theorem minmax_eval {μ : Nat → Val} {s : Sig} {K H : Term} {nm : String} (hnm : nm = "mini" ∨ nm = "maxi")
    (hs : s.toOp.short = nm) {v vK vH : Val} {w : Nat}
    (hv : (Term.app s [K, H] 1 0).eval fm cx μ = .ok v) (hK : K.eval fm cx μ = .ok vK) (hH : H.eval fm cx μ = .ok vH)
    (fK : Fits vK ([], .int w)) (fH : Fits vH ([], .int w)) :
    ∃ t xk xh, v = .tile t ∧ Fits v ([], .int w) ∧ t.elem = .int w ∧ t.lanes.size = 1 ∧
      vK.tileD.lanes[0]! = .v xk ∧ vH.tileD.lanes[0]! = .v xh ∧
      t.lanes[0]! = .v (if (nm == "mini") == (interp (isSigned s.toOp) w xk ≤ interp (isSigned s.toOp) w xh) then xk else xh) := by
  obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
  have hv' := eval_app_eq (k := 0) h1 h2 h3
  rw [hv] at hv'; cases hv'
  obtain ⟨va, vb, rfl, ea, eb⟩ := evalList2 h1
  rw [hK] at ea; cases ea; rw [hH] at eb; cases eb
  obtain ⟨tk, xk, rfl, hek, hsk, hlk, -⟩ := fits_scalar fK
  obtain ⟨th, xh, rfl, -, hsh, hlh, -⟩ := fits_scalar fH
  obtain ⟨t, ht, hsh', he, hsz, hl⟩ := minmax_scalar fm s.toOp nm hs hnm tk th xk xh hsk hsh hlk hlh rs h2
  have bk : xk < 2 ^ w := by
    obtain ⟨t1, e1, -, -, -, l1⟩ := fK; cases e1
    obtain ⟨z, hz, hb'⟩ := l1 0 (by omega)
    rw [← getElem!_pos tk.lanes 0 (by omega), hlk] at hz; cases hz; exact hb' w rfl
  have bh : xh < 2 ^ w := by
    obtain ⟨t1, e1, -, -, -, l1⟩ := fH; cases e1
    obtain ⟨z, hz, hb'⟩ := l1 0 (by omega)
    rw [← getElem!_pos th.lanes 0 (by omega), hlh] at hz; cases hz; exact hb' w rfl
  refine ⟨t, xk, xh, ht, ?_, by rw [he, hek], hsz, by rw [tileD_tile]; exact hlk, by rw [tileD_tile]; exact hlh, ?_⟩
  · rw [ht]
    refine ⟨t, rfl, ?_, by rw [he, hek], by simp [numel, hsz], fun i hi => ?_⟩
    · obtain ⟨_, e1, s1, -⟩ := fK; cases e1; rw [hsh']; exact s1
    · have : i = 0 := by omega
      subst this
      refine ⟨_, by rw [← getElem!_pos t.lanes 0 hi, hl], fun w' hw' => ?_⟩
      cases hw'
      split <;> assumption
  · rw [hl, hek]; rfl

theorem handle_bind_congr {t t' : Eff α} {f : α → Eff β} {s : HS} (h : handle o t s = handle o t' s) :
    handle o (t >>= f) s = handle o (t' >>= f) s := by
  rw [handle_bind, handle_bind, h]

theorem handle_bind_assoc (t : Eff α) (f : α → Eff β) (g : β → Eff γ) (s : HS) :
    handle o ((t >>= f) >>= g) s = handle o (t >>= fun x => f x >>= g) s := by
  rw [handle_bind, handle_bind, handle_bind]
  cases handle o t s with
  | mk r s' =>
    cases r with
    | ok a => simp only; rw [handle_bind]
    | error e => rfl

theorem fits_bits {v : Val} {w x : Nat} (hf : Fits v ([], .int w)) (hl : v.tileD.lanes[0]! = .v x) : x < 2 ^ w := by
  obtain ⟨t, rfl, -, -, hs, l1⟩ := hf
  simp only [numel, List.foldl_nil] at hs
  obtain ⟨z, hz, hb⟩ := l1 0 (by omega)
  rw [tileD_tile, getElem!_pos t.lanes 0 (by omega), hz] at hl; cases hl; exact hb w rfl

theorem splitRule_sound (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool)
    (hrec : ∀ P Q nx pc D, rec P Q nx pc D = true → Sound fm cx o pts P Q nx pc D)
    (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term)
    (h : splitRule pts rec P Q nx pc D = true) : Sound fm cx o pts P Q nx pc D := by
  rcases P with ⟨tP, mP⟩
  rcases Q with ⟨tQ, mQ⟩
  unfold splitRule at h
  simp only at h
  split at h
  · rename_i u lb ub stb init iv body res n k u1 lb1 ub1 st1 init1 iv1 body1 res1 n1 u2 lb2 ub2 st2 init2 iv2 body2 res2 n2 kQ
    split at h
    · rename_i sc ka _
      generalize hbody : body = bodyT at h ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨h, h34⟩ := h
      obtain ⟨h, h33⟩ := h
      obtain ⟨h, h32⟩ := h
      obtain ⟨h, h31⟩ := h
      obtain ⟨h, h30⟩ := h
      obtain ⟨h, h29⟩ := h
      obtain ⟨h, h28⟩ := h
      obtain ⟨h, h27⟩ := h
      obtain ⟨h, h26⟩ := h
      obtain ⟨h, h25⟩ := h
      obtain ⟨h, h24⟩ := h
      obtain ⟨h, h23⟩ := h
      obtain ⟨h, h22⟩ := h
      obtain ⟨h, h21⟩ := h
      obtain ⟨h, h20⟩ := h
      obtain ⟨h, h19⟩ := h
      obtain ⟨h, h18⟩ := h
      obtain ⟨h, h17⟩ := h
      obtain ⟨h, h16⟩ := h
      obtain ⟨h, h15⟩ := h
      obtain ⟨h, h14⟩ := h
      obtain ⟨h, h13⟩ := h
      obtain ⟨h, h12⟩ := h
      obtain ⟨h, h11⟩ := h
      obtain ⟨h, h10⟩ := h
      obtain ⟨h, h9⟩ := h
      obtain ⟨h, h8⟩ := h
      obtain ⟨h, h7⟩ := h
      obtain ⟨h, h6⟩ := h
      obtain ⟨h, h5⟩ := h
      obtain ⟨h1, h4⟩ := h
      generalize hKt : bindT mP iv (atoms nx (init.length + 1)) ka = Kt at h4 h6 h26 h29 h32 h33
      generalize hpr : (enumV sc.toOp "comparison_predicate").getD "" = pred at h12 h32 h33
      subst u1 u2 n1 n2
      obtain ⟨w, hw⟩ : ∃ w, boundElem (mP lb) = .int w := by
        revert h7; cases boundElem (mP lb) <;> simp [isIntE]
      rw [hw] at h6 h8 h9 h10 h11
      simp only [ElemTy.width] at h8
      intro μ νP νQ hinv st hok
      have fLo := termFact_sound fm cx pts μ hinv.hp _ _ _ h9 (show (mP lb).eval fm cx μ = .ok (νP lb) from hinv.aP lb)
      have fHi := termFact_sound fm cx pts μ hinv.hp _ _ _ h10 (show (mP ub).eval fm cx μ = .ok (νP ub) from hinv.aP ub)
      have fSt := termFact_sound fm cx pts μ hinv.hp _ _ _ h11 (show (mP stb).eval fm cx μ = .ok (νP stb) from hinv.aP stb)
      obtain ⟨tlo, xlo, elo, helo, hslo, hllo, -⟩ := fits_scalar fLo
      obtain ⟨thi, xhi, ehi, -, hshi, hlhi, -⟩ := fits_scalar fHi
      obtain ⟨tst, xst, est, -, hsst, hlst, -⟩ := fits_scalar fSt
      have bxlo := fits_bits fLo (by rw [elo, tileD_tile]; exact hllo)
      have bxhi := fits_bits fHi (by rw [ehi, tileD_tile]; exact hlhi)
      obtain ⟨smin, hmin, hsmin, hsgmin⟩ := isMinMaxOf_eq h26
      have evQub1 : (mQ ub1).eval fm cx μ = .ok (νQ ub1) := hinv.aQ ub1
      rw [hmin] at evQub1
      obtain ⟨vs0, rs0, e1, -, -⟩ := eval_app_ok evQub1
      obtain ⟨vK, vH, -, evK, evH⟩ := evalList2 e1
      rw [show (mP ub).eval fm cx μ = .ok (νP ub) from hinv.aP ub] at evH; cases evH
      have fK := termFact_sound fm cx pts μ hinv.hp _ _ _ h6 evK
      obtain ⟨tm, xk, xh, hvm, -, hem, hsm, hlk, hlh, hlm⟩ :=
        minmax_eval fm cx (Or.inl rfl) hsmin evQub1 evK (show (mP ub).eval fm cx μ = .ok (νP ub) from hinv.aP ub) fK fHi
      rw [ehi, tileD_tile, hlhi] at hlh; cases hlh
      have bxk := fits_bits fK hlk
      -- P's bounds
      have cl : ∀ t : Term, t.closed = true → ∀ v, t.eval fm cx μ = .ok v → t.eval execModel ⟨0, 1⟩ (fun _ => default) = .ok v := by
        intro t hc v hv; rw [← eval_closed fm execModel cx ⟨0, 1⟩ μ (fun _ => default) t hc]; exact hv
      simp only [unitStep, cl _ h20 _ (hinv.aP lb), cl _ h21 _ (hinv.aP ub), cl _ h22 _ (hinv.aP stb)] at h23
      simp only [show νP lb = _ from elo, show νP ub = _ from ehi, show νP stb = _ from est] at h23
      cases hfb : forBounds u (.tile tlo) (.tile thi) (.tile tst) with
      | error e => rw [hfb] at h23; cases h23
      | ok r =>
        have hpos := forBounds_pos u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hfb
        rw [forBounds_scalar u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hpos] at hfb
        cases hfb
        rw [forBounds_scalar u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hpos] at h23
        simp only [decide_eq_true_eq] at h23
        obtain ⟨hstp, hhm⟩ := h23
        rw [hsgmin] at hlm
        have vlb1 : νQ lb1 = νP lb := agree_eval fm cx hinv.aQ (a := lb1)
          (by show (mQ lb1).eval fm cx μ = _; rw [h24]; exact hinv.aP lb)
        have vst1 : νQ st1 = νP stb := agree_eval fm cx hinv.aQ (a := st1)
          (by show (mQ st1).eval fm cx μ = _; rw [h25]; exact hinv.aP stb)
        have hfb1 := forBounds_scalar u tlo tm tst w xlo _ xst helo hslo hsm hsst hllo hlm hlst hpos
        change Ok (handle o (exec fm cx (.loop u lb ub stb init iv bodyT res n k) νP) st) at hok
        show handle o (exec fm cx (.loop u lb1 ub1 st1 init1 iv1 body1 res1 n
          (.loop u lb2 ub2 st2 init2 iv2 body2 res2 n kQ)) νQ) st = _
        simp only [exec, AEnv.get] at hok ⊢
        rw [elo, ehi, est] at hok
        rw [vlb1, hvm, vst1, elo, est]
        rw [handle_bind, handle_lift, forBounds_scalar u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hpos] at hok
        rw [handle_bind, handle_lift, hfb1]
        conv => rhs; rw [ehi, handle_bind, handle_lift,
          forBounds_scalar u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hpos]
        simp only at hok ⊢
        rw [hstp] at hok ⊢
        simp only [Int.ediv_one] at hok ⊢
        have hmn : interp (!u) w (if (("mini" == "mini") == decide (interp (!u) w xk ≤ interp (!u) w xhi)) = true then xk else xhi)
            = min (interp (!u) w xk) (interp (!u) w xhi) := by
          split <;> rename_i hc <;> simp at hc <;> omega
        rw [hmn]
        generalize hloE : interp (!u) w xlo = lo at hok ⊢
        generalize hhiE : interp (!u) w xhi = hi at hok ⊢ hhm hmn
        generalize hkE : interp (!u) w xk = kI at hok ⊢ hmn
        generalize hmxE : (if u = true then 2 ^ w - 1 else 2 ^ (w - 1) - 1 : Int) = maxv at hok ⊢ hhm
        rw [loopIter_iterL _ hi maxv hhm _ lo _ _ rfl (by omega)] at hok
        rw [loopIter_iterL _ (min kI hi) maxv (by omega) _ lo _ _ rfl (by omega)]
        conv => rhs; rw [loopIter_iterL _ hi maxv hhm _ lo _ _ rfl (by omega)]
        -- facts about K
        obtain ⟨tK, xk', eK, heK, hsK, hlK, -⟩ := fits_scalar fK
        rw [eK, tileD_tile, hlK] at hlk; cases hlk
        have hlo_rng := interp_range (!u) w xlo h8 bxlo
        rw [hloE] at hlo_rng
        -- the branch condition is a valid path fact for iterations on either side of K
        have agree : ∀ (nb : Nat) (μb : Nat → Val) (mQb : SMap) (νQb : AEnv) (bodyQ : STree) (ivQ : Nat) (bb : Bool),
            nx ≤ nb → (∀ i, i < nx → μb i = μ i) → Agree fm cx μb mQb νQb → (∀ a, (mQb a).lt nb = true) →
            rec ⟨bodyT, bindT mP iv (atoms nb (init.length + 1))⟩ ⟨bodyQ, bindT mQb ivQ (atoms nb (init.length + 1))⟩
              (nb + init.length + 1) ((.app sc [.atom nb, Kt] 1 0, bb) :: pc) D = true →
            ∀ (j : Int) (cs : List Val) (st' : HS), lo ≤ j → j < hi → cmpPred pred j kI = bb → cs.length = init.length →
              Ok (handle o (exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs))) st') →
              handle o (exec fm cx bodyQ (bindN νQb ivQ (scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs))) st' =
                handle o (exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs))) st' := by
          intro nb μb mQb νQb bodyQ ivQ bb hnb hμb hAQ hlQ hr j cs st' hj1 hj2 hcmp hcl hokb
          let cs' := scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs
          have hAPb : Agree fm cx μb mP νP := by
            intro a
            rw [eval_ext fm cx μ μb nx hμb _ (hinv.lP a)]; exact hinv.aP a
          have hlPb : ∀ a, (mP a).lt nb = true := fun a => lt_mono hnb _ (hinv.lP a)
          have hpcb : ∀ p ∈ pc, p.1.lt nb = true ∧
              ∃ v x, p.1.eval fm cx μb = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2 := by
            intro p hp'
            obtain ⟨hl, rest⟩ := hinv.hpc p hp'
            exact ⟨lt_mono hnb _ hl, by rw [eval_ext fm cx μ μb nx hμb _ hl]; exact rest⟩
          have hDb : ∀ t ∈ D, t.lt nb = true ∧ ∃ v, t.eval fm cx μb = .ok v := by
            intro t ht
            obtain ⟨hl, rest⟩ := hinv.hD t ht
            exact ⟨lt_mono hnb _ hl, by rw [eval_ext fm cx μ μb nx hμb _ hl]; exact rest⟩
          have hpfb : PF pts μb := by
            intro a e ha he
            rw [hμb a (by have := hinv.hpl; omega)]; exact hinv.hp a e ha he
          have hat := evalTo_atoms fm cx μb nb cs'
          rw [show cs'.length = init.length + 1 by simp [cs', hcl]] at hat
          have hfacts := inv_facts_extend fm cx (k := init.length + 1) cs' hpcb hDb
          have hjr : (if (!u) = true then -(2 ^ (w - 1) : Int) else 0) ≤ j ∧
              j ≤ (if (!u) = true then 2 ^ (w - 1) - 1 else 2 ^ w - 1 : Int) := by
            subst hmxE
            constructor
            · have := hlo_rng.1; omega
            · cases u <;> simp at hhm ⊢ <;> omega
          have hnew : (Term.app sc [.atom nb, Kt] 1 0).lt (nb + init.length + 1) = true ∧
              ∃ v x, (Term.app sc [.atom nb, Kt] 1 0).eval fm cx (extend μb nb cs') = .ok v ∧
                condBit v.tileD = .ok x ∧ (x % 2 == 1) = bb := by
            refine ⟨?_, ?_⟩
            · simp only [Term.lt, Term.ltList, Bool.and_eq_true, decide_eq_true_eq, and_true]
              exact ⟨by omega, lt_mono (by omega) _ h4⟩
            · have eA : (Term.atom nb).eval fm cx (extend μb nb cs') = .ok (scalarTile (.int w) (ofInt (ElemTy.int w).width j)) := by
                simp [Term.eval, extend, cs', pure, Except.pure]
              have eK' : Kt.eval fm cx (extend μb nb cs') = .ok (.tile tK) := by
                rw [eval_ext fm cx μb (extend μb nb cs') nb (extend_lt μb nb cs') _ (lt_mono hnb _ h4),
                  eval_ext fm cx μ μb nx hμb _ h4, ← eK]; exact evK
              have hinf : infNames.contains sc.toOp.short = true := by rw [h1]; decide
              obtain ⟨rs, hrs, hlen⟩ := pureStep_infallible fm sc.toOp [scalarTile (.int w) (ofInt (ElemTy.int w).width j), .tile tK] hinf
              have hel : Term.evalList fm cx (extend μb nb cs') [.atom nb, Kt] =
                  .ok [scalarTile (.int w) (ofInt (ElemTy.int w).width j), .tile tK] := by
                simp only [Term.evalList, eA, eK', bind, Except.bind, pure, Except.pure]
              have hev := eval_app_eq (k := 0) hel hrs hlen
              have hc := cmpi_scalar fm sc.toOp h1 ⟨[], .int w, #[.v (ofInt (ElemTy.int w).width j)]⟩ tK rs rfl hsK
                (ofInt (ElemTy.int w).width j) xk rfl hlK hrs
              simp only [h13, ElemTy.width] at hc
              rw [interp_ofInt (!u) w h8 j hjr.1 hjr.2, hkE, hpr, hcmp] at hc
              exact ⟨_, _, hev, hc, by cases bb <;> rfl⟩
          exact hrec _ _ _ _ _ hr (extend μb nb cs') _ _
            ⟨agree_bind iv (agree_extend fm cx cs' hAPb hlPb) hat,
             agree_bind ivQ (agree_extend fm cx cs' hAQ hlQ) hat,
             lt_bindT (fun a => lt_mono (by omega) _ (hlPb a)) iv (by
               have := atoms_lt nb (init.length + 1); simpa [Nat.add_assoc] using this),
             lt_bindT (fun a => lt_mono (by omega) _ (hlQ a)) ivQ (by
               have := atoms_lt nb (init.length + 1); simpa [Nat.add_assoc] using this),
             fun p hp' => by
               rcases List.mem_cons.mp hp' with rfl | hp'
               · exact hnew
               · simpa [Nat.add_assoc] using hfacts.1 p hp',
             by simpa [Nat.add_assoc] using hfacts.2,
             pf_ext hpfb (by have := hinv.hpl; omega) _, by have := hinv.hpl; omega⟩ st' hokb
        have hcmp1 : ∀ j, j < kI → cmpPred pred j kI = (pred == "less_than") := by
          intro j hj
          rcases Bool.or_eq_true_iff.mp h12 with hp' | hp' <;> simp only [beq_iff_eq] at hp' <;> subst hp' <;>
            simp [cmpPred] <;> omega
        have hcmp2 : ∀ j, kI ≤ j → cmpPred pred j kI = !(pred == "less_than") := by
          intro j hj
          rcases Bool.or_eq_true_iff.mp h12 with hp' | hp' <;> simp only [beq_iff_eq] at hp' <;> subst hp' <;>
            simp [cmpPred] <;> omega
        have hiv0 : List.map νQ.get init1 = List.map νP.get init := (values_eq fm cx hinv.aP hinv.aQ h27.symm).symm
        rw [hiv0, h18]
        have hsplit : (hi - lo).toNat = (min kI hi - lo).toNat + (hi - max kI lo).toNat := by omega
        rw [hsplit] at hok ⊢
        rw [handle_bind_congr o (iterL_split o _ _ _ lo _ st), handle_bind_assoc] at hok ⊢
        obtain ⟨cs1, sA, hP1, hok2⟩ := ok_bind hok
        obtain ⟨vsF, sB, hP2, hok3⟩ := ok_bind hok2
        have r1 := iterL_congr o (fun i carried => if carried.length = init.length then
            exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) (fun i carried => if carried.length = init.length then
            exec fm cx body1 (bindN νQ iv1 (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) (min kI hi - lo).toNat lo (by
              intro j cs st' hj1 hj2 hokj
              by_cases hcl : cs.length = init.length
              · simp only [hcl, ite_true] at hokj ⊢
                exact agree nx μ mQ νQ body1 iv1 _ (Nat.le_refl _) (fun _ _ => rfl) hinv.aQ hinv.lQ h32 j cs st'
                  hj1 (by omega) (hcmp1 j (by omega)) hcl hokj
              · simp only [hcl, ite_false] at hokj
                obtain ⟨_, hh⟩ := hokj; simp [handle] at hh)
            (List.map νP.get init) st ⟨cs1, by rw [hP1]⟩
        rw [handle_bind, r1, hP1, handle_bind, hP1]
        simp only
        have hlen1 : cs1.length = n := by
          rcases Nat.eq_zero_or_pos (hi - max kI lo).toNat with hc0 | hc0
          · rw [hc0] at hP2
            simp only [iterL, pure, handle, Prod.mk.injEq, Except.ok.injEq] at hP2
            obtain ⟨h1', h2'⟩ := hP2
            subst h1' h2'
            by_cases hl : cs1.length = n
            · exact hl
            · simp only [hl, ite_false] at hok3; obtain ⟨_, hh⟩ := hok3; simp [handle] at hh
          · obtain ⟨c', hc'⟩ : ∃ c', (hi - max kI lo).toNat = c' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
            rw [hc'] at hP2
            rw [h5]
            exact iterL_len o init.length _ _ c' cs1 sA ⟨vsF, by rw [hP2]⟩
        rw [if_pos hlen1]
        have hatQ := evalTo_atoms fm cx μ nx cs1
        rw [hlen1] at hatQ
        have hAQ2 : Agree fm cx (extend μ nx cs1) (bindT mQ res1 (atoms nx n)) (bindN νQ res1 cs1) :=
          agree_bind res1 (agree_extend fm cx cs1 hinv.aQ hinv.lQ) hatQ
        have hlQ2 : ∀ a, (bindT mQ res1 (atoms nx n) a).lt (nx + n) = true :=
          lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res1 (atoms_lt nx n)
        have ext1 : ∀ t : Term, t.lt nx = true → t.eval fm cx (extend μ nx cs1) = t.eval fm cx μ :=
          fun t ht => eval_ext fm cx μ (extend μ nx cs1) nx (extend_lt μ nx cs1) t ht
        have vub2 : bindN νQ res1 cs1 ub2 = νP ub := agree_eval fm cx hAQ2 (a := ub2)
          (by rw [h30, ext1 _ (hinv.lP ub)]; exact hinv.aP ub)
        have vst2 := agree_eval fm cx hAQ2 (a := _) (by rw [h31, ext1 _ (hinv.lP stb)]; exact hinv.aP stb)
        obtain ⟨smax, hmax, hsmax, hsgmax⟩ := isMinMaxOf_eq h29
        have evlb2 : (bindT mQ res1 (atoms nx n) lb2).eval fm cx (extend μ nx cs1) = .ok (bindN νQ res1 cs1 lb2) := hAQ2 lb2
        rw [hmax] at evlb2
        have evK1 : Kt.eval fm cx (extend μ nx cs1) = .ok (.tile tK) := by rw [ext1 _ h4, ← eK]; exact evK
        have evL1 : (mP lb).eval fm cx (extend μ nx cs1) = .ok (νP lb) := by rw [ext1 _ (hinv.lP lb)]; exact hinv.aP lb
        obtain ⟨tM, xk2, xl2, hvM, -, heM, hsM, hlk2, hll2, hlM⟩ :=
          minmax_eval fm cx (Or.inr rfl) hsmax evlb2 evK1 evL1 (eK ▸ fK) fLo
        rw [tileD_tile, hlK] at hlk2; cases hlk2
        rw [elo, tileD_tile, hllo] at hll2; cases hll2
        rw [hsgmax] at hlM
        have hfb2 := forBounds_scalar u tM thi tst w _ xhi xst heM hsM hshi hsst hlM hlhi hlst hpos
        rw [hvM, vub2, vst2, ehi, est, handle_bind, handle_lift, hfb2]
        simp only
        rw [hstp]
        simp only [Int.ediv_one]
        have hmx : interp (!u) w (if (("maxi" == "mini") == decide (interp (!u) w xk ≤ interp (!u) w xlo)) = true then xk else xlo)
            = max kI lo := by
          rw [← hkE, ← hloE]; split <;> rename_i hc <;> simp at hc <;> omega
        rw [hmx, hhiE, hmxE]
        rw [loopIter_iterL _ hi maxv hhm _ (max kI lo) _ _ rfl (by omega)]
        have hi2 : List.map (bindN νQ res1 cs1).get init2 = cs1 := by
          have e := evalTo_map hAQ2 init2
          rw [h28] at e
          exact evalTo_eq e hatQ
        rw [hi2, h19]
        have hQ2 : handle o (iterL (fun i carried => if carried.length = init.length then
            exec fm cx body2 (bindN (bindN νQ res1 cs1) iv2 (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) (max kI lo) (hi - max kI lo).toNat cs1) sA = (.ok vsF, sB) := by
          rcases Nat.eq_zero_or_pos (hi - max kI lo).toNat with hc0 | hc0
          · rw [hc0] at hP2 ⊢; simp only [iterL] at hP2 ⊢; exact hP2
          · have hstart : lo + ((min kI hi - lo).toNat : Int) = max kI lo := by omega
            rw [hstart] at hP2
            rw [iterL_congr o (fun i carried => if carried.length = init.length then
                exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
                else Eff.fail (Fail.ub "loop arity")) _ _ _ (by
                  intro j cs st' hj1 hj2 hokj
                  by_cases hcl : cs.length = init.length
                  · simp only [hcl, ite_true] at hokj ⊢
                    exact agree (nx + n) (extend μ nx cs1) _ _ body2 iv2 _ (by omega) (extend_lt μ nx cs1) hAQ2 hlQ2 h33
                      j cs st' (by omega) (by omega) (hcmp2 j (by omega)) hcl hokj
                  · simp only [hcl, ite_false] at hokj
                    obtain ⟨_, hh⟩ := hokj; simp [handle] at hh) cs1 sA ⟨vsF, by rw [hP2]⟩, hP2]
        rw [handle_bind, hQ2]
        conv => rhs; rw [handle_bind, hP2]
        simp only
        have hlenF : vsF.length = n := by
          by_cases hl : vsF.length = n
          · exact hl
          · simp only [hl, ite_false] at hok3; obtain ⟨_, hh⟩ := hok3; simp [handle] at hh
        simp only [hlenF, ite_true] at hok3 ⊢
        have hatF := evalTo_atoms fm cx (extend μ nx cs1) (nx + n) vsF
        rw [hlenF] at hatF
        have hAP1 : Agree fm cx (extend μ nx cs1) mP νP := agree_extend fm cx cs1 hinv.aP hinv.lP
        have f1 := inv_facts_extend fm cx (k := n) cs1 hinv.hpc hinv.hD
        have f2 := inv_facts_extend fm cx (k := n) vsF f1.1 f1.2
        exact hrec _ _ _ _ _ h34 (extend (extend μ nx cs1) (nx + n) vsF) _ _
          ⟨agree_bind res (agree_extend fm cx vsF hAP1 (fun a => lt_mono (by omega) _ (hinv.lP a))) hatF,
           agree_bind res2 (agree_extend fm cx vsF hAQ2 hlQ2) hatF,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) res (atoms_lt (nx + n) n),
           lt_bindT (fun a => lt_mono (by omega) _ (hlQ2 a)) res2 (atoms_lt (nx + n) n),
           f2.1, f2.2, pf_ext (pf_ext hinv.hp hinv.hpl cs1) (by have := hinv.hpl; omega) vsF,
           by have := hinv.hpl; omega⟩ sB hok3
    · cases h
  · cases h

theorem cmpQ_sound (lax : Bool) (hlax : lax = true → fm.strictUB = false)
    (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool)
    (hrec : ∀ P Q nx pc D, rec P Q nx pc D = true → Sound fm cx o pts P Q nx pc D)
    (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term)
    (h : cmpQ lax pts rec P Q nx pc D = true) : Sound fm cx o pts P Q nx pc D := by
  rcases P with ⟨tP, mP⟩
  rcases Q with ⟨tQ, mQ⟩
  intro μ νP νQ hinv st hok
  cases tQ with
  | pure s' args res n k =>
    simp only [cmpQ] at h
    cases hsd : selDecided pc s' (args.map mQ) n with
    | some t =>
      rw [hsd] at h
      obtain ⟨hmem, v, hv, hex⟩ := select_step fm cx hinv.aQ (fun p hp => (hinv.hpc p hp).2) hsd
      show handle o (exec fm cx (.pure s' args res n k) νQ) st = _
      rw [hex]
      exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP,
        agree_bind res hinv.aQ (evalTo_cons.mpr ⟨hv, ⟨rfl, fun i h1 _ => absurd h1 (by simp)⟩⟩), hinv.lP,
        lt_bindT hinv.lQ res (fun t' ht' => by
          simp only [List.mem_singleton] at ht'; subst ht'; exact map_lt hinv.lQ args _ hmem),
        hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
    | none =>
    rw [hsd] at h
    simp only [orL_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hob, hk⟩ := h
    have hv : ∃ v, (Term.app s' (args.map mQ) n 0).eval fm cx μ = .ok v := by
      rcases hob with hm | hc | hi | hvw | hfi | hlx
      · exact (hinv.hD _ hm).2
      · exact closedOk_sound fm cx hc μ
      · simp only [infallible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
        obtain ⟨hn1, hi⟩ := hi
        have : ∃ rs, pureStep fm s'.toOp (args.map νQ.get) = .ok rs ∧ rs.length = 1 := by
          rcases hi with (hi | ⟨ha, hf⟩) | hfl
          · exact pureStep_infallible fm s'.toOp _ hi
          · exact arith_infallible fm s'.toOp _ ha hf
          · exact float_infallible fm s'.toOp _ hfl
        obtain ⟨rs, h1, h2⟩ := this
        exact ⟨_, eval_app_eq (evalList_of_evalTo (evalTo_map hinv.aQ args)) h1 (by rw [h2, hn1])⟩
      · obtain ⟨hn1, rs, h1, h2⟩ := viewOk_step fm cx hinv.aQ hvw
        exact ⟨_, eval_app_eq (evalList_of_evalTo (evalTo_map hinv.aQ args)) h1 (by rw [h2, hn1])⟩
      · exact firstIter_sound fm cx o ⟨tP, mP⟩ nx μ νP hinv.aP hinv.lP st hok _ hfi
          (by simp only [Term.lt]; exact (ltList_iff _ _).mpr (map_lt hinv.lQ args))
      · simp only [Bool.and_eq_true, laxArith, beq_iff_eq] at hlx
        obtain ⟨hl1, hn1, ha⟩ := hlx
        obtain ⟨rs, h1, h2⟩ := arith_infallible_lax fm s'.toOp (args.map νQ.get) ha (hlax hl1)
        exact ⟨_, eval_app_eq (evalList_of_evalTo (evalTo_map hinv.aQ args)) h1 (by rw [h2, hn1])⟩
    obtain ⟨v, hv⟩ := hv
    obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
    have h0 := evalList_of_evalTo (evalTo_map hinv.aQ args)
    rw [h0] at h1; cases h1
    show handle o (exec fm cx (.pure s' args res n k) νQ) st = _
    rw [exec_pure_eq fm cx h2 h3]
    exact hrec _ _ _ _ _ hk μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_appTerms h0 h2 h3), hinv.lP,
      lt_bindT hinv.lQ res (appTerms_lt (map_lt hinv.lQ args)), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
  | mov srcs res k =>
    simp only [cmpQ] at h
    exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_map hinv.aQ srcs), hinv.lP,
      lt_bindT hinv.lQ res (map_lt hinv.lQ srcs), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
  | bid g res k =>
    simp only [cmpQ] at h
    exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_bid fm cx g μ), hinv.lP,
      lt_bindT hinv.lQ res (bid_lt nx g), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
  | ite c t e =>
    simp only [cmpQ] at h
    have go : ∀ b, (∃ v x, (mQ c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b) →
        rec ⟨tP, mP⟩ ⟨if b then t else e, mQ⟩ nx pc D = true →
        handle o (exec fm cx (.ite c t e) νQ) st = handle o (exec fm cx tP νP) st := by
      intro b hf hr
      rw [ite_known fm cx o hinv.aQ hf st]
      exact hrec _ _ _ _ _ hr μ νP νQ ⟨hinv.aP, hinv.aQ, hinv.lP, hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
    by_cases h1 : constCond (mQ c) = some true
    · simp only [h1, ite_true] at h; exact go true (constCond_sound fm cx h1 μ) h
    by_cases h2 : constCond (mQ c) = some false
    · simp only [h1, h2, ite_true, ite_false, reduceCtorEq] at h; exact go false (constCond_sound fm cx h2 μ) h
    by_cases h3 : (mQ c, true) ∈ pc
    · simp only [h1, h2, h3, ite_true, ite_false, decide_true, reduceCtorEq] at h
      exact go true (hinv.hpc _ h3).2 h
    by_cases h4 : (mQ c, false) ∈ pc
    · simp only [h1, h2, h3, h4, ite_true, ite_false, decide_true, decide_false, reduceCtorEq] at h
      exact go false (hinv.hpc _ h4).2 h
    simp only [h1, h2, h3, h4, ite_false, ite_true, decide_false, decide_true, reduceCtorEq, Bool.false_eq_true] at h
    cases hd : decided2 pts pc (mQ c) with
    | none => rw [hd] at h; cases h
    | some b =>
      rw [hd] at h
      exact go b (decided2_sound fm cx pts (fun p hp => (hinv.hpc p hp).2) hinv.hp ⟨_, hinv.aQ c⟩ hd) h
  | done c vs =>
    cases tP with
    | done cP vsP =>
      simp only [cmpQ, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hc, hv⟩ := h
      subst hc
      show handle o (pure (cP, vs.map νQ.get)) st = handle o (pure (cP, vsP.map νP.get)) st
      rw [values_eq fm cx hinv.aP hinv.aQ hv]
    | _ => simp [cmpQ] at h
  | mem s' args res n k =>
    cases tP with
    | mem sP argsP resP nP kP =>
      simp only [cmpQ, orL_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨hs, hn⟩, hargs⟩, hk⟩ := h
      subst hs hn
      change Ok (handle o (exec fm cx (.mem sP argsP resP nP kP) νP) st) at hok
      show handle o (exec fm cx (.mem sP args res nP k) νQ) st = handle o (exec fm cx (.mem sP argsP resP nP kP) νP) st
      rw [exec_mem_eq] at hok ⊢
      rw [exec_mem_eq]
      obtain ⟨rs, st', h1, h2⟩ := ok_bind hok
      have hmem : handle o (memStep fm sP.toOp (args.map νQ.get)) st =
          handle o (memStep fm sP.toOp (argsP.map νP.get)) st := by
        rcases hargs with hargs | hargs | hargs
        · rw [values_eq fm cx hinv.aP hinv.aQ hargs]
        · simp only [storeRef, Bool.and_eq_true, beq_iff_eq] at hargs
          obtain ⟨⟨⟨hsh, hwk⟩, hseg⟩, hm⟩ := hargs
          obtain ⟨r, hr⟩ : ∃ r, segsOf sP.toOp = 1 :: 1 :: r := by
            revert hseg; generalize segsOf sP.toOp = l
            match l with
            | 1 :: 1 :: r => intro _; exact ⟨r, rfl⟩
            | [] | [_] | 0 :: _ | 1 :: 0 :: _ | 1 :: (_ + 2) :: _ | (_ + 2) :: _ => intro h; simp [seg11] at h
          have hok1 : Ok (handle o (memStep fm sP.toOp (argsP.map νP.get)) st) := ⟨rs, by rw [h1]⟩
          clear h1 h2 hok
          split at hm
          · rename_i a v tl a' v' tl'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨⟨ha, htl⟩, hv⟩ := hm
            have e1 := values_eq fm cx hinv.aP hinv.aQ (as := [a]) (bs := [a']) (by simp [ha])
            have e2 := values_eq fm cx hinv.aP hinv.aQ htl
            simp only [List.map_cons, List.map_cons, List.cons.injEq, List.map_nil, and_true] at e1
            simp only [List.map_cons]
            rw [← e1, ← e2]
            simp only [List.map_cons] at hok1
            exact memStep_store_ref fm o sP.toOp hsh hwk r hr _ _ _ _
              (lref_sound fm cx 8 _ _ _ _ hv (hinv.aQ v') (hinv.aP v)) st hok1
          · cases hm
        · have e := argsEq_sound fm cx pts hinv.hp (fun p hp => (hinv.hpc p hp).2) _ _ _ _ hargs
            (evalList_of_evalTo (evalTo_map hinv.aP argsP)) (evalList_of_evalTo (evalTo_map hinv.aQ args))
          rw [← e]
      rw [handle_bind, handle_bind, hmem, h1]
      simp only at h2 ⊢
      by_cases hl : rs.length = nP
      · simp only [hl, ite_true] at h2 ⊢
        have hfacts := inv_facts_extend fm cx (k := nP) rs hinv.hpc hinv.hD
        have hat := evalTo_atoms fm cx μ nx rs
        rw [hl] at hat
        exact hrec _ _ _ _ _ hk (extend μ nx rs) _ _
          ⟨agree_bind resP (agree_extend fm cx rs hinv.aP hinv.lP) hat,
           agree_bind res (agree_extend fm cx rs hinv.aQ hinv.lQ) hat,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
           hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st' h2
      · simp only [hl, ite_false] at h2 ⊢
    | _ => simp [cmpQ] at h
  | loop u lb ub' st0 init iv body res n k =>
    cases tP with
    | loop uP lbP ubP stP initP ivP bodyP resP nP kP =>
      simp only [cmpQ, orL_eq] at h
      rcases Bool.or_eq_true_iff.mp h with h | hsplit
      rotate_left
      · exact splitRule_sound fm cx o pts rec hrec _ _ nx pc D hsplit μ νP νQ hinv st hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu, hn⟩, hm⟩, hlb⟩, hub⟩, hst⟩, hinit⟩, hbody⟩, hk⟩ := h
      subst hu hn
      have v1 : νQ.get lb = νP.get lbP := agree_eval fm cx hinv.aQ (a := lb) (by show (mQ lb).eval fm cx μ = _; rw [← hlb]; exact hinv.aP lbP)
      have v2 : νQ.get ub' = νP.get ubP := agree_eval fm cx hinv.aQ (a := ub') (by show (mQ ub').eval fm cx μ = _; rw [← hub]; exact hinv.aP ubP)
      have v3 : νQ.get st0 = νP.get stP := agree_eval fm cx hinv.aQ (a := st0) (by show (mQ st0).eval fm cx μ = _; rw [← hst]; exact hinv.aP stP)
      have v4 := (values_eq fm cx hinv.aP hinv.aQ hinit).symm
      change Ok (handle o (exec fm cx (.loop uP lbP ubP stP initP ivP bodyP resP nP kP) νP) st) at hok
      show handle o (exec fm cx (.loop uP lb ub' st0 init iv body res nP k) νQ) st = _
      simp only [exec] at hok ⊢
      rw [v1, v2, v3, v4]
      rw [handle_bind, handle_lift] at hok
      rw [handle_bind, handle_lift, handle_bind, handle_lift]
      cases hfb : forBounds uP (νP.get lbP) (νP.get ubP) (νP.get stP) with
      | error _ => simp only [hfb] at hok; obtain ⟨_, h⟩ := hok; cases h
      | ok r =>
        obtain ⟨e, lo, hi, stp, maxv, bound⟩ := r
        simp only [hfb] at hok ⊢
        obtain ⟨vs, st', h1, h2⟩ := ok_bind hok
        rw [handle_bind, handle_bind]
        have hli := loopIter_congr o
          (fun i carried => if carried.length = initP.length then
            exec fm cx bodyP (bindN νP ivP (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity"))
          (fun i carried => if carried.length = init.length then
            exec fm cx body (bindN νQ iv (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity"))
          stp hi maxv (by
            intro i cs st2 hokb
            by_cases hc : cs.length = initP.length
            · simp only [hc, hm, ite_true] at hokb ⊢
              have hat := evalTo_atoms fm cx μ nx (scalarTile e (ofInt e.width i) :: cs)
              rw [show (scalarTile e (ofInt e.width i) :: cs).length = initP.length + 1 by simp [hc]] at hat
              have hfacts := inv_facts_extend fm cx (k := initP.length + 1) (scalarTile e (ofInt e.width i) :: cs) hinv.hpc hinv.hD
              exact hrec _ _ _ _ _ hbody _ _ _
                ⟨agree_bind ivP (agree_extend fm cx _ hinv.aP hinv.lP) hat,
                 agree_bind iv (agree_extend fm cx _ hinv.aQ hinv.lQ) hat,
                 lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) ivP (by
                   have := atoms_lt nx (initP.length + 1); simpa [Nat.add_assoc] using this),
                 lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) iv (by
                   have := atoms_lt nx (initP.length + 1); simpa [Nat.add_assoc] using this),
                 by simpa [Nat.add_assoc] using hfacts.1, by simpa [Nat.add_assoc] using hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2 hokb
            · have hc' : ¬ cs.length = init.length := by rw [hm]; exact hc
              simp only [hc, hc', ite_false])
          bound lo (initP.map νP.get) st ⟨_, by rw [h1]⟩
        rw [hli, h1]
        simp only at h2 ⊢
        by_cases hl : vs.length = nP
        · simp only [hl, ite_true] at h2 ⊢
          have hfacts := inv_facts_extend fm cx (k := nP) vs hinv.hpc hinv.hD
          have hat := evalTo_atoms fm cx μ nx vs
          rw [hl] at hat
          exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
            ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
             agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
             hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st' h2
        · simp only [hl, ite_false] at h2 ⊢
    | _ => simp [cmpQ] at h
  | wloop init bargs body res n k =>
    cases tP with
    | wloop initP bargsP bodyP resP nP kP =>
      simp only [cmpQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hn, hm⟩, hinit⟩, hbody⟩, hk⟩ := h
      subst hn
      have v4 := (values_eq fm cx hinv.aP hinv.aQ hinit).symm
      change Ok (handle o (exec fm cx (.wloop initP bargsP bodyP resP nP kP) νP) st) at hok
      show handle o (exec fm cx (.wloop init bargs body res nP k) νQ) st = _
      simp only [exec] at hok ⊢
      rw [v4]
      obtain ⟨r, st', h1, h2⟩ := ok_bind hok
      rw [handle_bind, handle_bind]
      have hli := loopWhile_congr o
        (fun carried => if carried.length = initP.length then
          exec fm cx bodyP (bindN νP bargsP carried) else .fail (.ub "loop arity"))
        (fun carried => if carried.length = init.length then
          exec fm cx body (bindN νQ bargs carried) else .fail (.ub "loop arity"))
        (by
          intro cs st2 hokb
          by_cases hc : cs.length = initP.length
          · simp only [hc, hm, ite_true] at hokb ⊢
            have hat := evalTo_atoms fm cx μ nx cs
            rw [hc] at hat
            have hfacts := inv_facts_extend fm cx (k := initP.length) cs hinv.hpc hinv.hD
            exact hrec _ _ _ _ _ hbody _ _ _
              ⟨agree_bind bargsP (agree_extend fm cx _ hinv.aP hinv.lP) hat,
               agree_bind bargs (agree_extend fm cx _ hinv.aQ hinv.lQ) hat,
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) bargsP (atoms_lt nx initP.length),
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) bargs (atoms_lt nx initP.length),
               hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2 hokb
          · have hc' : ¬ cs.length = init.length := by rw [hm]; exact hc
            simp only [hc, hc', ite_false])
        loopBound (initP.map νP.get) st ⟨_, by rw [h1]⟩
      rw [hli, h1]
      simp only at h2 ⊢
      cases r with
      | none => rfl
      | some vs =>
        simp only at h2 ⊢
        by_cases hl : vs.length = nP
        · simp only [hl, ite_true] at h2 ⊢
          have hfacts := inv_facts_extend fm cx (k := nP) vs hinv.hpc hinv.hD
          have hat := evalTo_atoms fm cx μ nx vs
          rw [hl] at hat
          exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
            ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
             agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
             hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st' h2
        · simp only [hl, ite_false] at h2 ⊢
    | _ => simp [cmpQ] at h
  | red s' args bargs body res k =>
    cases tP with
    | red sP argsP bargsP bodyP resP kP =>
      simp only [cmpQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hs, hm⟩, hargs⟩, hbody⟩, hk⟩ := h
      subst hs
      have hvals := values_eq fm cx hinv.aP hinv.aQ hargs
      change Ok (handle o (exec fm cx (.red sP argsP bargsP bodyP resP kP) νP) st) at hok
      show handle o (exec fm cx (.red sP args bargs body res k) νQ) st = _
      simp only [exec] at hok ⊢
      rw [← hvals]
      obtain ⟨vs, st', h1, h2⟩ := ok_bind hok
      rw [handle_bind, handle_bind]
      have hr := redRun_congr o sP.toOp (argsP.map νP.get)
        (fun xs => if xs.length = bargsP.length then exec fm cx bodyP (bindN νP bargsP.head! xs) else .fail (.ub "reduce arity"))
        (fun xs => if xs.length = bargs.length then exec fm cx body (bindN νQ bargs.head! xs) else .fail (.ub "reduce arity"))
        (by
          intro xs st2 hokb
          by_cases hc : xs.length = bargsP.length
          · simp only [hc, hm, ite_true] at hokb ⊢
            have hat := evalTo_atoms fm cx μ nx xs
            rw [hc] at hat
            have hfacts := inv_facts_extend fm cx (k := bargsP.length) xs hinv.hpc hinv.hD
            exact hrec _ _ _ _ _ hbody _ _ _
              ⟨agree_bind _ (agree_extend fm cx _ hinv.aP hinv.lP) hat,
               agree_bind _ (agree_extend fm cx _ hinv.aQ hinv.lQ) hat,
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) _ (atoms_lt nx bargsP.length),
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) _ (atoms_lt nx bargsP.length),
               hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2 hokb
          · have hc' : ¬ xs.length = bargs.length := by rw [hm]; exact hc
            simp only [hc, hc', ite_false])
        st ⟨_, by rw [h1]⟩
      rw [hr, h1]
      simp only at h2 ⊢
      by_cases hl : vs.length = sP.outs.length
      · simp only [hl, ite_true] at h2 ⊢
        have hfacts := inv_facts_extend fm cx (k := sP.outs.length) vs hinv.hpc hinv.hD
        have hat := evalTo_atoms fm cx μ nx vs
        rw [hl] at hat
        exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
          ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
           agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx _),
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx _),
           hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st' h2
      · simp only [hl, ite_false] at h2 ⊢
    | _ => simp [cmpQ] at h

theorem cmp_sound (lax : Bool) (hlax : lax = true → fm.strictUB = false) :
    ∀ f P Q nx pc D, cmp lax pts f P Q nx pc D = true → Sound fm cx o pts P Q nx pc D := by
  intro f
  induction f with
  | zero => intro P Q nx pc D h; simp [cmp] at h
  | succ f ih =>
    intro P Q nx pc D h
    rcases P with ⟨tP, mP⟩
    cases tP with
    | pure s' args res n k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st hok
      cases hsd : selDecided pc s' (args.map mP) n with
      | some t =>
        rw [hsd] at h
        obtain ⟨hmem, v, hv, hex⟩ := select_step fm cx hinv.aP (fun p hp => (hinv.hpc p hp).2) hsd
        change Ok (handle o (exec fm cx (.pure s' args res n k) νP) st) at hok
        show _ = handle o (exec fm cx (.pure s' args res n k) νP) st
        rw [hex] at hok ⊢
        exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_cons.mpr ⟨hv, ⟨rfl, fun i h1 _ => absurd h1 (by simp)⟩⟩),
          hinv.aQ, lt_bindT hinv.lP res (fun t' ht' => by
            simp only [List.mem_singleton] at ht'; subst ht'; exact map_lt hinv.lP args _ hmem),
          hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
      | none =>
      rw [hsd] at h
      obtain ⟨rs, h1, h2⟩ := exec_pure_ok fm cx o hok
      have h0 := evalList_of_evalTo (evalTo_map hinv.aP args)
      change Ok (handle o (exec fm cx (.pure s' args res n k) νP) st) at hok
      show _ = handle o (exec fm cx (.pure s' args res n k) νP) st
      rw [exec_pure_eq fm cx h1 h2] at hok ⊢
      refine ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_appTerms h0 h1 h2), hinv.aQ,
        lt_bindT hinv.lP res (appTerms_lt (map_lt hinv.lP args)), hinv.lQ, hinv.hpc, ?_, hinv.hp, hinv.hpl⟩ st hok
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨by simp only [Term.lt]; exact (ltList_iff _ _).mpr (map_lt hinv.lP args), _, eval_app_eq h0 h1 h2⟩
      · exact hinv.hD t ht
    | mov srcs res k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st hok
      exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_map hinv.aP srcs), hinv.aQ,
        lt_bindT hinv.lP res (map_lt hinv.lP srcs), hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
    | bid g res k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st hok
      exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_bid fm cx g μ), hinv.aQ,
        lt_bindT hinv.lP res (bid_lt nx g), hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st hok
    | ite c t e =>
      simp only [cmp] at h
      intro μ νP νQ hinv st hok
      have go : ∀ b pc', (∃ v x, (mP c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b) →
          (∀ p ∈ pc', p.1.lt nx = true ∧
            ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) →
          cmp lax pts f ⟨if b then t else e, mP⟩ Q nx pc' D = true →
          handle o (exec fm cx Q.tree νQ) st = handle o (exec fm cx (.ite c t e) νP) st := by
        intro b pc' hf hpc' hr
        change Ok (handle o (exec fm cx (.ite c t e) νP) st) at hok
        rw [ite_known fm cx o hinv.aP hf st] at hok ⊢
        exact ih _ _ _ _ _ hr μ νP νQ ⟨hinv.aP, hinv.aQ, hinv.lP, hinv.lQ, hpc', hinv.hD, hinv.hp, hinv.hpl⟩ st (by cases b <;> exact hok)
      by_cases h1 : constCond (mP c) = some true
      · simp only [h1, ite_true] at h; exact go true pc (constCond_sound fm cx h1 μ) hinv.hpc h
      by_cases h2 : constCond (mP c) = some false
      · simp only [h1, h2, ite_true, ite_false, reduceCtorEq] at h; exact go false pc (constCond_sound fm cx h2 μ) hinv.hpc h
      by_cases h3 : (mP c, true) ∈ pc
      · simp only [h1, h2, h3, ite_true, ite_false, decide_true, reduceCtorEq] at h
        exact go true pc (hinv.hpc _ h3).2 hinv.hpc h
      by_cases h4 : (mP c, false) ∈ pc
      · simp only [h1, h2, h3, h4, ite_true, ite_false, decide_true, decide_false, reduceCtorEq] at h
        exact go false pc (hinv.hpc _ h4).2 hinv.hpc h
      simp only [h1, h2, h3, h4, ite_false, decide_false, reduceCtorEq, Bool.false_eq_true, Bool.and_eq_true] at h
      -- split: the concrete condition picks the half that applies
      change Ok (handle o (exec fm cx (.ite c t e) νP) st) at hok
      have hok' := hok
      rw [handle_ite] at hok'
      revert hok'
      cases hx : condBit (νP c).tileD with
      | error _ => intro hk; obtain ⟨_, hk⟩ := hk; cases hk
      | ok x =>
        intro _
        have hf : ∃ v x', (mP c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x' ∧
            (x' % 2 == 1) = (x % 2 == 1) := ⟨νP c, x, hinv.aP c, hx, rfl⟩
        have hpc' : ∀ p ∈ (mP c, (x % 2 == 1)) :: pc, p.1.lt nx = true ∧
            ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2 := by
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hinv.lP c, hf⟩
          · exact hinv.hpc p hp
        cases hb : x % 2 == 1
        · rw [hb] at hf hpc'; exact go false _ hf hpc' h.2
        · rw [hb] at hf hpc'; exact go true _ hf hpc' h.1
    | done _ _ =>
      simp only [cmp] at h; exact cmpQ_sound fm cx o pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h) _ _ _ _ _ h
    | mem _ _ _ _ _ =>
      simp only [cmp] at h; exact cmpQ_sound fm cx o pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h) _ _ _ _ _ h
    | loop _ _ _ _ _ _ _ _ _ _ =>
      simp only [cmp] at h; exact cmpQ_sound fm cx o pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h) _ _ _ _ _ h
    | red _ _ _ _ _ _ =>
      simp only [cmp] at h; exact cmpQ_sound fm cx o pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h) _ _ _ _ _ h
    | wloop _ _ _ _ _ _ =>
      simp only [cmp] at h; exact cmpQ_sound fm cx o pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h) _ _ _ _ _ h

/-! ### Whole kernels -/

theorem bindN_ge (ν : AEnv) : ∀ (res : Nat) (vs : List Val) (a : Nat), res + vs.length ≤ a → bindN ν res vs a = ν a
  | _, [], _, _ => rfl
  | res, v :: vs, a, h => by
    simp only [bindN]
    rw [bindN_ge _ (res + 1) vs a (by simp at h; omega)]
    simp only [AEnv.set]; rw [if_neg (by simp at h; omega)]

theorem paramVals_length (K : Kernel) (L : Launch) : (paramVals K L).length ≤ K.params.length := by
  simp [paramVals]

theorem initial_inv (m : Nat) (pv : List Val) (hm : pv.length ≤ m)
    (hpf : PF pts (bindN (fun _ => default) 0 pv)) (hpm : pts.length ≤ m) :
    let ν := bindN (fun _ => default) 0 pv
    Inv fm cx pts ν m ⟨tP, initMap m⟩ ν ⟨tQ, initMap m⟩ ν [] [] := by
  intro ν
  have ha : Agree fm cx ν (initMap m) ν := by
    intro a
    simp only [initMap]
    split
    · rfl
    · rename_i h
      simp only [Term.eval]
      rw [show ν a = default from bindN_ge _ 0 pv a (by omega)]; rfl
  have hl : ∀ a, (initMap m a).lt m = true := by
    intro a; simp only [initMap]; split
    · rename_i h; simp [Term.lt, h]
    · rfl
  exact ⟨ha, ha, hl, hl, by simp, by simp, hpf, hpm⟩

theorem runBlocks_congr (KP KQ : Kernel) (L : Launch) (hp : KP.params = KQ.params)
    (hb : ∀ (cx : Ctx) st, Ok (handle o (exec fm cx KP.body (bindN (fun _ => default) 0 (paramVals KP L))) st) →
      handle o (exec fm cx KQ.body (bindN (fun _ => default) 0 (paramVals KP L))) st =
        handle o (exec fm cx KP.body (bindN (fun _ => default) 0 (paramVals KP L))) st) :
    ∀ k st, Ok (handle o (runBlocks fm KP L k) st) → handle o (runBlocks fm KQ L k) st = handle o (runBlocks fm KP L k) st := by
  have hpv : paramVals KQ L = paramVals KP L := by simp [paramVals, hp]
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro st hok
    simp only [runBlocks] at hok ⊢
    rw [hpv]
    obtain ⟨_, st1, h1, h2⟩ := ok_bind hok
    rw [handle_bind, handle_bind, ih st ⟨_, by rw [h1]⟩, h1]
    simp only at h2 ⊢
    rw [handle_bind, handle_bind] at *
    simp only [handle] at h2 ⊢
    obtain ⟨⟨c, vs⟩, st2, h3, h4⟩ := ok_bind h2
    rw [handle_bind, handle_bind, hb _ _ ⟨_, by rw [h3]⟩, h3]

/-- **Checker soundness.** If `check P Q`, then for every float model, launch, oracle and initial
state, whenever `P` completes, `Q` produces the identical result and final state. -/
theorem check_sound (P Q : Op) (h : check P Q = true) (fm : FloatModel) (L : Launch) (o : Oracle) (st : HS)
    (hok : Ok (handle o (program fm P L) st)) : handle o (program fm Q L) st = handle o (program fm P L) st := by
  unfold check at h
  revert hok
  unfold program
  cases hP : elabKernel P with
  | none => simp [hP] at h
  | some KP =>
    cases hQ : elabKernel Q with
    | none => simp [hP, hQ] at h
    | some KQ =>
      simp only [hP, hQ, checkKernels, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hp, hc⟩ := h
      intro hok
      apply runBlocks_congr fm o KP KQ L hp _ L.grid st hok
      intro cx st' hok'
      have hinv := initial_inv fm cx KP.params (tP := KP.body) (tQ := KQ.body) KP.params.length (paramVals KP L)
        (paramVals_length KP L) (paramVals_fit KP L) (Nat.le_refl _)
      rw [← hp] at hc
      have := cmp_sound fm cx o KP.params false (by simp) _ _ _ _ _ _ hc
      exact this _ _ _ hinv st' hok'

theorem rename_id (e : Event) : e.rename id = e := by
  cases e; simp [Sem.Event.rename]

/-- **Refinement from the checker.** -/
theorem check_refines (P Q : Op) (h : check P Q = true) (fm : FloatModel) (C : Launch → Prop) :
    Refines fm P Q C := by
  apply congruence fm P Q C
  intro L _ hD o ho
  have hok : Ok (handle o (program fm P L) L.initState) := ⟨(), ((defined_iff_canonical fm P L).mp hD o ho).1⟩
  have he : run fm o Q L = run fm o P L := check_sound P Q h fm L o _ hok
  rw [he]
  refine ⟨rfl, id, fun _ _ h => h, ?_⟩
  rw [show (Sem.Event.rename id) = id from funext rename_id, List.map_id]

/-- The lax checker is sound for the MD-2 poison semantics (float models with `strictUB = false`). -/
theorem check_sound_lax (P Q : Op) (h : checkLax P Q = true) (fm : FloatModel) (hs : fm.strictUB = false)
    (L : Launch) (o : Oracle) (st : HS)
    (hok : Ok (handle o (program fm P L) st)) : handle o (program fm Q L) st = handle o (program fm P L) st := by
  unfold checkLax at h
  revert hok
  unfold program
  cases hP : elabKernel P with
  | none => simp [hP] at h
  | some KP =>
    cases hQ : elabKernel Q with
    | none => simp [hP, hQ] at h
    | some KQ =>
      simp only [hP, hQ, checkKernelsLax, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hp, hc⟩ := h
      intro hok
      apply runBlocks_congr fm o KP KQ L hp _ L.grid st hok
      intro cx st' hok'
      have hinv := initial_inv fm cx KP.params (tP := KP.body) (tQ := KQ.body) KP.params.length (paramVals KP L)
        (paramVals_length KP L) (paramVals_fit KP L) (Nat.le_refl _)
      rw [← hp] at hc
      have := cmp_sound fm cx o KP.params true (fun _ => hs) _ _ _ _ _ _ hc
      exact this _ _ _ hinv st' hok'

theorem check_refines_lax (P Q : Op) (h : checkLax P Q = true) (fm : FloatModel) (hs : fm.strictUB = false)
    (C : Launch → Prop) : Refines fm P Q C := by
  apply congruence fm P Q C
  intro L _ hD o ho
  have hok : Ok (handle o (program fm P L) L.initState) := ⟨(), ((defined_iff_canonical fm P L).mp hD o ho).1⟩
  have he : run fm o Q L = run fm o P L := check_sound_lax P Q h fm hs L o _ hok
  rw [he]
  refine ⟨rfl, id, fun _ _ h => h, ?_⟩
  rw [show (Sem.Event.rename id) = id from funext rename_id, List.map_id]

end TIV.Meta
