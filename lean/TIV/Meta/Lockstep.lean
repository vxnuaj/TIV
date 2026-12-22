/-
Lockstep (spec §5.5): the checker's soundness extended to runs in which `P` fails.

`check_sound` relates `P` and `Q` only when `P` completes. For the full memory model, refinement
also needs to know what `Q` does when `P` fails: `P`'s events up to its failure must appear, in
order, at the start of `Q`'s trace (`PrefRel`). Then `P`'s failing execution can be built inside a
legal execution of `Q` (the prefix-restriction argument of spec §5.5).

This file starts with the generic layer: the relation and how it composes through `bind`.
-/
import TIV.Meta.CheckSound

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

/-- A run ends: it completes, or it diverges (a `loop` exceeds the iteration bound, MD-26). -/
def Ends (r : Except Fail α × HS) : Prop := Ok r ∨ r.1 = .error .diverge

/-- `P`'s run relates to `Q`'s: when `P` completes or diverges the runs are identical; when `P`
fails, `Q`'s trace is `P`'s followed by events `q` of instances `P` never allocated (`inst ≥` `P`'s
`next`), and `Q`'s counter is at least `P`'s. -/
def PrefRel (rP rQ : Except Fail α × HS) : Prop :=
  (Ends rP → rQ = rP) ∧ (¬ Ends rP → ∃ q, rQ.2.trace.toList = rP.2.trace.toList ++ q ∧ rP.2.next ≤ rQ.2.next ∧
    ∀ e ∈ q, rP.2.next ≤ e.inst)

theorem Fail.pure_ne_diverge (e : Fail) : e.pure ≠ .diverge := by cases e <;> simp [Fail.pure]

variable (o : Oracle)

/-- A run only appends to the trace. -/
theorem trace_prefix (t : Eff α) (s : HS) : s.trace.toList <+: (handle o t s).2.trace.toList := by
  obtain ⟨q, hq⟩ := handle_ext o t s
  exact ⟨q, hq.symm⟩

theorem prefRel_refl (r : Except Fail α × HS) : PrefRel r r :=
  ⟨fun _ => rfl, fun _ => ⟨[], by simp, Nat.le_refl _, by simp⟩⟩

theorem PrefRel.ok {rP rQ : Except Fail α × HS} (h : PrefRel rP rQ) (hok : Ok rP) : rQ = rP := h.1 (Or.inl hok)

/-- When `P` does not complete, `Q`'s trace extends `P`'s by events of instances `P` never allocated. -/
theorem PrefRel.fail {rP rQ : Except Fail α × HS} (h : PrefRel rP rQ) (_hf : ¬ Ok rP) :
    ∃ q, rQ.2.trace.toList = rP.2.trace.toList ++ q ∧ rP.2.next ≤ rQ.2.next ∧ ∀ e ∈ q, rP.2.next ≤ e.inst := by
  by_cases he : Ends rP
  · rw [h.1 he]; exact ⟨[], by simp, Nat.le_refl _, by simp⟩
  · exact h.2 he

theorem PrefRel.trace {rP rQ : Except Fail α × HS} (h : PrefRel rP rQ) (hf : ¬ Ok rP) :
    rP.2.trace.toList <+: rQ.2.trace.toList := by
  obtain ⟨q, hq, -, -⟩ := h.fail hf; exact ⟨q, hq.symm⟩

/-! ### Instance ids: a run only emits events of instances at or after the current one -/

/-- The events a run adds to the trace. -/
def newEvs (r : Except Fail α × HS) (s : HS) : List Event := r.2.trace.toList.drop s.trace.toList.length

theorem newEvs_append (t : Eff α) (s : HS) :
    (handle o t s).2.trace.toList = s.trace.toList ++ newEvs (handle o t s) s := by
  obtain ⟨q, hq⟩ := handle_ext o t s
  simp [newEvs, hq]

/-- Counter invariant of a state `s` reached from `s0`. -/
def CInv (s0 s : HS) : Prop :=
  s0.next ≤ s.next ∧ s0.cur ≤ s.cur ∧ s.cur ≤ s.next ∧
    ∃ q, s.trace.toList = s0.trace.toList ++ q ∧ ∀ e ∈ q, s0.cur ≤ e.inst

theorem cinv_refl (s : HS) (h : s.cur ≤ s.next) : CInv s s := ⟨Nat.le_refl _, Nat.le_refl _, h, [], by simp, by simp⟩

theorem cinv_push (s0 s : HS) (h : CInv s0 s) (e : Event) (he : e.inst = s.cur) (tr : Array Event)
    (htr : tr.toList = s.trace.toList ++ [e]) : s0.cur ≤ e.inst ∧ ∃ q, tr.toList = s0.trace.toList ++ q ∧ ∀ e ∈ q, s0.cur ≤ e.inst := by
  obtain ⟨h1, h2, h3, q, hq, hqe⟩ := h
  refine ⟨by omega, q ++ [e], by rw [htr, hq]; simp, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hqe x hx
  · omega

/-- Every handler step keeps `CInv` relative to a fixed starting state. -/
theorem handle_cinv (s0 : HS) (t : Eff α) : ∀ (s : HS), CInv s0 s → CInv s0 (handle o t s).2 := by
  induction t with
  | ret | fail => intro s h; simpa [handle] using h
  | fresh k ih =>
    intro s h
    simp only [handle]
    apply ih
    obtain ⟨h1, h2, h3, q, hq, hqe⟩ := h
    exact ⟨by simp [HS.fresh]; omega, by simp [HS.fresh]; omega, by simp [HS.fresh], q, hq, hqe⟩
  | read a el d k ih =>
    intro s h
    simp only [handle]
    split
    · exact h
    · apply ih
      obtain ⟨hp, q, hq, hqe⟩ := cinv_push s0 s h { s.readEv a d with val := o.answer s (s.readEv a d) }
        (by simp [HS.readEv, HS.event]) (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d))).trace (by simp [HS.pushRead])
      exact ⟨h.1, h.2.1, h.2.2.1, q, hq, hqe⟩
  | write a el v d k ih =>
    intro s h
    simp only [handle]
    split
    · exact h
    · apply ih
      obtain ⟨hp, q, hq, hqe⟩ := cinv_push s0 s h (s.event .write a v d) (by simp [HS.event]) (s.pushWrite a v d).trace (by simp [HS.pushWrite])
      exact ⟨h.1, h.2.1, h.2.2.1, q, hq, hqe⟩
  | unspec k ih => intro s h; simp only [handle]; exact ih _ _ h
  | order n k ih => intro s h; simp only [handle]; exact ih _ _ h
  | setBlk b k ih => intro s h; simp only [handle]; exact ih _ h
  | attr b_a k ih => intro s h; simp only [handle]; exact ih _ h
  | tick k ih => intro s h; simp only [handle]; exact ih _ _ h

/-- A run from a state with `cur ≤ next`: counters only grow, and every added event belongs to an
instance at or after the starting `cur`. -/
theorem handle_counters (t : Eff α) (s : HS) (h : s.cur ≤ s.next) :
    s.next ≤ (handle o t s).2.next ∧ s.cur ≤ (handle o t s).2.cur ∧ (handle o t s).2.cur ≤ (handle o t s).2.next ∧
      ∀ e ∈ newEvs (handle o t s) s, s.cur ≤ e.inst := by
  obtain ⟨h1, h2, h3, q, hq, hqe⟩ := handle_cinv o s t s (cinv_refl s h)
  refine ⟨h1, h2, h3, fun e he => ?_⟩
  simp only [newEvs, hq, List.drop_left] at he
  exact hqe e he

/-- `next` only grows. -/
theorem next_mono (t : Eff α) : ∀ (s : HS), s.next ≤ (handle o t s).2.next := by
  induction t with
  | ret | fail => intro s; simp [handle]
  | fresh k ih => intro s; simp only [handle]; have := ih s.next s.fresh; simp [HS.fresh] at this ⊢; omega
  | read a el d k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih (o.answer s (s.readEv a d)) (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d)))
  | write a el v d k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih (s.pushWrite a v d)
  | unspec k ih => intro s; simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 }
  | order n k ih => intro s; simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 }
  | setBlk b k ih => intro s; simp only [handle]; exact ih { s with blk := b }
  | attr b_a k ih => intro s; simp only [handle]; exact ih { s with attr := b_a }
  | tick k ih => intro s; simp only [handle]; exact ih () s

/-- A tree is guarded when every event it emits belongs to an instance allocated after the start:
every added event has `inst ≥ next`. The interpreter only emits memory events after `fresh`, so
every `exec` tree is guarded (`exec_guarded`). -/
def Guarded (t : Eff α) : Prop :=
  ∀ (s : HS), ∀ e ∈ newEvs (handle o t s) s, s.next ≤ e.inst

theorem drop_trace_self (s : HS) : s.trace.toList.drop s.trace.size = [] := by
  rw [← Array.length_toList]; exact List.drop_length

theorem guarded_ret (a : α) : Guarded o (Eff.ret a) := by intro s e he; simp [handle, newEvs, drop_trace_self] at he
theorem guarded_pure (a : α) : Guarded o (pure a : Eff α) := guarded_ret o a
theorem guarded_fail (e : Fail) : Guarded o (Eff.fail e : Eff α) := by intro s e' he; simp [handle, newEvs, drop_trace_self] at he
theorem guarded_liftM (x : PM α) : Guarded o (liftM x) := by
  intro s e he
  rw [handle_lift] at he
  cases x <;> simp [newEvs, drop_trace_self] at he

theorem guarded_fresh (k : Nat → Eff α) : Guarded o (Eff.fresh k) := by
  intro s e he
  simp only [handle] at he
  have := (handle_counters o (k s.next) s.fresh (by simp [HS.fresh])).2.2.2 e (by simpa [newEvs, HS.fresh] using he)
  simpa [HS.fresh] using this

theorem guarded_tick (k : Unit → Eff α) (h : Guarded o (k ())) : Guarded o (Eff.tick k) := by
  intro s e he; simp only [handle] at he; exact h s e he

theorem guarded_setBlk (b : Nat) (k : Eff α) (h : Guarded o k) : Guarded o (Eff.setBlk b k) := by
  intro s e he; simp only [handle] at he; exact h { s with blk := b } e he

theorem newEvs_of {r : Except Fail α × HS} {s : HS} {q : List Event} (h : r.2.trace.toList = s.trace.toList ++ q) :
    newEvs r s = q := by simp [newEvs, h]

theorem guarded_bind {t : Eff α} {f : α → Eff β} (h1 : Guarded o t) (h2 : ∀ a, Guarded o (f a)) :
    Guarded o (t >>= f) := by
  intro s e he
  rw [handle_bind] at he
  have hn := next_mono o t s
  obtain ⟨q1, hq1⟩ := handle_ext o t s
  cases ht : handle o t s with
  | mk r s1 =>
    rw [ht] at hn hq1
    cases r with
    | error _ =>
      rw [ht] at he; simp only at he
      exact h1 s e (by rw [ht]; exact he)
    | ok a =>
      rw [ht] at he; simp only at he hn hq1
      obtain ⟨q2, hq2⟩ := handle_ext o (f a) s1
      rw [newEvs_of (q := q1 ++ q2) (by rw [hq2, hq1]; simp)] at he
      rcases List.mem_append.mp he with he | he
      · exact h1 s e (by rw [ht, newEvs_of (by simpa using hq1)]; exact he)
      · have := h2 a s1 e (by rw [newEvs_of hq2]; exact he)
        omega

theorem guarded_ite {c : Prop} [Decidable c] {a b : Eff α} (ha : Guarded o a) (hb : Guarded o b) :
    Guarded o (if c then a else b) := by
  split <;> assumption

theorem guarded_freshInst_bind (g : Nat → Eff α) : Guarded o (freshInst >>= g) := guarded_fresh o _

theorem guarded_pre_fresh {β γ : Type} (x : PM β) (g : β → Nat → Eff γ) :
    Guarded o (liftM x >>= fun r => freshInst >>= g r) :=
  guarded_bind o (guarded_liftM o x) fun r => guarded_freshInst_bind o _

theorem guarded_pre2_fresh {β γ δ : Type} (x : PM β) (y : β → PM δ) (g : β → δ → Nat → Eff γ) :
    Guarded o (liftM x >>= fun r => liftM (y r) >>= fun u => freshInst >>= g r u) :=
  guarded_bind o (guarded_liftM o x) fun r => guarded_bind o (guarded_liftM o _) fun u => guarded_freshInst_bind o _

section
variable (fm : FloatModel)
theorem loadPtrStep_guarded oty p ms pads ds : Guarded o (loadPtrStep oty p ms pads ds) := by
  unfold loadPtrStep; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _, _, _, _⟩; exact guarded_freshInst_bind o _
theorem loadPtrStepA_guarded a oty p ms pads ds : Guarded o (loadPtrStepA a oty p ms pads ds) := by
  unfold loadPtrStepA; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _, _, _, _⟩; exact guarded_freshInst_bind o _
theorem storeStep_guarded p v ms ds : Guarded o (storeStep p v ms ds) := by
  unfold storeStep; exact guarded_bind o (guarded_liftM o _) fun r => by
    rcases r with ⟨_, _, _⟩; exact guarded_bind o (guarded_liftM o _) fun _ => guarded_freshInst_bind o _
theorem storeStepA_guarded a p v ms ds : Guarded o (storeStepA a p v ms ds) := by
  unfold storeStepA; exact guarded_bind o (guarded_liftM o _) fun r => by
    rcases r with ⟨_, _, _⟩; exact guarded_bind o (guarded_liftM o _) fun _ => guarded_freshInst_bind o _
theorem loadViewStep_guarded oty inb vs idxs ds : Guarded o (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _, _, _⟩; exact guarded_freshInst_bind o _
theorem loadViewStepA_guarded a oty inb vs idxs ds : Guarded o (loadViewStepA a oty inb vs idxs ds) := by
  unfold loadViewStepA; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _, _, _⟩; exact guarded_freshInst_bind o _
theorem storeViewStep_guarded inb v vs idxs ds : Guarded o (storeViewStep inb v vs idxs ds) := by
  unfold storeViewStep; exact guarded_bind o (guarded_liftM o _) fun r => by
    rcases r with ⟨_, _, _⟩; exact guarded_bind o (guarded_liftM o _) fun _ => guarded_freshInst_bind o _
theorem storeViewStepA_guarded a inb v vs idxs ds : Guarded o (storeViewStepA a inb v vs idxs ds) := by
  unfold storeViewStepA; exact guarded_bind o (guarded_liftM o _) fun r => by
    rcases r with ⟨_, _, _⟩; exact guarded_bind o (guarded_liftM o _) fun _ => guarded_freshInst_bind o _
theorem casStep_guarded a p cmp val ms ds : Guarded o (casStep a p cmp val ms ds) := by
  unfold casStep; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _⟩; exact guarded_freshInst_bind o _
theorem rmwStep_guarded a mode p arg ms ds : Guarded o (rmwStep fm a mode p arg ms ds) := by
  unfold rmwStep; exact guarded_bind o (guarded_liftM o _) fun r => by rcases r with ⟨_, _, _⟩; exact guarded_freshInst_bind o _

theorem redViewStep_guarded a mode inb v vs idxs ds : Guarded o (redViewStep fm a mode inb v vs idxs ds) := by
  unfold redViewStep
  exact guarded_bind o (guarded_liftM o _) fun r => by
    rcases r with ⟨_, _, _⟩
    exact guarded_bind o (guarded_liftM o _) fun _ => guarded_bind o (rmwStep_guarded o fm _ _ _ _ _ _) fun _ => guarded_pure o _

set_option maxHeartbeats 2000000 in
theorem memStep_guarded (op : Op) (vals : List Val) : Guarded o (memStep fm op vals) := by
  unfold memStep
  dsimp only
  split
  · split
    · exact loadPtrStep_guarded o _ _ _ _ _
    · exact loadPtrStepA_guarded o _ _ _ _ _ _
  · split
    · exact storeStep_guarded o _ _ _ _
    · exact storeStepA_guarded o _ _ _ _ _
  · split
    · exact loadViewStep_guarded o _ _ _ _ _
    · exact loadViewStepA_guarded o _ _ _ _ _ _
  · split
    · exact storeViewStep_guarded o _ _ _ _ _
    · exact storeViewStepA_guarded o _ _ _ _ _ _
  · exact casStep_guarded o _ _ _ _ _ _
  · exact rmwStep_guarded o fm _ _ _ _ _ _
  · exact redViewStep_guarded o fm _ _ _ _ _ _ _
  · exact guarded_liftM o _
end

theorem loopIter_guarded (body : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i cs, Guarded o (body i cs)) : ∀ N iv cs, Guarded o (loopIter body stp hi maxv N iv cs) := by
  intro N
  induction N with
  | zero => intro _ _; exact guarded_pure o _
  | succ N ih =>
    intro iv cs
    simp only [loopIter]
    refine guarded_ite o (guarded_pure o _) (guarded_tick o _ (guarded_bind o (hb iv cs) fun ⟨c, vs⟩ => ?_))
    cases c with
    | cont =>
      simp only
      exact guarded_ite o (guarded_bind o (guarded_liftM o _) fun _ => ih _ _) (ih _ _)
    | _ => exact guarded_liftM o _

theorem loopWhile_guarded (body : List Val → M (SCtrl × List Val)) (hb : ∀ cs, Guarded o (body cs)) :
    ∀ N cs, Guarded o (loopWhile body N cs) := by
  intro N
  induction N with
  | zero => intro _; exact guarded_fail o _
  | succ N ih =>
    intro cs
    simp only [loopWhile]
    refine guarded_tick o _ (guarded_bind o (hb cs) fun ⟨c, vs⟩ => ?_)
    cases c with
    | cont => exact ih _
    | brk => exact guarded_pure o _
    | ret => exact guarded_pure o _
    | _ => exact guarded_liftM o _

theorem combFold_guarded (comb : List Val → M (SCtrl × List Val)) (hb : ∀ xs, Guarded o (comb xs)) :
    ∀ es accs, Guarded o (combFold comb es accs) := by
  intro es
  induction es with
  | nil => intro _; exact guarded_pure o _
  | cons e es ih =>
    intro accs
    simp only [combFold]
    refine guarded_bind o (hb _) fun ⟨c, vs⟩ => ?_
    cases c with
    | yld => exact ih _
    | _ => exact guarded_liftM o _

theorem mapE_guarded {α β : Type} (f : α → M β) (hb : ∀ x, Guarded o (f x)) : ∀ xs, Guarded o (mapE f xs) := by
  intro xs
  induction xs with
  | nil => exact guarded_pure o _
  | cons x xs ih =>
    simp only [mapE]
    exact guarded_bind o (hb x) fun _ => guarded_bind o ih fun _ => guarded_pure o _

theorem reduceRun_guarded (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, Guarded o (comb xs)) : Guarded o (reduceRun op vals comb) := by
  simp only [reduceRun]
  refine guarded_bind o ?_ fun _ => guarded_bind o (mapE_guarded o _ (fun _ => combFold_guarded o comb hb _ _) _)
    fun _ => guarded_pure o _
  intro s e he; simp [handle, newEvs, drop_trace_self] at he

theorem scanRun_guarded (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, Guarded o (comb xs)) : Guarded o (scanRun op vals comb) := by
  simp only [scanRun]
  refine guarded_bind o ?_ fun _ => guarded_bind o (mapE_guarded o _ (fun _ => combFold_guarded o comb hb _ _) _)
    fun _ => guarded_pure o _
  intro s e he; simp [handle, newEvs, drop_trace_self] at he

theorem redRun_guarded (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, Guarded o (comb xs)) : Guarded o (redRun op vals comb) := by
  unfold redRun; split
  · exact scanRun_guarded o op vals comb hb
  · exact reduceRun_guarded o op vals comb hb

theorem exec_guarded (fm : FloatModel) (cx : Ctx) : ∀ (t : STree) (ν : AEnv), Guarded o (exec fm cx t ν) := by
  intro t
  induction t with
  | done c vs => intro ν; exact guarded_pure o _
  | bid g res k ih => intro ν; exact ih _
  | mov srcs res k ih => intro ν; exact ih _
  | pure s args res n k ih =>
    intro ν
    simp only [exec]
    split
    · exact guarded_ite o (ih _) (guarded_fail o _)
    · exact guarded_fail o _
  | mem s args res n k ih =>
    intro ν
    simp only [exec]
    exact guarded_bind o (memStep_guarded o fm _ _) fun _ => guarded_ite o (ih _) (guarded_liftM o _)
  | ite c t e iht ihe =>
    intro ν
    simp only [exec]
    refine guarded_bind o (guarded_liftM o _) fun _ => guarded_bind o (guarded_liftM o _) fun b => ?_
    cases b % 2 == 1
    · exact ihe _
    · exact iht _
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro ν
    simp only [exec]
    refine guarded_bind o (guarded_liftM o _) fun ⟨e, lo, hi, stp, maxv, bound⟩ => ?_
    exact guarded_bind o (loopIter_guarded o _ stp hi maxv (fun i cs => guarded_ite o (ihb _) (guarded_fail o _)) _ _ _)
      fun _ => guarded_ite o (ihk _) (guarded_fail o _)
  | wloop init bargs body res n k ihb ihk =>
    intro ν
    simp only [exec]
    refine guarded_bind o (loopWhile_guarded o _ (fun cs => guarded_ite o (ihb _) (guarded_fail o _)) _ _) fun r => ?_
    cases r with
    | none => exact guarded_pure o _
    | some vs => exact guarded_ite o (ihk _) (guarded_fail o _)
  | red s args bargs body res k ihb ihk =>
    intro ν
    simp only [exec]
    exact guarded_bind o (redRun_guarded o _ _ _ (fun xs => guarded_ite o (ihb _) (guarded_fail o _)))
      fun _ => guarded_ite o (ihk _) (guarded_fail o _)




/-- `PrefRel` composes through `bind`: relate the first parts, then the continuations from every
state the first part of `P` can complete in. `Q`'s continuation must be guarded, for the case where
`P`'s first part fails and `Q`'s completes. -/
theorem prefRel_bind {t t' : Eff α} {f f' : α → Eff β} {s : HS}
    (h1 : PrefRel (handle o t s) (handle o t' s))
    (h2 : ∀ a s1, handle o t s = (.ok a, s1) → PrefRel (handle o (f a) s1) (handle o (f' a) s1))
    (hg : ∀ a, Guarded o (f' a)) :
    PrefRel (handle o (t >>= f) s) (handle o (t' >>= f') s) := by
  rw [handle_bind, handle_bind]
  cases hP : handle o t s with
  | mk r s1 =>
    cases r with
    | ok a =>
      have e := h1.ok ⟨a, by rw [hP]⟩
      rw [hP] at e
      rw [e]
      exact h2 a s1 hP
    | error e =>
      by_cases hd : e = .diverge
      · subst hd
        have e' := h1.1 (Or.inr (by rw [hP]))
        rw [hP] at e'
        rw [e']
        exact prefRel_refl _
      obtain ⟨q, hq, hn, hqe⟩ := h1.2 (by rw [hP]; rintro (⟨_, h⟩ | h) <;> simp at h; exact hd h)
      rw [hP] at hq hn hqe
      simp only at hq hn hqe
      refine ⟨fun hok => ?_, fun _ => ?_⟩
      · rcases hok with ⟨_, h⟩ | h
        · cases h
        · simp at h; exact absurd h hd
      · simp only
        cases hQ : handle o t' s with
        | mk r' s2 =>
          rw [hQ] at hq hn
          simp only at hq hn
          cases r' with
          | ok a' =>
            simp only
            obtain ⟨q2, hq2⟩ := handle_ext o (f' a') s2
            have hn2 := next_mono o (f' a') s2
            refine ⟨q ++ q2, by rw [hq2, hq]; simp, by omega, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact hqe x hx
            · have := hg a' s2 x (by rw [newEvs_of hq2]; exact hx); omega
          | error _ => exact ⟨q, hq, hn, hqe⟩

/-- Identical first parts. -/
theorem prefRel_bind_same {t : Eff α} {f f' : α → Eff β} {s : HS}
    (h2 : ∀ a s1, handle o t s = (.ok a, s1) → PrefRel (handle o (f a) s1) (handle o (f' a) s1)) :
    PrefRel (handle o (t >>= f) s) (handle o (t >>= f') s) := by
  rw [handle_bind, handle_bind]
  cases hP : handle o t s with
  | mk r s1 =>
    cases r with
    | ok a => exact h2 a s1 hP
    | error e => exact prefRel_refl _

/-! ### Iteration combinators -/

theorem loopIter_congrT (bP bQ : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i cs st, PrefRel (handle o (bP i cs) st) (handle o (bQ i cs) st)) (hg : ∀ i cs, Guarded o (bQ i cs)) :
    ∀ N iv cs st, PrefRel (handle o (loopIter bP stp hi maxv N iv cs) st) (handle o (loopIter bQ stp hi maxv N iv cs) st) := by
  intro N
  induction N with
  | zero => intro _ _ _; exact prefRel_refl _
  | succ N ih =>
    intro iv cs st
    simp only [loopIter]
    split
    · exact prefRel_refl _
    · simp only [handle]
      refine prefRel_bind o (hb iv cs st) (fun ⟨c, vs⟩ s1 _ => ?_) (fun ⟨c, vs⟩ => ?_)
      · cases c with
        | cont =>
          simp only
          split
          · exact prefRel_refl _
          · exact ih _ _ _
        | _ => exact prefRel_refl _
      · cases c with
        | cont =>
          simp only
          exact guarded_ite o (guarded_bind o (guarded_liftM o _) fun _ => loopIter_guarded o _ _ _ _ hg _ _ _)
            (loopIter_guarded o _ _ _ _ hg _ _ _)
        | _ => exact guarded_liftM o _

theorem loopWhile_congrT (bP bQ : List Val → M (SCtrl × List Val))
    (hb : ∀ cs st, PrefRel (handle o (bP cs) st) (handle o (bQ cs) st)) (hg : ∀ cs, Guarded o (bQ cs)) :
    ∀ N cs st, PrefRel (handle o (loopWhile bP N cs) st) (handle o (loopWhile bQ N cs) st) := by
  intro N
  induction N with
  | zero => intro _ _; exact prefRel_refl _
  | succ N ih =>
    intro cs st
    simp only [loopWhile, handle]
    refine prefRel_bind o (hb cs st) (fun ⟨c, vs⟩ s1 _ => ?_) (fun ⟨c, vs⟩ => ?_)
    · cases c with
      | cont => exact ih _ _
      | _ => exact prefRel_refl _
    · cases c with
      | cont => exact loopWhile_guarded o _ hg _ _
      | brk => exact guarded_pure o _
      | ret => exact guarded_pure o _
      | _ => exact guarded_liftM o _

theorem combFold_congrT (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, PrefRel (handle o (cP xs) st) (handle o (cQ xs) st)) (hg : ∀ xs, Guarded o (cQ xs)) :
    ∀ es accs st, PrefRel (handle o (combFold cP es accs) st) (handle o (combFold cQ es accs) st) := by
  intro es
  induction es with
  | nil => intro _ _; exact prefRel_refl _
  | cons e es ih =>
    intro accs st
    simp only [combFold]
    refine prefRel_bind o (hb _ st) (fun ⟨c, vs⟩ s1 _ => ?_) (fun ⟨c, vs⟩ => ?_)
    · cases c with
      | yld => exact ih _ _
      | _ => exact prefRel_refl _
    · cases c with
      | yld => exact combFold_guarded o _ hg _ _
      | _ => exact guarded_liftM o _

theorem mapE_congrT {α β : Type} (f g : α → M β) (hb : ∀ x st, PrefRel (handle o (f x) st) (handle o (g x) st))
    (hg : ∀ x, Guarded o (g x)) :
    ∀ xs st, PrefRel (handle o (mapE f xs) st) (handle o (mapE g xs) st) := by
  intro xs
  induction xs with
  | nil => intro _; exact prefRel_refl _
  | cons x xs ih =>
    intro st
    simp only [mapE]
    exact prefRel_bind o (hb x st) (fun y s1 _ =>
      prefRel_bind o (ih s1) (fun ys s2 _ => prefRel_refl _) (fun _ => guarded_pure o _))
      (fun _ => guarded_bind o (mapE_guarded o _ hg _) fun _ => guarded_pure o _)

theorem reduceRun_congrT (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, PrefRel (handle o (cP xs) st) (handle o (cQ xs) st)) (hg : ∀ xs, Guarded o (cQ xs)) :
    ∀ st, PrefRel (handle o (reduceRun op vals cP) st) (handle o (reduceRun op vals cQ) st) := by
  intro st
  simp only [reduceRun]
  exact prefRel_bind_same o fun ord s1 _ =>
    prefRel_bind o (mapE_congrT o _ _ (fun p st' => combFold_congrT o cP cQ hb hg _ _ st')
      (fun _ => combFold_guarded o _ hg _ _) _ s1) (fun _ _ _ => prefRel_refl _) (fun _ => guarded_pure o _)

theorem scanRun_congrT (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, PrefRel (handle o (cP xs) st) (handle o (cQ xs) st)) (hg : ∀ xs, Guarded o (cQ xs)) :
    ∀ st, PrefRel (handle o (scanRun op vals cP) st) (handle o (scanRun op vals cQ) st) := by
  intro st
  simp only [scanRun]
  exact prefRel_bind_same o fun ord s1 _ =>
    prefRel_bind o (mapE_congrT o _ _ (fun p st' => combFold_congrT o cP cQ hb hg _ _ st')
      (fun _ => combFold_guarded o _ hg _ _) _ s1) (fun _ _ _ => prefRel_refl _) (fun _ => guarded_pure o _)

theorem redRun_congrT (op : Op) (vals : List Val) (cP cQ : List Val → M (SCtrl × List Val))
    (hb : ∀ xs st, PrefRel (handle o (cP xs) st) (handle o (cQ xs) st)) (hg : ∀ xs, Guarded o (cQ xs)) :
    ∀ st, PrefRel (handle o (redRun op vals cP) st) (handle o (redRun op vals cQ) st) := by
  unfold redRun; split
  · exact scanRun_congrT o op vals cP cQ hb hg
  · exact reduceRun_congrT o op vals cP cQ hb hg

/-! ### Hoisted terms: a failing first-iteration term makes `P` fail before any memory event -/

section
variable (fm : FloatModel) (cx : Ctx)

/-- A run that fails without changing the trace. -/
def FailsQuiet (r : Except Fail α × HS) (s : HS) : Prop :=
  ∃ e s', r = (.error e, s') ∧ s'.trace = s.trace ∧ s'.next = s.next ∧ e ≠ .diverge

theorem prefRel_of_quiet {rP : Except Fail α × HS} {t' : Eff α} {s : HS} (h : FailsQuiet rP s)
    (hg : Guarded o t') : PrefRel rP (handle o t' s) := by
  obtain ⟨e, s', rfl, hs, hn, hd⟩ := h
  refine ⟨fun hok => ?_, fun _ => ?_⟩
  · rcases hok with ⟨_, hh⟩ | hh
    · cases hh
    · simp at hh; exact absurd hh hd
  · obtain ⟨q, hq⟩ := handle_ext o t' s
    refine ⟨q, by simp only; rw [hq, hs], by simp only; rw [hn]; exact next_mono o t' s, fun x hx => ?_⟩
    simp only; rw [hn]; exact hg s x (by rw [newEvs_of hq]; exact hx)

/-- Two runs that fail quietly from the same state relate. -/
theorem prefRel_both_quiet {rP rQ : Except Fail α × HS} {s : HS} (hP : FailsQuiet rP s) (hQ : FailsQuiet rQ s) :
    PrefRel rP rQ := by
  obtain ⟨e, s', rfl, hs, hn, hd⟩ := hP
  obtain ⟨e2, s2, rfl, hs2, hn2, -⟩ := hQ
  refine ⟨fun hok => ?_, fun _ => ⟨[], by simp only; rw [hs, hs2]; simp, by simp only; omega, by simp⟩⟩
  rcases hok with ⟨_, hh⟩ | hh
  · cases hh
  · simp at hh; exact absurd hh hd

theorem failsQuiet_pure_err {sg : Sig} {args : List Nat} {res n : Nat} {k : STree} {ν : AEnv} {st : HS}
    (h : (∀ rs, pureStep fm sg.toOp (args.map ν.get) = .ok rs → rs.length ≠ n)) :
    FailsQuiet (handle o (exec fm cx (.pure sg args res n k) ν) st) st := by
  simp only [exec]
  split
  · rename_i rs h1
    rw [if_neg (h rs h1)]; exact ⟨_, st, rfl, rfl, rfl, by simp⟩
  · exact ⟨_, st, rfl, rfl, rfl, Fail.pure_ne_diverge _⟩

/-- If a term of `t`'s straight-line prefix fails to evaluate, `t` fails without a memory event
(the prefix stops at the first memory operation). -/
theorem prefix_fail : ∀ (t : STree) (m : SMap) (nx : Nat) (μ : Nat → Val) (ν : AEnv) (s : HS),
    Agree fm cx μ m ν → (∀ a, (m a).lt nx = true) →
    ∀ u ∈ prefixTerms t m nx, u.lt nx = true → (∀ v, u.eval fm cx μ ≠ .ok v) →
      FailsQuiet (handle o (exec fm cx t ν) s) s := by
  intro t
  induction t with
  | pure s' args res n k ih =>
    intro m nx μ ν s hA hl u hu hul hf
    have h0 := evalList_of_evalTo (evalTo_map hA args)
    cases h1 : pureStep fm s'.toOp (args.map ν.get) with
    | error _ => exact failsQuiet_pure_err o fm cx (fun rs h => by rw [h1] at h; cases h)
    | ok rs =>
    by_cases h2 : rs.length = n
    rotate_left
    · exact failsQuiet_pure_err o fm cx (fun rs' h => by rw [h1] at h; cases h; exact h2)
    · simp only [prefixTerms, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact absurd (eval_app_eq h0 h1 h2) (hf _)
      · rw [exec_pure_eq fm cx h1 h2]
        exact ih _ nx μ _ s (agree_bind res hA (evalTo_appTerms h0 h1 h2))
          (lt_bindT hl res (appTerms_lt (map_lt hl args))) u hu hul hf
  | mov srcs res k ih =>
    intro m nx μ ν s hA hl u hu hul hf
    simp only [prefixTerms] at hu
    exact ih _ nx μ _ s (agree_bind res hA (evalTo_map hA srcs)) (lt_bindT hl res (map_lt hl srcs)) u hu hul hf
  | bid g res k ih =>
    intro m nx μ ν s hA hl u hu hul hf
    simp only [prefixTerms] at hu
    exact ih _ nx μ _ s (agree_bind res hA (evalTo_bid fm cx g μ)) (lt_bindT hl res (bid_lt nx g)) u hu hul hf
  | mem _ _ _ _ _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | done _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | ite _ _ _ _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | loop _ _ _ _ _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | wloop _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu
  | red _ _ _ _ _ _ _ _ => intro _ _ _ _ _ _ _ u hu; simp [prefixTerms] at hu

/-- `P` at a loop that runs at least once, with a first-iteration term that fails to evaluate:
`P` fails without a memory event. -/
theorem firstIter_fail (P : Side) (nx : Nat) (μ : Nat → Val) (νP : AEnv) (hA : Agree fm cx μ P.map νP)
    (hl : ∀ a, (P.map a).lt nx = true) (s : HS)
    (u : Term) (hu : u ∈ firstIter P nx) (hul : u.lt nx = true) (hf : ∀ v, u.eval fm cx μ ≠ .ok v) :
    FailsQuiet (handle o (exec fm cx P.tree νP) s) s := by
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
        obtain ⟨bound', rfl⟩ : ∃ b', bound = b' + 1 := ⟨bound - 1, by omega⟩
        let cs := scalarTile e (ofInt e.width lo) :: init.map νP.get
        have hat := evalTo_atoms fm cx μ nx cs
        rw [show cs.length = init.length + 1 by simp [cs]] at hat
        have hb := prefix_fail o fm cx body _ (nx + init.length + 1) (extend μ nx cs) _ s
          (agree_bind iv (agree_extend fm cx cs hA hl) hat)
          (lt_bindT (fun a => lt_mono (by omega) _ (hl a)) iv (by
            have := atoms_lt nx (init.length + 1); simpa [Nat.add_assoc] using this))
          u hu (lt_mono (by omega) _ hul)
          (by intro v hv; exact hf v (by rw [← eval_ext fm cx μ (extend μ nx cs) nx (extend_lt μ nx cs) u hul]; exact hv))
        obtain ⟨er, s', hb1, hb2⟩ := hb
        show FailsQuiet (handle o (exec fm cx (.loop uP lb ubd st init iv body res n k) νP) s) s
        simp only [exec]
        rw [handle_bind, handle_lift]
        simp only [AEnv.get, hfb]
        rw [handle_bind]
        simp only [loopIter, show ¬ (lo ≥ hi) by omega, ite_false]
        rw [handle]
        rw [handle_bind]
        simp only [List.length_map, ite_true]
        rw [hb1]
        exact ⟨er, s', rfl, hb2⟩
    · simp at hu
  | _ => simp [firstIter] at hu

end

/-! ### Store refinement in prefix form -/

/-- Store lanes whose active lanes are free of poison (the store's value check passed). -/
theorem storeLanes_refT (p v v' : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat)
    (hr : ∀ (i x : Nat), v.lanes[i]! = Lane.v x → v'.lanes[i]! = Lane.v x) :
    ∀ is, (∀ i ∈ is, laneActive m i = true → (v.lanes[i]!).isPoison = false) →
      ∀ st, PrefRel (handle o (storeLanes p v m pe deps is) st) (handle o (storeLanes p v' m pe deps is) st) := by
  intro is
  induction is with
  | nil => intro _ _; exact prefRel_refl _
  | cons i is ih =>
    intro hnp st
    have hnp' : ∀ j ∈ is, laneActive m j = true → (v.lanes[j]!).isPoison = false :=
      fun j hj => hnp j (List.mem_cons_of_mem _ hj)
    simp only [storeLanes]
    by_cases hc : laneActive m i = true
    · simp only [hc, ite_true]
      cases hv : v.lanes[i]! with
      | poison => have := hnp i (List.mem_cons_self) hc; rw [hv] at this; cases this
      | v x =>
        rw [hr i x hv]
        exact prefRel_bind_same o fun _ s' _ => ih hnp' s'
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact ih hnp' st

theorem storeStep_refT (p v v' : Tile) (ms ds : List Val)
    (hr : ∀ (i x : Nat), v.lanes[i]! = Lane.v x → v'.lanes[i]! = Lane.v x) (st : HS) :
    PrefRel (handle o (storeStep p v ms ds) st) (handle o (storeStep p v' ms ds) st) := by
  unfold storeStep
  refine prefRel_bind_same o fun a s1 _ => ?_
  obtain ⟨m, pe, deps⟩ := a
  simp only
  cases hv : storeValOk p v m with
  | error e =>
    refine prefRel_of_quiet o (s := s1) ⟨e.pure, s1, ?_, rfl, rfl, Fail.pure_ne_diverge e⟩
      (guarded_bind o (guarded_liftM o _) fun _ => guarded_freshInst_bind o _)
    rw [handle_bind, handle_lift]
  | ok u =>
    cases u
    have hnp : ∀ i ∈ List.range p.lanes.size, laneActive m i = true → (v.lanes[i]!).isPoison = false := by
      intro i hi ha
      unfold storeValOk at hv
      split at hv
      · cases hv
      · rename_i hn
        cases hp : (v.lanes[i]!).isPoison
        · rfl
        · exfalso; apply hn
          exact List.any_eq_true.mpr ⟨i, hi, by simp [ha, hp]⟩
    rw [storeValOk_ref p v v' m hr hv, hv]
    refine prefRel_bind_same o fun _ s1' _ => ?_
    refine prefRel_bind_same o fun inst s2 _ => ?_
    exact prefRel_bind o (storeLanes_refT o p v v' m pe deps hr _ hnp s2) (fun _ _ _ => prefRel_refl _)
      (fun _ => guarded_pure o _)

theorem memStep_store_refT (fm : FloatModel) (op : Op) (h : op.short = "store_ptr_tko") (hw : isWeakOp op = true)
    (r : List Nat) (hs : segsOf op = 1 :: 1 :: r)
    (a vP vQ : Val) (tl : List Val) (hr : LRef vQ vP) (st : HS) :
    PrefRel (handle o (memStep fm op (a :: vP :: tl)) st) (handle o (memStep fm op (a :: vQ :: tl)) st) := by
  simp only [memStep, h, hw, hs, splitSegs_11, if_true]
  exact storeStep_refT o _ _ _ _ _ (fun i x hx => hr i x hx) st

/-! ### The checker in lockstep -/

section
variable (fm : FloatModel) (cx : Ctx) (pts : List Ty)

/-- What `cmp` establishes in the full model: `P`'s run relates to `Q`'s (`PrefRel`). -/
def SoundT (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term) : Prop :=
  ∀ μ νP νQ, Inv fm cx pts μ nx P νP Q νQ pc D → ∀ st,
    PrefRel (handle o (exec fm cx P.tree νP) st) (handle o (exec fm cx Q.tree νQ) st)

theorem soundT_sound {P Q : Side} {nx : Nat} {pc : List (Term × Bool)} {D : List Term}
    (h : SoundT o fm cx pts P Q nx pc D) : Sound fm cx o pts P Q nx pc D :=
  fun μ νP νQ hinv st hok => (h μ νP νQ hinv st).ok hok


theorem cmpQ_soundT (lax : Bool) (hlax : lax = true → fm.strictUB = false)
    (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool)
    (hrec : ∀ P Q nx pc D, rec P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D)
    (hsplitT : ∀ P Q nx pc D, splitRule pts rec P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D)
    (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term)
    (h : cmpQ lax pts rec P Q nx pc D = true) : SoundT o fm cx pts P Q nx pc D := by
  rcases P with ⟨tP, mP⟩
  rcases Q with ⟨tQ, mQ⟩
  intro μ νP νQ hinv st
  cases tQ with
  | pure s' args res n k =>
    simp only [cmpQ] at h
    show PrefRel (handle o (exec fm cx tP νP) st) (handle o (exec fm cx (.pure s' args res n k) νQ) st)
    cases hsd : selDecided pc s' (args.map mQ) n with
    | some t =>
      rw [hsd] at h
      obtain ⟨hmem, v, hv, hex⟩ := select_step fm cx hinv.aQ (fun p hp => (hinv.hpc p hp).2) hsd
      rw [hex]
      exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP,
        agree_bind res hinv.aQ (evalTo_cons.mpr ⟨hv, ⟨rfl, fun i h1 _ => absurd h1 (by simp)⟩⟩), hinv.lP,
        lt_bindT hinv.lQ res (fun t' ht' => by
          simp only [List.mem_singleton] at ht'; subst ht'; exact map_lt hinv.lQ args _ hmem),
        hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
    | none =>
    rw [hsd] at h
    simp only [orL_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hob, hk⟩ := h
    have h0 := evalList_of_evalTo (evalTo_map hinv.aQ args)
    by_cases hev : ∃ v, (Term.app s' (args.map mQ) n 0).eval fm cx μ = .ok v
    · obtain ⟨v, hv⟩ := hev
      obtain ⟨vs, rs, h1, h2, h3⟩ := eval_app_ok hv
      rw [h0] at h1; cases h1
      rw [exec_pure_eq fm cx h2 h3]
      exact hrec _ _ _ _ _ hk μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_appTerms h0 h2 h3), hinv.lP,
        lt_bindT hinv.lQ res (appTerms_lt (map_lt hinv.lQ args)), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
    · -- the term fails to evaluate: only possible for a hoisted first-iteration term
      have hnv : ∀ v, (Term.app s' (args.map mQ) n 0).eval fm cx μ ≠ .ok v := fun v hv => hev ⟨v, hv⟩
      have hfi : Term.app s' (args.map mQ) n 0 ∈ firstIter ⟨tP, mP⟩ nx := by
        rcases hob with hm | hc | hi | hvw | hfi | hlx
        · exact absurd (hinv.hD _ hm).2 hev
        · exact absurd (closedOk_sound fm cx hc μ) hev
        · exfalso; apply hev
          simp only [infallible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
          obtain ⟨hn1, hi⟩ := hi
          have : ∃ rs, pureStep fm s'.toOp (args.map νQ.get) = .ok rs ∧ rs.length = 1 := by
            rcases hi with (hi | ⟨ha, hf⟩) | hfl
            · exact pureStep_infallible fm s'.toOp _ hi
            · exact arith_infallible fm s'.toOp _ ha hf
            · exact float_infallible fm s'.toOp _ hfl
          obtain ⟨rs, h1, h2⟩ := this
          exact ⟨_, eval_app_eq h0 h1 (by rw [h2, hn1])⟩
        · exfalso; apply hev
          obtain ⟨hn1, rs, h1, h2⟩ := viewOk_step fm cx hinv.aQ hvw
          exact ⟨_, eval_app_eq h0 h1 (by rw [h2, hn1])⟩
        · exact hfi
        · exfalso; apply hev
          simp only [Bool.and_eq_true, laxArith, beq_iff_eq] at hlx
          obtain ⟨hl1, hn1, ha⟩ := hlx
          obtain ⟨rs, h1, h2⟩ := arith_infallible_lax fm s'.toOp (args.map νQ.get) ha (hlax hl1)
          exact ⟨_, eval_app_eq h0 h1 (by rw [h2, hn1])⟩
      have hP := firstIter_fail o fm cx ⟨tP, mP⟩ nx μ νP hinv.aP hinv.lP st _ hfi
        (by simp only [Term.lt]; exact (ltList_iff _ _).mpr (map_lt hinv.lQ args)) hnv
      have hQ := failsQuiet_pure_err o fm cx (k := k) (res := res) (st := st)
        (fun rs h1 h2 => hnv _ (eval_app_eq h0 h1 h2))
      exact prefRel_both_quiet hP hQ
  | mov srcs res k =>
    simp only [cmpQ] at h
    exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_map hinv.aQ srcs), hinv.lP,
      lt_bindT hinv.lQ res (map_lt hinv.lQ srcs), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
  | bid g res k =>
    simp only [cmpQ] at h
    exact hrec _ _ _ _ _ h μ νP _ ⟨hinv.aP, agree_bind res hinv.aQ (evalTo_bid fm cx g μ), hinv.lP,
      lt_bindT hinv.lQ res (bid_lt nx g), hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
  | ite c t e =>
    simp only [cmpQ] at h
    have go : ∀ b, (∃ v x, (mQ c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b) →
        rec ⟨tP, mP⟩ ⟨if b then t else e, mQ⟩ nx pc D = true →
        PrefRel (handle o (exec fm cx tP νP) st) (handle o (exec fm cx (.ite c t e) νQ) st) := by
      intro b hf hr
      rw [ite_known fm cx o hinv.aQ hf st]
      exact hrec _ _ _ _ _ hr μ νP νQ ⟨hinv.aP, hinv.aQ, hinv.lP, hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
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
      show PrefRel (handle o (pure (cP, vsP.map νP.get)) st) (handle o (pure (cP, vs.map νQ.get)) st)
      rw [values_eq fm cx hinv.aP hinv.aQ hv]; exact prefRel_refl _
    | _ => simp [cmpQ] at h
  | mem s' args res n k =>
    cases tP with
    | mem sP argsP resP nP kP =>
      simp only [cmpQ, orL_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨hs, hn⟩, hargs⟩, hk⟩ := h
      subst hs hn
      have hm1 : PrefRel (handle o (memStep fm sP.toOp (argsP.map νP.get)) st)
          (handle o (memStep fm sP.toOp (args.map νQ.get)) st) := by
        rcases hargs with hargs | hargs | hargs
        · rw [values_eq fm cx hinv.aP hinv.aQ hargs]; exact prefRel_refl _
        · simp only [storeRef, Bool.and_eq_true, beq_iff_eq] at hargs
          obtain ⟨⟨⟨hsh, hwk⟩, hseg⟩, hm⟩ := hargs
          obtain ⟨r, hr⟩ : ∃ r, segsOf sP.toOp = 1 :: 1 :: r := by
            revert hseg; generalize segsOf sP.toOp = l
            match l with
            | 1 :: 1 :: r => intro _; exact ⟨r, rfl⟩
            | [] | [_] | 0 :: _ | 1 :: 0 :: _ | 1 :: (_ + 2) :: _ | (_ + 2) :: _ => intro h; simp [seg11] at h
          split at hm
          · rename_i a v tl a' v' tl'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨⟨ha, htl⟩, hv⟩ := hm
            have e1 := values_eq fm cx hinv.aP hinv.aQ (as := [a]) (bs := [a']) (by simp [ha])
            have e2 := values_eq fm cx hinv.aP hinv.aQ htl
            simp only [List.map_cons, List.map_cons, List.cons.injEq, List.map_nil, and_true] at e1
            simp only [List.map_cons]
            rw [← e1, ← e2]
            exact memStep_store_refT o fm sP.toOp hsh hwk r hr _ _ _ _
              (lref_sound fm cx 8 _ _ _ _ hv (hinv.aQ v') (hinv.aP v)) st
          · cases hm
        · have e := argsEq_sound fm cx pts hinv.hp (fun p hp => (hinv.hpc p hp).2) _ _ _ _ hargs
            (evalList_of_evalTo (evalTo_map hinv.aP argsP)) (evalList_of_evalTo (evalTo_map hinv.aQ args))
          rw [← e]; exact prefRel_refl _
      show PrefRel (handle o (exec fm cx (.mem sP argsP resP nP kP) νP) st) (handle o (exec fm cx (.mem sP args res nP k) νQ) st)
      rw [exec_mem_eq, exec_mem_eq]
      refine prefRel_bind o hm1 (fun rs st' _ => ?_) (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_liftM o _))
      by_cases hl : rs.length = nP
      · simp only [hl, ite_true]
        have hfacts := inv_facts_extend fm cx (k := nP) rs hinv.hpc hinv.hD
        have hat := evalTo_atoms fm cx μ nx rs
        rw [hl] at hat
        exact hrec _ _ _ _ _ hk (extend μ nx rs) _ _
          ⟨agree_bind resP (agree_extend fm cx rs hinv.aP hinv.lP) hat,
           agree_bind res (agree_extend fm cx rs hinv.aQ hinv.lQ) hat,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
           hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st'
      · simp only [hl, ite_false]; exact prefRel_refl _
    | _ => simp [cmpQ] at h
  | loop u lb ub' st0 init iv body res n k =>
    cases tP with
    | loop uP lbP ubP stP initP ivP bodyP resP nP kP =>
      simp only [cmpQ, orL_eq] at h
      rcases Bool.or_eq_true_iff.mp h with h | hsplit
      rotate_left
      · exact hsplitT _ _ nx pc D hsplit μ νP νQ hinv st
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu, hn⟩, hm⟩, hlb⟩, hub⟩, hst⟩, hinit⟩, hbody⟩, hk⟩ := h
      subst hu hn
      have v1 : νQ.get lb = νP.get lbP := agree_eval fm cx hinv.aQ (a := lb) (by show (mQ lb).eval fm cx μ = _; rw [← hlb]; exact hinv.aP lbP)
      have v2 : νQ.get ub' = νP.get ubP := agree_eval fm cx hinv.aQ (a := ub') (by show (mQ ub').eval fm cx μ = _; rw [← hub]; exact hinv.aP ubP)
      have v3 : νQ.get st0 = νP.get stP := agree_eval fm cx hinv.aQ (a := st0) (by show (mQ st0).eval fm cx μ = _; rw [← hst]; exact hinv.aP stP)
      have v4 := (values_eq fm cx hinv.aP hinv.aQ hinit).symm
      show PrefRel (handle o (exec fm cx (.loop uP lbP ubP stP initP ivP bodyP resP nP kP) νP) st)
        (handle o (exec fm cx (.loop uP lb ub' st0 init iv body res nP k) νQ) st)
      simp only [exec]
      rw [v1, v2, v3, v4]
      refine prefRel_bind_same o fun r st1 _ => ?_
      obtain ⟨e, lo, hi, stp, maxv, bound⟩ := r
      simp only
      refine prefRel_bind o (loopIter_congrT o
        (fun i carried => if carried.length = initP.length then
          exec fm cx bodyP (bindN νP ivP (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity"))
        (fun i carried => if carried.length = init.length then
          exec fm cx body (bindN νQ iv (scalarTile e (ofInt e.width i) :: carried)) else .fail (.ub "loop arity"))
        stp hi maxv (by
          intro i cs st2
          by_cases hc : cs.length = initP.length
          · simp only [hc, hm, ite_true]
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
               by simpa [Nat.add_assoc] using hfacts.1, by simpa [Nat.add_assoc] using hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2
          · have hc' : ¬ cs.length = init.length := by rw [hm]; exact hc
            simp only [hc, hc', ite_false]; exact prefRel_refl _)
        (fun _ _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
        bound lo (initP.map νP.get) st1) (fun vs st' _ => ?_) (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
      by_cases hl : vs.length = nP
      · simp only [hl, ite_true]
        have hfacts := inv_facts_extend fm cx (k := nP) vs hinv.hpc hinv.hD
        have hat := evalTo_atoms fm cx μ nx vs
        rw [hl] at hat
        exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
          ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
           agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
           hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st'
      · simp only [hl, ite_false]; exact prefRel_refl _
    | _ => simp [cmpQ] at h
  | wloop init bargs body res n k =>
    cases tP with
    | wloop initP bargsP bodyP resP nP kP =>
      simp only [cmpQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hn, hm⟩, hinit⟩, hbody⟩, hk⟩ := h
      subst hn
      have v4 := (values_eq fm cx hinv.aP hinv.aQ hinit).symm
      show PrefRel (handle o (exec fm cx (.wloop initP bargsP bodyP resP nP kP) νP) st)
        (handle o (exec fm cx (.wloop init bargs body res nP k) νQ) st)
      simp only [exec]
      rw [v4]
      refine prefRel_bind o (loopWhile_congrT o
        (fun carried => if carried.length = initP.length then
          exec fm cx bodyP (bindN νP bargsP carried) else .fail (.ub "loop arity"))
        (fun carried => if carried.length = init.length then
          exec fm cx body (bindN νQ bargs carried) else .fail (.ub "loop arity"))
        (by
          intro cs st2
          by_cases hc : cs.length = initP.length
          · simp only [hc, hm, ite_true]
            have hat := evalTo_atoms fm cx μ nx cs
            rw [hc] at hat
            have hfacts := inv_facts_extend fm cx (k := initP.length) cs hinv.hpc hinv.hD
            exact hrec _ _ _ _ _ hbody _ _ _
              ⟨agree_bind bargsP (agree_extend fm cx _ hinv.aP hinv.lP) hat,
               agree_bind bargs (agree_extend fm cx _ hinv.aQ hinv.lQ) hat,
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) bargsP (atoms_lt nx initP.length),
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) bargs (atoms_lt nx initP.length),
               hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2
          · have hc' : ¬ cs.length = init.length := by rw [hm]; exact hc
            simp only [hc, hc', ite_false]; exact prefRel_refl _)
        (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
        loopBound (initP.map νP.get) st) (fun r st' _ => ?_) (fun r => by
          cases r with
          | none => exact guarded_pure o _
          | some _ => exact guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
      cases r with
      | none => exact prefRel_refl _
      | some vs =>
        simp only
        by_cases hl : vs.length = nP
        · simp only [hl, ite_true]
          have hfacts := inv_facts_extend fm cx (k := nP) vs hinv.hpc hinv.hD
          have hat := evalTo_atoms fm cx μ nx vs
          rw [hl] at hat
          exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
            ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
             agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx nP),
             lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx nP),
             hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st'
        · simp only [hl, ite_false]; exact prefRel_refl _
    | _ => simp [cmpQ] at h
  | red s' args bargs body res k =>
    cases tP with
    | red sP argsP bargsP bodyP resP kP =>
      simp only [cmpQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hs, hm⟩, hargs⟩, hbody⟩, hk⟩ := h
      subst hs
      have hvals := values_eq fm cx hinv.aP hinv.aQ hargs
      show PrefRel (handle o (exec fm cx (.red sP argsP bargsP bodyP resP kP) νP) st)
        (handle o (exec fm cx (.red sP args bargs body res k) νQ) st)
      simp only [exec]
      rw [← hvals]
      refine prefRel_bind o (redRun_congrT o sP.toOp (argsP.map νP.get)
        (fun xs => if xs.length = bargsP.length then exec fm cx bodyP (bindN νP bargsP.head! xs) else .fail (.ub "reduce arity"))
        (fun xs => if xs.length = bargs.length then exec fm cx body (bindN νQ bargs.head! xs) else .fail (.ub "reduce arity"))
        (by
          intro xs st2
          by_cases hc : xs.length = bargsP.length
          · simp only [hc, hm, ite_true]
            have hat := evalTo_atoms fm cx μ nx xs
            rw [hc] at hat
            have hfacts := inv_facts_extend fm cx (k := bargsP.length) xs hinv.hpc hinv.hD
            exact hrec _ _ _ _ _ hbody _ _ _
              ⟨agree_bind _ (agree_extend fm cx _ hinv.aP hinv.lP) hat,
               agree_bind _ (agree_extend fm cx _ hinv.aQ hinv.lQ) hat,
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) _ (atoms_lt nx bargsP.length),
               lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) _ (atoms_lt nx bargsP.length),
               hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st2
          · have hc' : ¬ xs.length = bargs.length := by rw [hm]; exact hc
            simp only [hc, hc', ite_false]; exact prefRel_refl _)
        (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
        st) (fun vs st' _ => ?_) (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
      by_cases hl : vs.length = sP.outs.length
      · simp only [hl, ite_true]
        have hfacts := inv_facts_extend fm cx (k := sP.outs.length) vs hinv.hpc hinv.hD
        have hat := evalTo_atoms fm cx μ nx vs
        rw [hl] at hat
        exact hrec _ _ _ _ _ hk (extend μ nx vs) _ _
          ⟨agree_bind resP (agree_extend fm cx vs hinv.aP hinv.lP) hat,
           agree_bind res (agree_extend fm cx vs hinv.aQ hinv.lQ) hat,
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lP a)) resP (atoms_lt nx _),
           lt_bindT (fun a => lt_mono (by omega) _ (hinv.lQ a)) res (atoms_lt nx _),
           hfacts.1, hfacts.2, pf_ext hinv.hp hinv.hpl _, by have := hinv.hpl; omega⟩ st'
      · simp only [hl, ite_false]; exact prefRel_refl _
    | _ => simp [cmpQ] at h

end

section
variable (fm : FloatModel) (cx : Ctx) (pts : List Ty)

/-- The split rule in lockstep, for every `rec` that is (taken as a hypothesis here and proved as
`splitRule_soundT`). -/
def SplitT : Prop :=
  ∀ (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool),
    (∀ P Q nx pc D, rec P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D) →
    ∀ P Q nx pc D, splitRule pts rec P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D

theorem cmp_soundT (hsp : SplitT o fm cx pts) (lax : Bool) (hlax : lax = true → fm.strictUB = false) :
    ∀ f P Q nx pc D, cmp lax pts f P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D := by
  intro f
  induction f with
  | zero => intro P Q nx pc D h; simp [cmp] at h
  | succ f ih =>
    intro P Q nx pc D h
    have hq : ∀ P' Q', cmpQ lax pts (cmp lax pts f) P' Q' nx pc D = true → SoundT o fm cx pts P' Q' nx pc D :=
      fun P' Q' h' => cmpQ_soundT o fm cx pts lax hlax _ (fun P Q nx pc D h => ih P Q nx pc D h)
        (hsp _ (fun P Q nx pc D h => ih P Q nx pc D h)) _ _ _ _ _ h'
    rcases P with ⟨tP, mP⟩
    cases tP with
    | pure s' args res n k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st
      show PrefRel (handle o (exec fm cx (.pure s' args res n k) νP) st) (handle o (exec fm cx Q.tree νQ) st)
      cases hsd : selDecided pc s' (args.map mP) n with
      | some t =>
        rw [hsd] at h
        obtain ⟨hmem, v, hv, hex⟩ := select_step fm cx hinv.aP (fun p hp => (hinv.hpc p hp).2) hsd
        rw [hex]
        exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_cons.mpr ⟨hv, ⟨rfl, fun i h1 _ => absurd h1 (by simp)⟩⟩),
          hinv.aQ, lt_bindT hinv.lP res (fun t' ht' => by
            simp only [List.mem_singleton] at ht'; subst ht'; exact map_lt hinv.lP args _ hmem),
          hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
      | none =>
      rw [hsd] at h
      have h0 := evalList_of_evalTo (evalTo_map hinv.aP args)
      cases h1 : pureStep fm s'.toOp (args.map νP.get) with
      | error _ =>
        exact prefRel_of_quiet o (failsQuiet_pure_err o fm cx (fun rs h => by rw [h1] at h; cases h))
          (exec_guarded o fm cx _ _)
      | ok rs =>
      by_cases h2 : rs.length = n
      rotate_left
      · exact prefRel_of_quiet o (failsQuiet_pure_err o fm cx (fun rs' h => by rw [h1] at h; cases h; exact h2))
          (exec_guarded o fm cx _ _)
      rw [exec_pure_eq fm cx h1 h2]
      refine ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_appTerms h0 h1 h2), hinv.aQ,
        lt_bindT hinv.lP res (appTerms_lt (map_lt hinv.lP args)), hinv.lQ, hinv.hpc, ?_, hinv.hp, hinv.hpl⟩ st
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨by simp only [Term.lt]; exact (ltList_iff _ _).mpr (map_lt hinv.lP args), _, eval_app_eq h0 h1 h2⟩
      · exact hinv.hD t ht
    | mov srcs res k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st
      exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_map hinv.aP srcs), hinv.aQ,
        lt_bindT hinv.lP res (map_lt hinv.lP srcs), hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
    | bid g res k =>
      simp only [cmp] at h
      intro μ νP νQ hinv st
      exact ih _ _ _ _ _ h μ _ νQ ⟨agree_bind res hinv.aP (evalTo_bid fm cx g μ), hinv.aQ,
        lt_bindT hinv.lP res (bid_lt nx g), hinv.lQ, hinv.hpc, hinv.hD, hinv.hp, hinv.hpl⟩ st
    | ite c t e =>
      simp only [cmp] at h
      intro μ νP νQ hinv st
      have go : ∀ b pc', (∃ v x, (mP c).eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = b) →
          (∀ p ∈ pc', p.1.lt nx = true ∧
            ∃ v x, p.1.eval fm cx μ = .ok v ∧ condBit v.tileD = .ok x ∧ (x % 2 == 1) = p.2) →
          cmp lax pts f ⟨if b then t else e, mP⟩ Q nx pc' D = true →
          PrefRel (handle o (exec fm cx (.ite c t e) νP) st) (handle o (exec fm cx Q.tree νQ) st) := by
        intro b pc' hf hpc' hr
        rw [ite_known fm cx o hinv.aP hf st]
        have := ih _ _ _ _ _ hr μ νP νQ ⟨hinv.aP, hinv.aQ, hinv.lP, hinv.lQ, hpc', hinv.hD, hinv.hp, hinv.hpl⟩ st
        cases b <;> exact this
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
      cases hx : condBit (νP c).tileD with
      | error err =>
        refine prefRel_of_quiet o ⟨err.pure, st, ?_, rfl, rfl, Fail.pure_ne_diverge err⟩ (exec_guarded o fm cx _ _)
        rw [handle_ite, hx]
      | ok x =>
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
    | done _ _ => simp only [cmp] at h; exact hq _ _ h
    | mem _ _ _ _ _ => simp only [cmp] at h; exact hq _ _ h
    | loop _ _ _ _ _ _ _ _ _ _ => simp only [cmp] at h; exact hq _ _ h
    | red _ _ _ _ _ _ => simp only [cmp] at h; exact hq _ _ h
    | wloop _ _ _ _ _ _ => simp only [cmp] at h; exact hq _ _ h

end

theorem iterL_guarded (b : Int → List Val → M (SCtrl × List Val)) (hb : ∀ j cs, Guarded o (b j cs)) :
    ∀ (n : Nat) (i : Int) (cs : List Val), Guarded o (iterL b i n cs) := by
  intro n
  induction n with
  | zero => intro _ _; exact guarded_pure o _
  | succ n ih =>
    intro i cs
    simp only [iterL]
    refine guarded_tick o _ (guarded_bind o (hb i cs) fun ⟨c, vs⟩ => ?_)
    cases c with
    | cont => exact ih _ _
    | _ => exact guarded_liftM o _

theorem iterL_congrT (bP bQ : Int → List Val → M (SCtrl × List Val)) (hg : ∀ j cs, Guarded o (bQ j cs)) :
    ∀ (n : Nat) (i : Int), (∀ j cs st, i ≤ j → j < i + n → PrefRel (handle o (bP j cs) st) (handle o (bQ j cs) st)) →
      ∀ cs st, PrefRel (handle o (iterL bP i n cs) st) (handle o (iterL bQ i n cs) st) := by
  intro n
  induction n with
  | zero => intro _ _ _ _; exact prefRel_refl _
  | succ n ih =>
    intro i hb cs st
    simp only [iterL]
    rw [handle_tick, handle_tick]
    refine prefRel_bind o (hb i cs st (Int.le_refl _) (by omega)) (fun ⟨cc, vs⟩ st' _ => ?_) (fun ⟨cc, vs⟩ => ?_)
    · cases cc with
      | cont => exact ih (i + 1) (fun j cs' st'' h1 h2 => hb j cs' st'' (by omega) (by omega)) vs st'
      | _ => exact prefRel_refl _
    · cases cc with
      | cont => exact iterL_guarded o _ hg _ _ _
      | _ => exact guarded_liftM o _

section
variable (fm : FloatModel) (cx : Ctx) (pts : List Ty)

theorem splitRule_soundT (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool)
    (hrec : ∀ P Q nx pc D, rec P Q nx pc D = true → SoundT o fm cx pts P Q nx pc D)
    (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term)
    (h : splitRule pts rec P Q nx pc D = true) : SoundT o fm cx pts P Q nx pc D := by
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
      intro μ νP νQ hinv st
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
        show PrefRel (handle o (exec fm cx (.loop u lb ub stb init iv bodyT res n k) νP) st)
          (handle o (exec fm cx (.loop u lb1 ub1 st1 init1 iv1 body1 res1 n
            (.loop u lb2 ub2 st2 init2 iv2 body2 res2 n kQ)) νQ) st)
        simp only [exec, AEnv.get]
        conv => arg 2; rw [vlb1, hvm, vst1, elo, est, handle_bind, handle_lift, hfb1]
        conv => arg 1; rw [elo, ehi, est, handle_bind, handle_lift,
          forBounds_scalar u tlo thi tst w xlo xhi xst helo hslo hshi hsst hllo hlhi hlst hpos]
        simp only
        rw [hstp]
        simp only [Int.ediv_one]
        have hmn : interp (!u) w (if (("mini" == "mini") == decide (interp (!u) w xk ≤ interp (!u) w xhi)) = true then xk else xhi)
            = min (interp (!u) w xk) (interp (!u) w xhi) := by
          split <;> rename_i hc <;> simp at hc <;> omega
        rw [hmn]
        generalize hloE : interp (!u) w xlo = lo
        generalize hhiE : interp (!u) w xhi = hi at hhm hmn ⊢
        generalize hkE : interp (!u) w xk = kI at hmn ⊢
        generalize hmxE : (if u = true then 2 ^ w - 1 else 2 ^ (w - 1) - 1 : Int) = maxv at hhm ⊢
        conv => arg 1; rw [loopIter_iterL _ hi maxv hhm _ lo _ _ rfl (by omega)]
        conv => arg 2; rw [loopIter_iterL _ (min kI hi) maxv (by omega) _ lo _ _ rfl (by omega)]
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
              PrefRel (handle o (exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs))) st')
                (handle o (exec fm cx bodyQ (bindN νQb ivQ (scalarTile (.int w) (ofInt (ElemTy.int w).width j) :: cs))) st') := by
          intro nb μb mQb νQb bodyQ ivQ bb hnb hμb hAQ hlQ hr j cs st' hj1 hj2 hcmp hcl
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
             pf_ext hpfb (by have := hinv.hpl; omega) _, by have := hinv.hpl; omega⟩ st'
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
        conv => arg 1; rw [hsplit, handle_bind_congr o (iterL_split o _ _ _ lo _ st), handle_bind_assoc]
        refine prefRel_bind o (iterL_congrT o (fun i carried => if carried.length = init.length then
            exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) (fun i carried => if carried.length = init.length then
            exec fm cx body1 (bindN νQ iv1 (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) (fun _ _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _)) (min kI hi - lo).toNat lo (by
              intro j cs st' hj1 hj2
              by_cases hcl : cs.length = init.length
              · simp only [hcl, ite_true]
                exact agree nx μ mQ νQ body1 iv1 _ (Nat.le_refl _) (fun _ _ => rfl) hinv.aQ hinv.lQ h32 j cs st'
                  hj1 (by omega) (hcmp1 j (by omega)) hcl
              · simp only [hcl, ite_false]; exact prefRel_refl _)
            (List.map νP.get init) st) (fun cs1 sA _ => ?_) (fun cs1 => guarded_ite o
              (guarded_bind o (guarded_liftM o _) fun r => by
                rcases r with ⟨_, _, _, _, _, _⟩
                exact guarded_bind o (loopIter_guarded o _ _ _ _ (fun _ _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _)) _ _ _)
                  (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _)))
              (guarded_fail o _))
        by_cases hlen1 : cs1.length = n
        rotate_left
        · -- the first part ends with the wrong arity: both fail here, without events
          have hne : ¬ cs1.length = init.length := by rw [← h5]; exact hlen1
          refine prefRel_both_quiet (s := sA) ?_ (by rw [if_neg hlen1]; exact ⟨_, _, rfl, rfl, rfl, by simp⟩)
          rcases Nat.eq_zero_or_pos (hi - max kI lo).toNat with hc0 | hc0
          · rw [hc0]; simp only [iterL]; rw [handle_bind]; simp only [pure, handle, hlen1, ite_false]
            exact ⟨_, _, rfl, rfl, rfl, by simp⟩
          · obtain ⟨c', hc'⟩ : ∃ c', (hi - max kI lo).toNat = c' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
            rw [hc']; simp only [iterL]; rw [handle_bind, handle_tick, handle_bind]
            simp only [hne, ite_false, handle]
            exact ⟨_, _, rfl, rfl, rfl, by simp⟩
        simp only [hlen1, ite_true]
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
        conv => arg 2; rw [hvM, vub2, vst2, ehi, est, handle_bind, handle_lift, hfb2]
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
        have hk2 : ∀ vsF sB, PrefRel (handle o (if vsF.length = n then exec fm cx k (bindN νP res vsF) else Eff.fail (Fail.ub "loop arity")) sB)
            (handle o (if vsF.length = n then exec fm cx kQ (bindN (bindN νQ res1 cs1) res2 vsF) else Eff.fail (Fail.ub "loop arity")) sB) := by
          intro vsF sB
          by_cases hlenF : vsF.length = n
          rotate_left
          · simp only [hlenF, ite_false]; exact prefRel_refl _
          simp only [hlenF, ite_true]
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
             by have := hinv.hpl; omega⟩ sB
        rcases Nat.eq_zero_or_pos (hi - max kI lo).toNat with hc0 | hc0
        · rw [hc0]; simp only [iterL]
          exact prefRel_bind o (prefRel_refl _) (fun vsF sB _ => hk2 vsF sB)
            (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
        · have hstart : lo + ((min kI hi - lo).toNat : Int) = max kI lo := by omega
          conv => arg 1; rw [hstart]
          refine prefRel_bind o (iterL_congrT o (fun i carried => if carried.length = init.length then
            exec fm cx bodyT (bindN νP iv (scalarTile (.int w) (ofInt (ElemTy.int w).width i) :: carried))
            else Eff.fail (Fail.ub "loop arity")) _ (fun _ _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _)) _ _ (by
              intro j cs st' hj1 hj2
              by_cases hcl : cs.length = init.length
              · simp only [hcl, ite_true]
                exact agree (nx + n) (extend μ nx cs1) _ _ body2 iv2 _ (by omega) (extend_lt μ nx cs1) hAQ2 hlQ2 h33
                  j cs st' (by omega) (by omega) (hcmp2 j (by omega)) hcl
              · simp only [hcl, ite_false]; exact prefRel_refl _) cs1 sA) (fun vsF sB _ => hk2 vsF sB)
            (fun _ => guarded_ite o (exec_guarded o fm cx _ _) (guarded_fail o _))
    · cases h
  · cases h

/-- The split rule in lockstep. -/
theorem splitT : SplitT o fm cx pts := fun rec hrec P Q nx pc D h => splitRule_soundT o fm cx pts rec hrec P Q nx pc D h

end

/-! ### Whole kernels in lockstep -/

theorem runBlocks_congrT (fm : FloatModel) (KP KQ : Kernel) (L : Launch) (hp : KP.params = KQ.params)
    (hb : ∀ (cx : Ctx) st, PrefRel (handle o (exec fm cx KP.body (bindN (fun _ => default) 0 (paramVals KP L))) st)
      (handle o (exec fm cx KQ.body (bindN (fun _ => default) 0 (paramVals KP L))) st)) :
    ∀ k st, PrefRel (handle o (runBlocks fm KP L k) st) (handle o (runBlocks fm KQ L k) st) := by
  have hpv : paramVals KQ L = paramVals KP L := by simp [paramVals, hp]
  intro k
  induction k with
  | zero => intro _; exact prefRel_refl _
  | succ k ih =>
    intro st
    simp only [runBlocks]
    rw [hpv]
    refine prefRel_bind o (ih st) (fun _ s1 _ => ?_) (fun _ =>
      guarded_bind o (guarded_setBlk o _ _ (guarded_ret o _)) fun _ =>
        guarded_bind o (exec_guarded o fm _ _ _) fun ⟨c, _⟩ => by
          cases c <;> first | exact guarded_pure o _ | exact guarded_liftM o _)
    refine prefRel_bind_same o fun _ s2 _ => ?_
    exact prefRel_bind o (hb _ s2) (fun _ _ _ => prefRel_refl _) (fun ⟨c, _⟩ => by
      cases c <;> first | exact guarded_pure o _ | exact guarded_liftM o _)

/-- **Lockstep soundness of the checker.** If `check P Q`, then for every float model, launch,
oracle and state: when `P` completes, `Q`'s run is identical, and when `P` fails, `P`'s trace is a
prefix of `Q`'s. -/
theorem check_soundT (P Q : Op) (h : check P Q = true) (fm : FloatModel) (L : Launch) (st : HS) :
    PrefRel (handle o (program fm P L) st) (handle o (program fm Q L) st) := by
  unfold check at h
  unfold program
  cases hP : elabKernel P with
  | none => simp [hP] at h
  | some KP =>
    cases hQ : elabKernel Q with
    | none => simp [hP, hQ] at h
    | some KQ =>
      simp only [hP, hQ, checkKernels, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hp, hc⟩ := h
      apply runBlocks_congrT o fm KP KQ L hp _ L.grid st
      intro cx st'
      have hinv := initial_inv fm cx KP.params (tP := KP.body) (tQ := KQ.body) KP.params.length (paramVals KP L)
        (paramVals_length KP L) (paramVals_fit KP L) (Nat.le_refl _)
      rw [← hp] at hc
      exact cmp_soundT o fm cx KP.params (splitT o fm cx KP.params) false (by simp) _ _ _ _ _ _ hc _ _ _ hinv st'

end TIV.Meta
