/-
Token closure: in interpreter traces, token dependencies are transitively closed, which
is the `DepsClosed` hypothesis of `Meta.Weak.weak_compat`.

A memory operation's events depend on the union `D` of its input token's instances, and its output
token is its own instance followed by `D`. Pure steps make tokens only as unions of input tokens
(`join_tokens`, MD-25 ops, `print_tko`), as the empty token (`make_token`), or by passing an input
value through (`select` on a scalar condition, `assume`). So every token names a set of instances
that contains the dependencies of each of its instances' events (`TokOK`), and so does every
event's dependency list (`TrOK`); transitivity of restricted program order follows (`depsClosed`).
-/
import TIV.Meta.Lockstep
import TIV.Meta.WeakCompat
import TIV.Meta.Full

namespace TIV.Meta.Tok

open TIV TIV.Sem TIV.Meta

/-- A set `T` of instances is closed in `tr`: it contains the dependencies of every event of its
instances. -/
def TokOK (tr : List Event) (T : List Nat) : Prop := ∀ e ∈ tr, e.inst ∈ T → ∀ d ∈ e.deps, d ∈ T

/-- A value is a closed token of allocated instances, or not a token. -/
def VOK (s : HS) (v : Val) : Prop := ∀ T, v = .token T → TokOK s.trace.toList T ∧ ∀ i ∈ T, i < s.next

/-- Every event's dependencies are closed, its instance is allocated, and it depends only on earlier
instances. -/
def TrDeps (s : HS) : Prop :=
  ∀ c ∈ s.trace.toList, TokOK s.trace.toList c.deps ∧ c.inst < s.next ∧ c.inst ≤ s.cur ∧ ∀ d ∈ c.deps, d < c.inst

/-- Within one list of events, a read and a write at one address carry one RMW tag. -/
def PairOK (q : List Event) : Prop :=
  ∀ r ∈ q, ∀ w ∈ q, r.kind = .read → w.kind = .write → ∃ p, r.rmw = some p ∧ w.rmw = some p

/-- Instance structure: a read and a write of one instance are one atomic lane's RMW pair (atomics
have at most one active lane, MD-22; instance ids are unique within a run, across tile blocks too). -/
def InstOK (tr : List Event) : Prop :=
  ∀ r ∈ tr, ∀ w ∈ tr, r.kind = .read → w.kind = .write → r.inst = w.inst →
    ∃ p, r.rmw = some p ∧ w.rmw = some p

/-- The run invariant: token closure and instance structure. -/
def TrOK (s : HS) : Prop := TrDeps s ∧ InstOK s.trace.toList

/-! ### Pure steps make no new kind of token -/

/-- `v` is an input value, or a token every instance of which comes with a whole input token. -/
def TokFrom (vals : List Val) (v : Val) : Prop :=
  v ∈ vals ∨ ∀ T, v = .token T → ∀ i ∈ T, ∃ T', Val.token T' ∈ vals ∧ i ∈ T' ∧ ∀ j ∈ T', j ∈ T

theorem tokFrom_union (vals : List Val) :
    TokFrom vals (.token (vals.flatMap fun v => match v with | .token d => d | _ => [])) := by
  refine Or.inr fun T hT i hi => ?_
  cases hT
  obtain ⟨v, hv, hi'⟩ := List.mem_flatMap.mp hi
  cases v with
  | token d => exact ⟨d, hv, hi', fun j hj => List.mem_flatMap.mpr ⟨_, hv, hj⟩⟩
  | _ => simp at hi'

theorem default_not_token : ∀ T, (default : Val) ≠ .token T := by intro T h; cases h

theorem tokFrom_getD (vals : List Val) (i : Nat) : TokFrom vals (vals[i]?.getD default) := by
  cases h : vals[i]? with
  | none => exact Or.inr fun T hT => absurd hT (default_not_token T)
  | some v => exact Or.inl (List.mem_of_getElem? h)

theorem tokFrom_tile (vals : List Val) (t : Tile) : TokFrom vals (.tile t) := Or.inr fun T h => by cases h

theorem constStep_tok (op : Op) (rs : List Val) (h : constStep op = .ok rs) : ∀ v ∈ rs, ∀ T, v ≠ .token T := by
  unfold constStep at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; intro v hv T; simp at hv; subst hv; intro h; cases h) | (cases h) | skip

theorem tensorShapeStep_tile {tv : TensorView} {outs : List Ty} {rs : List Val}
    (h : tensorShapeStep tv outs = .ok rs) : ∀ v ∈ rs, ∃ t, v = .tile t := by
  intro v hv
  unfold tensorShapeStep at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals (simp only [List.mem_map] at hv; obtain ⟨⟨_, t⟩, _, rfl⟩ := hv; split <;> exact ⟨_, rfl⟩)

theorem indexShapeStep_tile {pv : PartitionView} {outs : List Ty} {rs : List Val}
    (h : indexShapeStep pv outs = .ok rs) : ∀ v ∈ rs, ∃ t, v = .tile t := by
  intro v hv
  unfold indexShapeStep at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals (simp only [List.mem_map] at hv; obtain ⟨⟨_, t⟩, _, rfl⟩ := hv; split <;> exact ⟨_, rfl⟩)

set_option maxHeartbeats 4000000 in
theorem pureStep_tok (fm : FloatModel) (op : Op) (vals rs : List Val) (h : pureStep fm op vals = .ok rs) :
    ∀ v ∈ rs, TokFrom vals v := by
  unfold pureStep at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; intro v hv; simp at hv; first | (rcases hv with rfl | rfl | rfl <;> simp [TokFrom] <;> done) | (subst hv; simp [TokFrom]; done) | (subst hv) | skip)
    | (cases h)
    | skip
  all_goals first
    | (intro v hv; exact Or.inr fun T hT => absurd hT (constStep_tok _ _ ‹_› v hv T))
    | exact tokFrom_getD _ _
    | exact tokFrom_union _
    | (rename_i hv; simp only [List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact tokFrom_tile _ _)
    | (obtain ⟨_, b, _, rfl⟩ := ‹∃ a b, _›; split <;> exact tokFrom_tile _ _)
    | exact fun v hv => match tensorShapeStep_tile h v hv with | ⟨t, ht⟩ => ht ▸ tokFrom_tile _ t
    | exact fun v hv => match indexShapeStep_tile h v hv with | ⟨t, ht⟩ => ht ▸ tokFrom_tile _ t

/-! ### Runs only extend the trace with new instances -/

variable (o : Oracle)

/-- `s'` extends `s`: the trace grows only by events of instances at least `s.next`. -/
structure Ext (s s' : HS) : Prop where
  tr : ∃ q, s'.trace.toList = s.trace.toList ++ q ∧ ∀ e ∈ q, s.next ≤ e.inst
  nx : s.next ≤ s'.next

theorem ext_refl (s : HS) : Ext s s := ⟨⟨[], by simp, by simp⟩, Nat.le_refl _⟩

theorem ext_trans {s1 s2 s3 : HS} (h1 : Ext s1 s2) (h2 : Ext s2 s3) : Ext s1 s3 := by
  obtain ⟨⟨q1, e1, h1q⟩, n1⟩ := h1
  obtain ⟨⟨q2, e2, h2q⟩, n2⟩ := h2
  refine ⟨⟨q1 ++ q2, by rw [e2, e1]; simp, fun e he => ?_⟩, by omega⟩
  rcases List.mem_append.mp he with he | he
  · exact h1q e he
  · have := h2q e he; omega

theorem ext_of_guarded {t : Eff α} (hg : Guarded o t) (s : HS) : Ext s (handle o t s).2 := by
  obtain ⟨q, hq⟩ := handle_ext o t s
  exact ⟨⟨q, hq, fun e he => hg s e (by rw [newEvs_of hq]; exact he)⟩, next_mono o t s⟩

theorem tokOK_ext {s s' : HS} (h : Ext s s') {T : List Nat} (hT : TokOK s.trace.toList T) (hb : ∀ i ∈ T, i < s.next) :
    TokOK s'.trace.toList T := by
  obtain ⟨⟨q, hq, hqi⟩, -⟩ := h
  intro e he hi d hd
  rw [hq] at he
  rcases List.mem_append.mp he with he | he
  · exact hT e he hi d hd
  · have := hqi e he; have := hb _ hi; omega

theorem vok_ext {s s' : HS} (h : Ext s s') {v : Val} (hv : VOK s v) : VOK s' v := by
  intro T hT
  obtain ⟨h1, h2⟩ := hv T hT
  exact ⟨tokOK_ext h h1 h2, fun i hi => Nat.lt_of_lt_of_le (h2 i hi) h.nx⟩

theorem vok_of_tokFrom {s : HS} {vals : List Val} (hv : ∀ v ∈ vals, VOK s v) {v : Val} (h : TokFrom vals v) : VOK s v := by
  rcases h with h | h
  · exact hv v h
  · intro T hT
    have hu := h T hT
    refine ⟨fun e he hi d hd => ?_, fun i hi => ?_⟩
    · obtain ⟨T', hT', hi', hsub⟩ := hu _ hi
      exact hsub d ((hv _ hT' T' rfl).1 e he hi' d hd)
    · obtain ⟨T', hT', hi', -⟩ := hu _ hi
      exact (hv _ hT' T' rfl).2 i hi'

theorem vok_tile (s : HS) (t : Tile) : VOK s (.tile t) := fun T h => by cases h

/-! ### Lane loops push events of the current instance with fixed dependencies -/

/-- Running `t` pushes only events of the current instance with dependencies `D` (below it), and
allocates nothing. -/
def PushD (D : List Nat) (t : Eff α) : Prop :=
  ∀ s, ∃ q, (handle o t s).2.trace.toList = s.trace.toList ++ q ∧
    (∀ e ∈ q, e.inst = s.cur ∧ e.deps = D.filter (· < s.cur)) ∧
    (handle o t s).2.cur = s.cur ∧ (handle o t s).2.next = s.next

theorem pushD_ret (D : List Nat) (a : α) : PushD o D (Eff.ret a) := fun s => ⟨[], by simp [handle], by simp, rfl, rfl⟩
theorem pushD_pure (D : List Nat) (a : α) : PushD o D (pure a : Eff α) := pushD_ret o D a
theorem pushD_fail (D : List Nat) (e : Fail) : PushD o D (Eff.fail e : Eff α) := fun s => ⟨[], by simp [handle], by simp, rfl, rfl⟩
theorem pushD_liftM (D : List Nat) (x : PM α) : PushD o D (liftM x) := by
  intro s; rw [handle_lift]; cases x <;> exact ⟨[], by simp, by simp, rfl, rfl⟩

theorem pushD_bind {D : List Nat} {t : Eff α} {f : α → Eff β} (h1 : PushD o D t) (h2 : ∀ a, PushD o D (f a)) :
    PushD o D (t >>= f) := by
  intro s
  rw [handle_bind]
  obtain ⟨q1, e1, hq1, c1, n1⟩ := h1 s
  cases hP : handle o t s with
  | mk r s1 =>
    rw [hP] at e1 c1 n1
    simp only at e1 c1 n1
    cases r with
    | ok a =>
      obtain ⟨q2, e2, hq2, c2, n2⟩ := h2 a s1
      refine ⟨q1 ++ q2, by simp only; rw [e2, e1]; simp, fun e he => ?_, by simp only; rw [c2, c1], by simp only; rw [n2, n1]⟩
      rcases List.mem_append.mp he with he | he
      · exact hq1 e he
      · rw [← c1]; exact hq2 e he
    | error _ => exact ⟨q1, e1, hq1, c1, n1⟩

theorem pushD_ite {D : List Nat} {c : Prop} [Decidable c] {a b : Eff α} (ha : PushD o D a) (hb : PushD o D b) :
    PushD o D (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem pushD_rd (D : List Nat) (addr : Nat) (e : ElemTy) : PushD o D (rd addr e D) := by
  intro s
  simp only [rd, handle]
  split
  · exact ⟨[], by simp, by simp, rfl, rfl⟩
  · refine ⟨[_], by simp [HS.pushRead]; exact rfl, fun x hx => ?_, rfl, rfl⟩
    simp at hx; subst hx; simp [HS.readEv, HS.event]

theorem pushD_wr (D : List Nat) (addr : Nat) (e : ElemTy) (v : Nat) : PushD o D (wr addr e v D) := by
  intro s
  simp only [wr, handle]
  split
  · exact ⟨[], by simp, by simp, rfl, rfl⟩
  · refine ⟨[_], by simp [HS.pushWrite]; exact rfl, fun x hx => ?_, rfl, rfl⟩
    simp at hx; subst hx; simp [HS.event]

theorem pushD_rdA (D : List Nat) (a : MemAttr) (addr : Nat) (e : ElemTy) : PushD o D (rdA a addr e D) := by
  intro s
  simp only [rdA, handle]
  split
  · exact ⟨[], by simp, by simp, rfl, rfl⟩
  · refine ⟨[_], by simp [HS.pushRead]; exact rfl, fun x hx => ?_, rfl, rfl⟩
    simp at hx; subst hx; simp [HS.readEv, HS.event]

theorem pushD_wrA (D : List Nat) (a : MemAttr) (addr : Nat) (e : ElemTy) (v : Nat) : PushD o D (wrA a addr e v D) := by
  intro s
  simp only [wrA, handle]
  split
  · exact ⟨[], by simp, by simp, rfl, rfl⟩
  · refine ⟨[_], by simp [HS.pushWrite]; exact rfl, fun x hx => ?_, rfl, rfl⟩
    simp at hx; subst hx; simp [HS.event]

theorem pushD_unspec (D : List Nat) : PushD o D unspecValue := by
  intro s; simp only [unspecValue, handle]; exact ⟨[], by simp, by simp, by simp, by simp⟩

/-! ### Segments of an operand list are operands -/

theorem mem_splitSegs {α : Type} (segs : List Nat) (xs : List α) (k : Nat) :
    ∀ x ∈ (splitSegs segs xs).getD k [], x ∈ xs := by
  unfold splitSegs
  suffices h : ∀ (acc : List (List α) × List α), (∀ l ∈ acc.1, ∀ x ∈ l, x ∈ xs) → (∀ x ∈ acc.2, x ∈ xs) →
      ∀ l ∈ (segs.foldl (fun (acc : List (List α) × List α) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) acc).1, ∀ x ∈ l, x ∈ xs by
    intro x hx
    have hk := h ([], xs) (by simp) (fun x hx => hx)
    cases hl : ((segs.foldl _ ([], xs)).1)[k]? with
    | none => rw [List.getD_eq_getElem?_getD, hl] at hx; simp at hx
    | some l => rw [List.getD_eq_getElem?_getD, hl] at hx; exact hk l (List.mem_of_getElem? hl) x hx
  induction segs with
  | nil => intro acc h1 _; exact h1
  | cons n ns ih =>
    intro acc h1 h2
    simp only [List.foldl]
    refine ih _ (fun l hl x hx => ?_) (fun x hx => h2 x (List.mem_of_mem_drop hx))
    rcases List.mem_append.mp hl with hl | hl
    · exact h1 l hl x hx
    · simp at hl; subst hl; exact h2 x (List.mem_of_mem_take hx)

/-! ### The lane loops of every memory operation -/

/-- Closes `PushD` goals built from binds, conditionals and matches over the access primitives. -/
macro "pushd" : tactic => `(tactic| repeat (first
  | exact pushD_pure _ _ _ | exact pushD_ret _ _ _ | exact pushD_liftM _ _ _ | exact pushD_unspec _ _
  | exact pushD_rd _ _ _ _ | exact pushD_wr _ _ _ _ _ | exact pushD_rdA _ _ _ _ _ | exact pushD_wrA _ _ _ _ _ _
  | refine pushD_bind _ ?_ (fun _ => ?_) | refine pushD_ite _ ?_ ?_ | split | assumption | (apply_assumption)))

theorem storeLanes_pushD (p v : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is, PushD o D (storeLanes p v m pe D is) := by
  intro is
  induction is with
  | nil => exact pushD_pure o D ()
  | cons i is ih => simp only [storeLanes, storeLane]; pushd

theorem storeLanesA_pushD (a : MemAttr) (p v : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is, PushD o D (storeLanesA a p v m pe D is) := by
  intro is
  induction is with
  | nil => exact pushD_pure o D ()
  | cons i is ih => simp only [storeLanesA]; pushd

theorem storeViewLanes_pushD (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (D : List Nat) :
    ∀ is, PushD o D (storeViewLanes v addrs e D is) := by
  intro is
  induction is with
  | nil => exact pushD_pure o D ()
  | cons i is ih => simp only [storeViewLanes]; pushd

theorem storeViewLanesA_pushD (a : MemAttr) (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (D : List Nat) :
    ∀ is, PushD o D (storeViewLanesA a v addrs e D is) := by
  intro is
  induction is with
  | nil => exact pushD_pure o D ()
  | cons i is ih => simp only [storeViewLanesA]; pushd

theorem loadPtrLanes_pushD (p : Tile) (m pad : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushD o D (loadPtrLanes p m pad pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushD_pure o D acc
  | cons i is ih => intro acc; simp only [loadPtrLanes]; pushd

theorem loadPtrLanesA_pushD (a : MemAttr) (p : Tile) (m pad : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushD o D (loadPtrLanesA a p m pad pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushD_pure o D acc
  | cons i is ih => intro acc; simp only [loadPtrLanesA]; pushd

theorem loadViewLanes_pushD (e : ElemTy) (pad : Option Nat) (D : List Nat) :
    ∀ xs acc, PushD o D (loadViewLanes e pad D xs acc) := by
  intro xs
  induction xs with
  | nil => intro acc; exact pushD_pure o D acc
  | cons x xs ih => intro acc; simp only [loadViewLanes]; pushd

theorem loadViewLanesA_pushD (a : MemAttr) (e : ElemTy) (pad : Option Nat) (D : List Nat) :
    ∀ xs acc, PushD o D (loadViewLanesA a e pad D xs acc) := by
  intro xs
  induction xs with
  | nil => intro acc; exact pushD_pure o D acc
  | cons x xs ih => intro acc; simp only [loadViewLanesA]; pushd

theorem casLanes_pushD (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushD o D (casLanes a p cmp val m pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushD_pure o D acc
  | cons i is ih => intro acc; simp only [casLanes]; pushd

theorem rmwLanes_pushD (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushD o D (rmwLanes fm a mode p arg m pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushD_pure o D acc
  | cons i is ih => intro acc; simp only [rmwLanes]; pushd

/-! ### Which events a lane loop pushes -/

/-- Every event `t` pushes satisfies `P`. -/
def PushP (P : Event → Prop) (t : Eff α) : Prop :=
  ∀ s, ∃ q, (handle o t s).2.trace.toList = s.trace.toList ++ q ∧ ∀ e ∈ q, P e

theorem pushP_ret (P : Event → Prop) (a : α) : PushP o P (Eff.ret a) := fun s => ⟨[], by simp [handle], by simp⟩
theorem pushP_pure (P : Event → Prop) (a : α) : PushP o P (pure a : Eff α) := pushP_ret o P a
theorem pushP_liftM (P : Event → Prop) (x : PM α) : PushP o P (liftM x) := by
  intro s; rw [handle_lift]; cases x <;> exact ⟨[], by simp, by simp⟩
theorem pushP_unspec (P : Event → Prop) : PushP o P unspecValue := by
  intro s; simp only [unspecValue, handle]; exact ⟨[], by simp, by simp⟩
theorem pushP_bind {P : Event → Prop} {t : Eff α} {f : α → Eff β} (h1 : PushP o P t) (h2 : ∀ a, PushP o P (f a)) :
    PushP o P (t >>= f) := by
  intro s
  rw [handle_bind]
  obtain ⟨q1, e1, hq1⟩ := h1 s
  cases hP : handle o t s with
  | mk r s1 =>
    rw [hP] at e1
    simp only at e1
    cases r with
    | ok a =>
      obtain ⟨q2, e2, hq2⟩ := h2 a s1
      refine ⟨q1 ++ q2, by simp only; rw [e2, e1]; simp, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hq1 e he
      · exact hq2 e he
    | error _ => exact ⟨q1, e1, hq1⟩
theorem pushP_ite {P : Event → Prop} {c : Prop} [Decidable c] {a b : Eff α} (ha : c → PushP o P a) (hb : ¬ c → PushP o P b) :
    PushP o P (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
theorem pushP_rd {P : Event → Prop} (addr : Nat) (e : ElemTy) (D : List Nat)
    (hP : ∀ x : Event, x.kind = .read → x.addr = addr → P x) : PushP o P (rd addr e D) := by
  intro s; simp only [rd, handle]; split
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[_], by simp [HS.pushRead]; exact rfl, fun x hx => by simp at hx; subst hx; exact hP _ rfl rfl⟩
theorem pushP_wr {P : Event → Prop} (addr : Nat) (e : ElemTy) (v : Nat) (D : List Nat)
    (hP : ∀ x : Event, x.kind = .write → x.addr = addr → P x) : PushP o P (wr addr e v D) := by
  intro s; simp only [wr, handle]; split
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[_], by simp [HS.pushWrite]; exact rfl, fun x hx => by simp at hx; subst hx; exact hP _ rfl rfl⟩
theorem pushP_rdA {P : Event → Prop} (a : MemAttr) (addr : Nat) (e : ElemTy) (D : List Nat)
    (hP : ∀ x : Event, x.kind = .read → x.addr = addr → x.rmw = a.rmw → P x) : PushP o P (rdA a addr e D) := by
  intro s; simp only [rdA, handle]; split
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[_], by simp [HS.pushRead]; exact rfl, fun x hx => by simp at hx; subst hx; exact hP _ rfl rfl rfl⟩
theorem pushP_wrA {P : Event → Prop} (a : MemAttr) (addr : Nat) (e : ElemTy) (v : Nat) (D : List Nat)
    (hP : ∀ x : Event, x.kind = .write → x.addr = addr → x.rmw = a.rmw → P x) : PushP o P (wrA a addr e v D) := by
  intro s; simp only [wrA, handle]; split
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[_], by simp [HS.pushWrite]; exact rfl, fun x hx => by simp at hx; subst hx; exact hP _ rfl rfl rfl⟩

macro "pushp" : tactic => `(tactic| repeat (first
  | exact pushP_pure _ _ _ | exact pushP_ret _ _ _ | exact pushP_liftM _ _ _ | exact pushP_unspec _ _
  | (apply pushP_rd; intro x h1 h2; first | exact h1 | (exact ⟨_, by simp, by assumption, by simp [h1, h2]⟩) | simp_all)
  | (apply pushP_wr; intro x h1 h2; first | exact h1 | simp_all)
  | (apply pushP_rdA; intro x h1 h2 h3; first | exact h1 | simp_all)
  | (apply pushP_wrA; intro x h1 h2 h3; first | exact h1 | simp_all)
  | refine pushP_bind _ ?_ (fun _ => ?_) | (refine pushP_ite _ (fun _ => ?_) (fun _ => ?_)) | split | (apply_assumption)))

theorem loadPtrLanes_reads (p : Tile) (m pad : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushP o (·.kind = .read) (loadPtrLanes p m pad pe D is acc) := by
  intro is; induction is with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons i is ih => intro acc; simp only [loadPtrLanes]; pushp
theorem loadPtrLanesA_reads (a : MemAttr) (p : Tile) (m pad : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushP o (·.kind = .read) (loadPtrLanesA a p m pad pe D is acc) := by
  intro is; induction is with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons i is ih => intro acc; simp only [loadPtrLanesA]; pushp
theorem loadViewLanes_reads (e : ElemTy) (pad : Option Nat) (D : List Nat) :
    ∀ xs acc, PushP o (·.kind = .read) (loadViewLanes e pad D xs acc) := by
  intro xs; induction xs with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons x xs ih => intro acc; simp only [loadViewLanes]; pushp
theorem loadViewLanesA_reads (a : MemAttr) (e : ElemTy) (pad : Option Nat) (D : List Nat) :
    ∀ xs acc, PushP o (·.kind = .read) (loadViewLanesA a e pad D xs acc) := by
  intro xs; induction xs with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons x xs ih => intro acc; simp only [loadViewLanesA]; pushp
theorem storeLanes_writes (p v : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is, PushP o (·.kind = .write) (storeLanes p v m pe D is) := by
  intro is; induction is with
  | nil => exact pushP_pure o _ ()
  | cons i is ih => simp only [storeLanes, storeLane]; pushp
theorem storeLanesA_writes (a : MemAttr) (p v : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is, PushP o (·.kind = .write) (storeLanesA a p v m pe D is) := by
  intro is; induction is with
  | nil => exact pushP_pure o _ ()
  | cons i is ih => simp only [storeLanesA]; pushp
theorem storeViewLanes_writes (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (D : List Nat) :
    ∀ is, PushP o (·.kind = .write) (storeViewLanes v addrs e D is) := by
  intro is; induction is with
  | nil => exact pushP_pure o _ ()
  | cons i is ih => simp only [storeViewLanes]; pushp
theorem storeViewLanesA_writes (a : MemAttr) (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (D : List Nat) :
    ∀ is, PushP o (·.kind = .write) (storeViewLanesA a v addrs e D is) := by
  intro is; induction is with
  | nil => exact pushP_pure o _ ()
  | cons i is ih => simp only [storeViewLanesA]; pushp

/-- An atomic lane event: tagged by an active lane, at that lane's address. -/
def LaneEv (p : Tile) (m : Option Tile) (is : List Nat) (e : Event) : Prop :=
  ∃ i ∈ is, laneActive m i = true ∧ e.rmw = some i ∧ e.addr = p.lanes[i]!.bits

theorem casLanes_tagged (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushP o (LaneEv p m is) (casLanes a p cmp val m pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons i is ih =>
    intro acc
    have ih' : ∀ acc, PushP o (LaneEv p m (i :: is)) (casLanes a p cmp val m pe D is acc) := fun acc s => by
      obtain ⟨q, hq, hqe⟩ := ih acc s
      exact ⟨q, hq, fun e he => by obtain ⟨j, hj, h⟩ := hqe e he; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩⟩
    simp only [casLanes]
    split
    · rename_i hact
      refine pushP_bind o (pushP_rdA o _ _ _ _ fun x _ h2 h3 => ⟨i, by simp, hact, h3, h2⟩) fun _ =>
        pushP_bind o (pushP_wrA o _ _ _ _ _ fun x _ h2 h3 => ⟨i, by simp, hact, h3, h2⟩) fun _ => ih' _
    · exact ih' _

theorem rmwLanes_tagged (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushP o (LaneEv p m is) (rmwLanes fm a mode p arg m pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact pushP_pure o _ acc
  | cons i is ih =>
    intro acc
    have ih' : ∀ acc, PushP o (LaneEv p m (i :: is)) (rmwLanes fm a mode p arg m pe D is acc) := fun acc s => by
      obtain ⟨q, hq, hqe⟩ := ih acc s
      exact ⟨q, hq, fun e he => by obtain ⟨j, hj, h⟩ := hqe e he; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩⟩
    simp only [rmwLanes]
    split
    · rename_i hact
      refine pushP_bind o (pushP_rdA o _ _ _ _ fun x _ h2 h3 => ⟨i, by simp, hact, h3, h2⟩) fun _ =>
        pushP_bind o (pushP_liftM o _ _) fun _ =>
        pushP_bind o (pushP_wrA o _ _ _ _ _ fun x _ h2 h3 => ⟨i, by simp, hact, h3, h2⟩) fun _ => ih' _
    · exact pushP_bind o (pushP_unspec o _) fun _ => ih' _

theorem pairOK_of_pushP {P : Event → Prop} {L : Eff β} (h : PushP o P L) (s : HS) (hp : ∀ q, (∀ e ∈ q, P e) → PairOK q) :
    ∀ q, (handle o L s.fresh).2.trace.toList = s.trace.toList ++ q → PairOK q := by
  intro q hq
  obtain ⟨q', hq', hqe⟩ := h s.fresh
  rw [hq] at hq'
  have : q = q' := List.append_cancel_left (by rw [hq']; rfl)
  subst this
  exact hp q hqe

theorem pairOK_reads {q : List Event} (h : ∀ e ∈ q, e.kind = .read) : PairOK q :=
  fun _ _ w hw _ hkw => by rw [h w hw] at hkw; cases hkw
theorem pairOK_writes {q : List Event} (h : ∀ e ∈ q, e.kind = .write) : PairOK q :=
  fun r hr _ _ hkr _ => by rw [h r hr] at hkr; cases hkr

theorem active_unique {p : Tile} {m : Option Tile} (h1 : (activeAddrs p m).length ≤ 1) {i j : Nat}
    (hi : i ∈ List.range p.lanes.size) (hj : j ∈ List.range p.lanes.size) (ha : laneActive m i = true)
    (hb : laneActive m j = true) : i = j := by
  unfold activeAddrs at h1
  rw [List.length_map] at h1
  have hi' : i ∈ (List.range p.lanes.size).filter (laneActive m) := List.mem_filter.mpr ⟨hi, ha⟩
  have hj' : j ∈ (List.range p.lanes.size).filter (laneActive m) := List.mem_filter.mpr ⟨hj, hb⟩
  generalize (List.range p.lanes.size).filter (laneActive m) = l at h1 hi' hj'
  match l, h1 with
  | [], _ => simp at hi'
  | [x], _ => simp at hi' hj'; rw [hi', hj']
  | _ :: _ :: _, h => simp at h

theorem pairOK_lanes {p : Tile} {m : Option Tile} (h1 : (activeAddrs p m).length ≤ 1) {q : List Event}
    (h : ∀ e ∈ q, LaneEv p m (List.range p.lanes.size) e) : PairOK q := by
  intro r hr w hw _ _
  obtain ⟨i, hi, hai, hri, _⟩ := h r hr
  obtain ⟨j, hj, haj, hwj, _⟩ := h w hw
  have := active_unique h1 hi hj hai haj
  subst this
  exact ⟨i, hri, hwj⟩

theorem atomicPre_nodup {p : Tile} {opnds : List Tile} {ms ds : List Val} {r}
    (h : atomicPre p opnds ms ds = .ok r) : (activeAddrs p r.1).length ≤ 1 := by
  unfold atomicPre at h; simp only [bind, Except.bind, pure, Except.pure, noPoison] at h
  repeat' split at h
  all_goals first
    | exact absurd ‹unsup _ = Except.ok _› (by simp [unsup])
    | (cases h; simp_all) | (cases h) | skip

/-! ### Memory steps -/

macro "pre_deps" : tactic => `(tactic| (
  simp only [bind, Except.bind, pure, Except.pure, noPoison] at *
  repeat' split at *
  all_goals first | (rename_i h; cases h; rfl) | (cases ‹Except.error _ = Except.ok _›) | skip))

theorem loadPtrPre_deps {oty : Ty} {p : Tile} {ms pads ds : List Val} {r} (h : loadPtrPre oty p ms pads ds = .ok r) :
    r.2.2.2.1 = tokenDeps ds := by
  unfold loadPtrPre at h; simp only [bind, Except.bind, pure, Except.pure, noPoison] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h) | skip

theorem storePre_deps {p : Tile} {ms ds : List Val} {r} (h : storePre p ms ds = .ok r) : r.2.2 = tokenDeps ds := by
  unfold storePre at h; simp only [bind, Except.bind, pure, Except.pure, noPoison] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h) | skip

theorem loadViewPre_deps {oty : Ty} {inb : Nat → List Bool} {vs idxs ds : List Val} {r}
    (h : loadViewPre oty inb vs idxs ds = .ok r) : r.2.2.1 = tokenDeps ds := by
  unfold loadViewPre at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h) | skip

theorem storeViewPre_deps {inb : Nat → List Bool} {vs idxs ds : List Val} {r}
    (h : storeViewPre inb vs idxs ds = .ok r) : r.2.2 = tokenDeps ds := by
  unfold storeViewPre at h; simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h) | skip

theorem atomicPre_deps {p : Tile} {opnds : List Tile} {ms ds : List Val} {r}
    (h : atomicPre p opnds ms ds = .ok r) : r.2.2 = tokenDeps ds := by
  unfold atomicPre at h; simp only [bind, Except.bind, pure, Except.pure, noPoison] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h) | skip

theorem tokenDeps_ok {s : HS} {ds : List Val} (hv : ∀ v ∈ ds, VOK s v) :
    TokOK s.trace.toList (tokenDeps ds) ∧ ∀ i ∈ tokenDeps ds, i < s.next := by
  unfold tokenDeps
  split
  · exact hv _ (by simp) _ rfl
  · exact ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩

/-- The state after allocating an instance and running a lane loop with closed dependencies. -/
theorem after_lanes {D : List Nat} {L : Eff β} (hl : PushD o D L) (s : HS) (hs' : TrOK s)
    (hD : TokOK s.trace.toList D) (hb : ∀ i ∈ D, i < s.next)
    (hpair : ∀ q, (handle o L s.fresh).2.trace.toList = s.trace.toList ++ q → PairOK q) :
    TrOK (handle o L s.fresh).2 ∧ Ext s (handle o L s.fresh).2 ∧ VOK (handle o L s.fresh).2 (.token (s.next :: D)) := by
  have hs := hs'.1
  obtain ⟨q, hq, hqe, hc, hn⟩ := hl s.fresh
  rw [show s.fresh.trace = s.trace from rfl] at hq
  rw [show s.fresh.cur = s.next from rfl] at hqe hc
  rw [show s.fresh.next = s.next + 1 from rfl] at hn
  have hfil : D.filter (· < s.next) = D := List.filter_eq_self.mpr fun i hi => by simpa using hb i hi
  have hqe' : ∀ e ∈ q, e.inst = s.next ∧ e.deps = D := fun e he => by
    obtain ⟨h1, h2⟩ := hqe e he; exact ⟨h1, by rw [h2, hfil]⟩
  have hold : ∀ x ∈ s.trace.toList, x.inst < s.next := fun x hx => (hs x hx).2.1
  -- closedness of `D` and of `next :: D` in the new trace
  have hDn : TokOK (handle o L s.fresh).2.trace.toList D := by
    intro e he hi d hd
    rw [hq] at he
    rcases List.mem_append.mp he with he | he
    · exact hD e he hi d hd
    · have := (hqe' e he).1; have := hb _ hi; omega
  have hP := hpair q hq
  have hinst : InstOK (handle o L s.fresh).2.trace.toList := by
    intro r hr w hw hkr hkw hi
    rw [hq] at hr hw
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hw with hw | hw
    · exact hs'.2 r hr w hw hkr hkw hi
    · have := hold r hr; have := (hqe' w hw).1; omega
    · have := hold w hw; have := (hqe' r hr).1; omega
    · exact hP r hr w hw hkr hkw
  refine ⟨⟨fun c hc' => ?_, hinst⟩, ⟨⟨q, hq, fun e he => by rw [(hqe' e he).1]; exact Nat.le_refl _⟩, by rw [hn]; omega⟩, fun T hT => ?_⟩
  · rw [hq] at hc'
    rcases List.mem_append.mp hc' with hc' | hc'
    · obtain ⟨h1, h2, h3, h4⟩ := hs c hc'
      refine ⟨fun e he hi d hd => ?_, by rw [hn]; omega, by rw [hc]; omega, h4⟩
      rw [hq] at he
      rcases List.mem_append.mp he with he | he
      · exact h1 e he hi d hd
      · have := (hqe' e he).1; have := h4 _ hi; omega
    · obtain ⟨h1, h2⟩ := hqe' c hc'
      refine ⟨by rw [h2]; exact hDn, by rw [hn, h1]; omega, by rw [hc, h1]; exact Nat.le_refl _, fun d hd => ?_⟩
      rw [h2] at hd; rw [h1]; exact hb d hd
  · cases hT
    refine ⟨fun e he hi d hd => ?_, fun i hi => ?_⟩
    · rw [hq] at he
      rcases List.mem_append.mp he with he | he
      · have hlt := hold e he
        rcases List.mem_cons.mp hi with hi | hi
        · omega
        · exact List.mem_cons_of_mem _ (hD e he hi d hd)
      · rw [(hqe' e he).2] at hd; exact List.mem_cons_of_mem _ hd
    · rw [hn]
      rcases List.mem_cons.mp hi with hi | hi
      · omega
      · have := hb i hi; omega

/-- What a memory step guarantees. -/
def StepOK (t : M (List Val)) (s : HS) : Prop :=
  TrOK (handle o t s).2 ∧ Ext s (handle o t s).2 ∧ ∀ rs, (handle o t s).1 = .ok rs → ∀ v ∈ rs, VOK (handle o t s).2 v

theorem loadPtrStep_ok (oty : Ty) (p : Tile) (ms pads ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (loadPtrStep oty p ms pads ds) s := by
  unfold StepOK loadPtrStep
  rw [handle_bind, handle_lift]
  cases hpre : loadPtrPre oty p ms pads ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pad, pe, deps, shape, e⟩ := b
    have hd : deps = tokenDeps ds := loadPtrPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (loadPtrLanes_pushD o p m pad pe _ (List.range p.lanes.size) #[]) s hs hD hb
      (pairOK_of_pushP o (loadPtrLanes_reads o p m pad pe _ (List.range p.lanes.size) #[]) s fun _ => pairOK_reads)
    cases hL : handle o (loadPtrLanes p m pad pe (tokenDeps ds) (List.range p.lanes.size) #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3


theorem storeStep_ok (p v : Tile) (ms ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (storeStep p v ms ds) s := by
  unfold StepOK storeStep
  rw [handle_bind, handle_lift]
  cases hpre : storePre p ms ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pe, deps⟩ := b
    have hd : deps = tokenDeps ds := storePre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only
    rw [handle_bind, handle_lift]
    cases storeValOk p v m with
    | error e => exact ⟨hs, ext_refl s, by simp⟩
    | ok u =>
      simp only [freshInst]
      rw [handle_bind]
      simp only [handle]
      rw [handle_bind]
      obtain ⟨h1, h2, h3⟩ := after_lanes o (storeLanes_pushD o p v m pe _ (List.range p.lanes.size)) s hs hD hb
        (pairOK_of_pushP o (storeLanes_writes o p v m pe _ (List.range p.lanes.size)) s fun _ => pairOK_writes)
      cases hL : handle o (storeLanes p v m pe (tokenDeps ds) (List.range p.lanes.size)) s.fresh with
      | mk r s2 =>
        rw [hL] at h1 h2 h3
        cases r with
        | error _ => exact ⟨h1, h2, by simp⟩
        | ok _ =>
          simp only [pure, handle]
          refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
          cases hrs
          simp at hv'
          subst hv'
          exact h3

theorem storeStepA_ok (a : MemAttr) (p v : Tile) (ms ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (storeStepA a p v ms ds) s := by
  unfold StepOK storeStepA
  rw [handle_bind, handle_lift]
  cases hpre : storePre p ms ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pe, deps⟩ := b
    have hd : deps = tokenDeps ds := storePre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only
    rw [handle_bind, handle_lift]
    cases storeValOk p v m with
    | error e => exact ⟨hs, ext_refl s, by simp⟩
    | ok u =>
      simp only [freshInst]
      rw [handle_bind]
      simp only [handle]
      rw [handle_bind]
      obtain ⟨h1, h2, h3⟩ := after_lanes o (storeLanesA_pushD o a p v m pe _ (List.range p.lanes.size)) s hs hD hb
        (pairOK_of_pushP o (storeLanesA_writes o a p v m pe _ (List.range p.lanes.size)) s fun _ => pairOK_writes)
      cases hL : handle o (storeLanesA a p v m pe (tokenDeps ds) (List.range p.lanes.size)) s.fresh with
      | mk r s2 =>
        rw [hL] at h1 h2 h3
        cases r with
        | error _ => exact ⟨h1, h2, by simp⟩
        | ok _ =>
          simp only [pure, handle]
          refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
          cases hrs
          simp at hv'
          subst hv'
          exact h3

theorem storeViewStep_ok (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (storeViewStep inb v vs idxs ds) s := by
  unfold StepOK storeViewStep
  rw [handle_bind, handle_lift]
  cases hpre : storeViewPre inb vs idxs ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨pv, addrs, deps⟩ := b
    have hd : deps = tokenDeps ds := storeViewPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only
    rw [handle_bind, handle_lift]
    cases viewValOk v addrs with
    | error e => exact ⟨hs, ext_refl s, by simp⟩
    | ok u =>
      simp only [freshInst]
      rw [handle_bind]
      simp only [handle]
      rw [handle_bind]
      obtain ⟨h1, h2, h3⟩ := after_lanes o (storeViewLanes_pushD o v addrs pv.tv.elem _ (List.range addrs.size)) s hs hD hb
        (pairOK_of_pushP o (storeViewLanes_writes o v addrs pv.tv.elem _ (List.range addrs.size)) s fun _ => pairOK_writes)
      cases hL : handle o (storeViewLanes v addrs pv.tv.elem (tokenDeps ds) (List.range addrs.size)) s.fresh with
      | mk r s2 =>
        rw [hL] at h1 h2 h3
        cases r with
        | error _ => exact ⟨h1, h2, by simp⟩
        | ok _ =>
          simp only [pure, handle]
          refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
          cases hrs
          simp at hv'
          subst hv'
          exact h3

theorem storeViewStepA_ok (a : MemAttr) (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (storeViewStepA a inb v vs idxs ds) s := by
  unfold StepOK storeViewStepA
  rw [handle_bind, handle_lift]
  cases hpre : storeViewPre inb vs idxs ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨pv, addrs, deps⟩ := b
    have hd : deps = tokenDeps ds := storeViewPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only
    rw [handle_bind, handle_lift]
    cases viewValOk v addrs with
    | error e => exact ⟨hs, ext_refl s, by simp⟩
    | ok u =>
      simp only [freshInst]
      rw [handle_bind]
      simp only [handle]
      rw [handle_bind]
      obtain ⟨h1, h2, h3⟩ := after_lanes o (storeViewLanesA_pushD o a v addrs pv.tv.elem _ (List.range addrs.size)) s hs hD hb
        (pairOK_of_pushP o (storeViewLanesA_writes o a v addrs pv.tv.elem _ (List.range addrs.size)) s fun _ => pairOK_writes)
      cases hL : handle o (storeViewLanesA a v addrs pv.tv.elem (tokenDeps ds) (List.range addrs.size)) s.fresh with
      | mk r s2 =>
        rw [hL] at h1 h2 h3
        cases r with
        | error _ => exact ⟨h1, h2, by simp⟩
        | ok _ =>
          simp only [pure, handle]
          refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
          cases hrs
          simp at hv'
          subst hv'
          exact h3

theorem loadPtrStepA_ok (a : MemAttr) (oty : Ty) (p : Tile) (ms pads ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (loadPtrStepA a oty p ms pads ds) s := by
  unfold StepOK loadPtrStepA
  rw [handle_bind, handle_lift]
  cases hpre : loadPtrPre oty p ms pads ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pad, pe, deps, shape, e⟩ := b
    have hd : deps = tokenDeps ds := loadPtrPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (loadPtrLanesA_pushD o a p m pad pe _ (List.range p.lanes.size) #[]) s hs hD hb
      (pairOK_of_pushP o (loadPtrLanesA_reads o a p m pad pe _ (List.range p.lanes.size) #[]) s fun _ => pairOK_reads)
    cases hL : handle o (loadPtrLanesA a p m pad pe (tokenDeps ds) (List.range p.lanes.size) #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3

theorem loadViewStep_ok (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (loadViewStep oty inb vs idxs ds) s := by
  unfold StepOK loadViewStep
  rw [handle_bind, handle_lift]
  cases hpre : loadViewPre oty inb vs idxs ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨pv, addrs, deps, shape, e⟩ := b
    have hd : deps = tokenDeps ds := loadViewPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (loadViewLanes_pushD o pv.tv.elem (paddingBits pv.padding pv.tv.elem) _ addrs.toList #[]) s hs hD hb
      (pairOK_of_pushP o (loadViewLanes_reads o pv.tv.elem (paddingBits pv.padding pv.tv.elem) _ addrs.toList #[]) s fun _ => pairOK_reads)
    cases hL : handle o (loadViewLanes pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds) addrs.toList #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3

theorem loadViewStepA_ok (a : MemAttr) (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (loadViewStepA a oty inb vs idxs ds) s := by
  unfold StepOK loadViewStepA
  rw [handle_bind, handle_lift]
  cases hpre : loadViewPre oty inb vs idxs ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨pv, addrs, deps, shape, e⟩ := b
    have hd : deps = tokenDeps ds := loadViewPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (loadViewLanesA_pushD o a pv.tv.elem (paddingBits pv.padding pv.tv.elem) _ addrs.toList #[]) s hs hD hb
      (pairOK_of_pushP o (loadViewLanesA_reads o a pv.tv.elem (paddingBits pv.padding pv.tv.elem) _ addrs.toList #[]) s fun _ => pairOK_reads)
    cases hL : handle o (loadViewLanesA a pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds) addrs.toList #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3

theorem casStep_ok (a : MemAttr) (p cmp val : Tile) (ms ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (casStep a p cmp val ms ds) s := by
  unfold StepOK casStep
  rw [handle_bind, handle_lift]
  cases hpre : atomicPre p [cmp, val] ms ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pe, deps⟩ := b
    have hnd := atomicPre_nodup hpre
    have hd : deps = tokenDeps ds := atomicPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (casLanes_pushD o a p cmp val m pe _ (List.range p.lanes.size) #[]) s hs hD hb
      (pairOK_of_pushP o (casLanes_tagged o a p cmp val m pe _ (List.range p.lanes.size) #[]) s fun _ => pairOK_lanes hnd)
    cases hL : handle o (casLanes a p cmp val m pe (tokenDeps ds) (List.range p.lanes.size) #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3

theorem rmwStep_ok (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (ms ds : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ ds, VOK s v) : StepOK o (rmwStep fm a mode p arg ms ds) s := by
  unfold StepOK rmwStep
  rw [handle_bind, handle_lift]
  cases hpre : atomicPre p [arg] ms ds with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok b =>
    obtain ⟨m, pe, deps⟩ := b
    have hnd := atomicPre_nodup hpre
    have hd : deps = tokenDeps ds := atomicPre_deps hpre
    subst hd
    obtain ⟨hD, hb⟩ := tokenDeps_ok hv
    simp only [freshInst]
    rw [handle_bind]
    simp only [handle]
    rw [handle_bind]
    obtain ⟨h1, h2, h3⟩ := after_lanes o (rmwLanes_pushD o fm a mode p arg m pe _ (List.range p.lanes.size) #[]) s hs hD hb
      (pairOK_of_pushP o (rmwLanes_tagged o fm a mode p arg m pe _ (List.range p.lanes.size) #[]) s fun _ => pairOK_lanes hnd)
    cases hL : handle o (rmwLanes fm a mode p arg m pe (tokenDeps ds) (List.range p.lanes.size) #[]) s.fresh with
    | mk r s2 =>
      rw [hL] at h1 h2 h3
      cases r with
      | error _ => exact ⟨h1, h2, by simp⟩
      | ok lanes =>
        simp only [pure, handle]
        refine ⟨h1, h2, fun rs hrs v hv' => ?_⟩
        cases hrs
        simp at hv'
        rcases hv' with rfl | rfl
        · exact vok_tile _ _
        · exact h3

set_option maxHeartbeats 4000000 in
theorem stepOK_lift {β : Type} (x : PM β) (f : β → M (List Val)) (s : HS) (hs : TrOK s)
    (h : ∀ r, x = .ok r → StepOK o (f r) s) : StepOK o (liftM x >>= f) s := by
  unfold StepOK
  rw [handle_bind, handle_lift]
  cases hx : x with
  | error e => exact ⟨hs, ext_refl s, by simp⟩
  | ok r => exact h r hx

theorem stepOK_drop (t : M (List Val)) (s : HS) (h : StepOK o t s) : StepOK o (t >>= fun rs => pure (rs.drop 1)) s := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold StepOK
  rw [handle_bind]
  revert h1 h2 h3
  cases handle o t s with
  | mk r s2 =>
    cases r with
    | error _ => intro h1 h2 _; exact ⟨h1, h2, by simp⟩
    | ok rs =>
      intro h1 h2 h3
      simp only [pure, handle]
      exact ⟨h1, h2, fun rs' hrs v' hv' => by cases hrs; exact h3 rs rfl v' (List.mem_of_mem_drop hv')⟩

theorem redViewStep_ok (fm : FloatModel) (a : MemAttr) (mode : Nat) (inb : Nat → List Bool) (v : Tile)
    (vs idxs ds : List Val) (s : HS) (hs : TrOK s) (hv : ∀ v ∈ ds, VOK s v) :
    StepOK o (redViewStep fm a mode inb v vs idxs ds) s := by
  unfold redViewStep
  refine stepOK_lift o _ _ s hs fun ⟨pv, addrs, _⟩ _ => ?_
  refine stepOK_lift o _ _ s hs fun _ _ => ?_
  exact stepOK_drop o _ s (rmwStep_ok o fm a mode _ _ _ ds s hs hv)

theorem memStep_ok (fm : FloatModel) (op : Op) (vals : List Val) (s : HS) (hs : TrOK s)
    (hv : ∀ v ∈ vals, VOK s v) : StepOK o (memStep fm op vals) s := by
  have hseg : ∀ k, ∀ v ∈ (splitSegs (segsOf op) vals).getD k [], VOK s v :=
    fun k v hm => hv v (mem_splitSegs _ _ k v hm)
  unfold memStep
  dsimp only
  split
  · split
    · exact loadPtrStep_ok o _ _ _ _ _ s hs (hseg 3)
    · exact loadPtrStepA_ok o _ _ _ _ _ _ s hs (hseg 3)
  · split
    · exact storeStep_ok o _ _ _ _ s hs (hseg 3)
    · exact storeStepA_ok o _ _ _ _ _ s hs (hseg 3)
  · split
    · exact loadViewStep_ok o _ _ _ _ _ s hs (hseg 2)
    · exact loadViewStepA_ok o _ _ _ _ _ _ s hs (hseg 2)
  · split
    · exact storeViewStep_ok o _ _ _ _ _ s hs (hseg 3)
    · exact storeViewStepA_ok o _ _ _ _ _ _ s hs (hseg 3)
  · exact casStep_ok o _ _ _ _ _ _ s hs (hseg 4)
  · exact rmwStep_ok o _ _ _ _ _ _ _ s hs (hseg 3)
  · exact redViewStep_ok o _ _ _ _ _ _ _ _ s hs (hseg 3)
  · unfold StepOK; rw [handle_lift]; exact ⟨hs, ext_refl s, by simp [unsup]⟩

/-! ### Runs of the interpreter -/

/-- A run preserves `TrOK`, only extends the state, and its result satisfies `Q`. -/
def Run (Q : β → HS → Prop) (t : Eff β) (s : HS) : Prop :=
  TrOK (handle o t s).2 ∧ Ext s (handle o t s).2 ∧ ∀ a, (handle o t s).1 = .ok a → Q a (handle o t s).2

def LOK (vs : List Val) (s : HS) : Prop := ∀ v ∈ vs, VOK s v
def ROK (r : SCtrl × List Val) (s : HS) : Prop := LOK r.2 s
def EnvOK (ν : AEnv) (s : HS) : Prop := ∀ a, VOK s (ν a)

theorem lok_ext {s s' : HS} (h : Ext s s') {vs : List Val} (hv : LOK vs s) : LOK vs s' := fun v hm => vok_ext h (hv v hm)
theorem env_ext {s s' : HS} (h : Ext s s') {ν : AEnv} (hv : EnvOK ν s) : EnvOK ν s' := fun a => vok_ext h (hv a)

theorem env_bindN {s : HS} : ∀ (vs : List Val) (ν : AEnv) (res : Nat), EnvOK ν s → LOK vs s → EnvOK (bindN ν res vs) s := by
  intro vs
  induction vs with
  | nil => intro ν res h _; exact h
  | cons v vs ih =>
    intro ν res h hl
    simp only [bindN]
    refine ih _ _ (fun a => ?_) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [AEnv.set]
    split
    · exact hl v (by simp)
    · exact h a

theorem lok_map {s : HS} {ν : AEnv} (h : EnvOK ν s) (xs : List Nat) : LOK (xs.map ν.get) s := by
  intro v hv; simp only [List.mem_map] at hv; obtain ⟨a, _, rfl⟩ := hv; exact h a

theorem run_bind {Q : α → HS → Prop} {R : β → HS → Prop} {t : Eff α} {f : α → Eff β} {s : HS}
    (h1 : Run o Q t s) (h2 : ∀ a s', Ext s s' → TrOK s' → Q a s' → Run o R (f a) s') : Run o R (t >>= f) s := by
  obtain ⟨t1, e1, q1⟩ := h1
  unfold Run
  rw [handle_bind]
  cases hP : handle o t s with
  | mk r s1 =>
    rw [hP] at t1 e1 q1
    cases r with
    | ok a =>
      obtain ⟨t2, e2, q2⟩ := h2 a s1 e1 t1 (q1 a rfl)
      exact ⟨t2, ext_trans e1 e2, q2⟩
    | error _ => exact ⟨t1, e1, by simp⟩

theorem run_ret {Q : β → HS → Prop} {a : β} {s : HS} (hs : TrOK s) (hq : Q a s) : Run o Q (Eff.ret a) s :=
  ⟨hs, ext_refl s, fun a' h => by simp [handle] at h; subst h; exact hq⟩
theorem run_pure {Q : β → HS → Prop} {a : β} {s : HS} (hs : TrOK s) (hq : Q a s) : Run o Q (pure a : Eff β) s :=
  run_ret o hs hq
theorem run_fail {Q : β → HS → Prop} {e : Fail} {s : HS} (hs : TrOK s) : Run o Q (Eff.fail e : Eff β) s :=
  ⟨hs, ext_refl s, fun a h => by simp [handle] at h⟩
theorem run_liftM {Q : β → HS → Prop} {x : PM β} {s : HS} (hs : TrOK s) (hq : ∀ a, x = .ok a → Q a s) :
    Run o Q (liftM x) s := by
  unfold Run; rw [handle_lift]
  cases x with
  | ok a => exact ⟨hs, ext_refl s, fun a' h => by simp at h; subst h; exact hq _ rfl⟩
  | error e => exact ⟨hs, ext_refl s, fun a' h => by simp at h⟩
theorem run_tick {Q : β → HS → Prop} {k : Unit → Eff β} {s : HS} (h : Run o Q (k ()) s) : Run o Q (Eff.tick k) s := by
  unfold Run at h ⊢; simp only [handle]; exact h
theorem run_ite {Q : β → HS → Prop} {c : Prop} [Decidable c] {a b : Eff β} {s : HS}
    (ha : c → Run o Q a s) (hb : ¬ c → Run o Q b s) : Run o Q (if c then a else b) s := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem run_step {t : M (List Val)} {s : HS} (h : StepOK o t s) : Run o LOK t s := h

theorem run_weaken {Q Q' : β → HS → Prop} {t : Eff β} {s : HS} (h : Run o Q t s) (hq : ∀ a s', Q a s' → Q' a s') :
    Run o Q' t s := ⟨h.1, h.2.1, fun a ha => hq _ _ (h.2.2 a ha)⟩

/-- A loop body that preserves the invariant for every state after `s0`. -/
def BodyOK (s0 : HS) (b : List Val → M (SCtrl × List Val)) : Prop :=
  ∀ cs s', Ext s0 s' → TrOK s' → LOK cs s' → Run o ROK (b cs) s'

theorem loopIter_run (s0 : HS) (b : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i, BodyOK o s0 (b i)) :
    ∀ N iv cs s', Ext s0 s' → TrOK s' → LOK cs s' → Run o LOK (loopIter b stp hi maxv N iv cs) s' := by
  intro N
  induction N with
  | zero => intro _ cs s' _ hs hl; exact run_pure o hs hl
  | succ N ih =>
    intro iv cs s' he hs hl
    simp only [loopIter]
    refine run_ite o (fun _ => run_pure o hs hl) (fun _ => run_tick o (run_bind o (hb iv cs s' he hs hl) fun ⟨c, vs⟩ s2 e2 t2 q2 => ?_))
    cases c with
    | cont =>
      simp only
      refine run_ite o (fun _ => run_bind o (run_liftM o (Q := fun _ _ => False) t2 (fun _ h => by simp [ub] at h))
        fun _ _ _ _ h => h.elim) (fun _ => ih _ _ _ (ext_trans he e2) t2 q2)
    | _ => exact run_liftM o t2 (fun _ h => by simp [ub] at h)

theorem loopWhile_run (s0 : HS) (b : List Val → M (SCtrl × List Val)) (hb : BodyOK o s0 b) :
    ∀ N cs s', Ext s0 s' → TrOK s' → LOK cs s' → Run o (fun r s => ∀ vs, r = some vs → LOK vs s) (loopWhile b N cs) s' := by
  intro N
  induction N with
  | zero => intro cs s' _ hs _; exact run_fail o hs
  | succ N ih =>
    intro cs s' he hs hl
    simp only [loopWhile]
    refine run_tick o (run_bind o (hb cs s' he hs hl) fun ⟨c, vs⟩ s2 e2 t2 q2 => ?_)
    cases c with
    | cont => exact ih _ _ (ext_trans he e2) t2 q2
    | brk => exact run_pure o t2 (fun vs' h => by cases h; exact q2)
    | ret => exact run_pure o t2 (fun vs' h => by cases h)
    | _ => exact run_liftM o t2 (fun _ h => by simp [ub] at h)

theorem combFold_run (s0 : HS) (comb : List Val → M (SCtrl × List Val)) (hb : BodyOK o s0 comb) :
    ∀ es accs s', (∀ e ∈ es, ∀ v ∈ e, ∀ T, v ≠ .token T) → Ext s0 s' → TrOK s' → LOK accs s' →
      Run o LOK (combFold comb es accs) s' := by
  intro es
  induction es with
  | nil => intro accs s' _ _ hs hl; exact run_pure o hs hl
  | cons e es ih =>
    intro accs s' hes he hs hl
    simp only [combFold]
    have hin : LOK ((accs.zip e).flatMap fun (a, x) => [a, x]) s' := by
      intro v hv
      simp only [List.mem_flatMap] at hv
      obtain ⟨⟨a, x⟩, hm, hv⟩ := hv
      simp at hv
      rcases hv with rfl | rfl
      · exact hl _ (List.of_mem_zip hm).1
      · intro T hT; exact absurd hT (hes e (by simp) _ (List.of_mem_zip hm).2 T)
    refine run_bind o (hb _ s' he hs hin) fun ⟨c, vs⟩ s2 e2 t2 q2 => ?_
    cases c with
    | yld => exact ih _ _ (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) (ext_trans he e2) t2 q2
    | _ => exact run_liftM o t2 (fun _ h => by simp [ub] at h)

theorem mapE_run {α β : Type} (Q : β → HS → Prop) (hQ : ∀ b s s', Ext s s' → Q b s → Q b s') (s0 : HS) (f : α → M β)
    (hf : ∀ x s', Ext s0 s' → TrOK s' → Run o Q (f x) s') :
    ∀ xs s', Ext s0 s' → TrOK s' → Run o (fun ys s => ∀ y ∈ ys, Q y s) (mapE f xs) s' := by
  intro xs
  induction xs with
  | nil => intro s' _ hs; exact run_pure o hs (by simp)
  | cons x xs ih =>
    intro s' he hs
    simp only [mapE]
    refine run_bind o (hf x s' he hs) fun y s2 e2 t2 q2 => run_bind o (ih s2 (ext_trans he e2) t2) fun ys s3 e3 t3 q3 => ?_
    refine run_pure o t3 (fun z hz => ?_)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hQ _ _ _ e3 q2
    · exact q3 z hz

theorem reduceRun_run (s0 : HS) (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : BodyOK o s0 comb) (s' : HS) (he : Ext s0 s') (hs : TrOK s') : Run o LOK (reduceRun op vals comb) s' := by
  simp only [reduceRun]
  refine run_bind o (Q := fun _ s => True) ?_ fun ord s1 e1 t1 _ => ?_
  · refine ⟨?_, ?_, fun _ _ => trivial⟩ <;> simp only [handle]
    · exact hs
    · exact ⟨⟨[], by simp, by simp⟩, Nat.le_refl _⟩
  · refine run_bind o (mapE_run o (fun _ _ => True) (fun _ _ _ _ _ => trivial) s1 _ (fun x s2 e2 t2 =>
      run_weaken o (combFold_run o s0 comb hb _ _ s2 (fun e he' v hv T => ?_) (ext_trans (ext_trans he e1) e2) t2 ?_)
        (fun _ _ _ => trivial)) _ s1 (ext_refl _) t1) fun _ s2 _ t2 _ => run_pure o t2 ?_
    · simp only [List.mem_map] at he'
      obtain ⟨_, _, hk⟩ := he'
      rw [← hk] at hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      intro h; cases h
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact vok_tile _ _
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact vok_tile _ _

theorem scanRun_run (s0 : HS) (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : BodyOK o s0 comb) (s' : HS) (he : Ext s0 s') (hs : TrOK s') : Run o LOK (scanRun op vals comb) s' := by
  simp only [scanRun]
  refine run_bind o (Q := fun _ s => True) ?_ fun ord s1 e1 t1 _ => ?_
  · refine ⟨?_, ?_, fun _ _ => trivial⟩ <;> simp only [handle]
    · exact hs
    · exact ⟨⟨[], by simp, by simp⟩, Nat.le_refl _⟩
  · refine run_bind o (mapE_run o (fun _ _ => True) (fun _ _ _ _ _ => trivial) s1 _ (fun x s2 e2 t2 =>
      run_weaken o (combFold_run o s0 comb hb _ _ s2 (fun e he' v hv T => ?_) (ext_trans (ext_trans he e1) e2) t2 ?_)
        (fun _ _ _ => trivial)) _ s1 (ext_refl _) t1) fun _ s2 _ t2 _ => run_pure o t2 ?_
    · simp only [List.mem_map] at he'
      obtain ⟨_, _, hk⟩ := he'
      rw [← hk] at hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      intro h; cases h
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact vok_tile _ _
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact vok_tile _ _

theorem redRun_run (s0 : HS) (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : BodyOK o s0 comb) (s' : HS) (he : Ext s0 s') (hs : TrOK s') : Run o LOK (redRun op vals comb) s' := by
  unfold redRun; split
  · exact scanRun_run o s0 op vals comb hb s' he hs
  · exact reduceRun_run o s0 op vals comb hb s' he hs

theorem exec_ok (fm : FloatModel) (cx : Ctx) :
    ∀ (t : STree) (ν : AEnv) (s : HS), TrOK s → EnvOK ν s → Run o ROK (exec fm cx t ν) s := by
  intro t
  induction t with
  | done c vs => intro ν s hs he; exact run_pure o hs (lok_map he vs)
  | bid g res k ih =>
    intro ν s hs he
    exact ih _ s hs (env_bindN _ _ _ he (fun v hv => by
      simp only [bidVals, List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact vok_tile _ _))
  | mov srcs res k ih => intro ν s hs he; exact ih _ s hs (env_bindN _ _ _ he (lok_map he srcs))
  | pure sg args res n k ih =>
    intro ν s hs he
    simp only [exec]
    split
    · rename_i rs h1
      refine run_ite o (fun _ => ih _ s hs (env_bindN _ _ _ he (fun v hv => vok_of_tokFrom (lok_map he args)
        (pureStep_tok fm _ _ _ h1 v hv)))) (fun _ => run_fail o hs)
    · exact run_fail o hs
  | mem sg args res n k ih =>
    intro ν s hs he
    simp only [exec]
    exact run_bind o (run_step o (memStep_ok o fm _ _ s hs (lok_map he args))) fun rs s1 e1 t1 q1 =>
      run_ite o (fun _ => ih _ s1 t1 (env_bindN _ _ _ (env_ext e1 he) q1)) (fun _ => run_liftM o t1 (fun _ h => by simp [ub] at h))
  | ite c t e iht ihe =>
    intro ν s hs he
    simp only [exec]
    refine run_bind o (run_liftM o (Q := fun _ s' => s' = s) hs (fun _ _ => rfl)) fun _ s1 _ t1 h1 =>
      run_bind o (run_liftM o (Q := fun _ s' => s' = s) t1 (fun _ _ => h1)) fun b s2 _ t2 h2 => ?_
    subst s2
    cases b % 2 == 1
    · exact ihe _ _ t2 he
    · exact iht _ _ t2 he
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro ν s hs he
    simp only [exec]
    refine run_bind o (run_liftM o (Q := fun _ s' => s' = s) hs (fun _ _ => rfl)) fun ⟨e, lo, hi, stp, maxv, bound⟩ s1 _ t1 h1 => ?_
    subst s1
    refine run_bind o (loopIter_run o s _ stp hi maxv (fun i cs s' e' t' l' => run_ite o
        (fun _ => ihb _ s' t' (env_bindN _ _ _ (env_ext e' he) (fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact vok_tile _ _
          · exact l' v hv)))
        (fun _ => run_fail o t')) bound lo _ s (ext_refl s) t1 (lok_map he init)) fun vs s2 e2 t2 q2 =>
      run_ite o (fun _ => ihk _ s2 t2 (env_bindN _ _ _ (env_ext e2 he) q2)) (fun _ => run_fail o t2)
  | wloop init bargs body res n k ihb ihk =>
    intro ν s hs he
    simp only [exec]
    refine run_bind o (loopWhile_run o s _ (fun cs s' e' t' l' => run_ite o
        (fun _ => ihb _ s' t' (env_bindN _ _ _ (env_ext e' he) l')) (fun _ => run_fail o t')) _ _ s (ext_refl s) hs
        (lok_map he init)) fun r s2 e2 t2 q2 => ?_
    cases r with
    | none => exact run_pure o t2 (by simp [ROK, LOK])
    | some vs => exact run_ite o (fun _ => ihk _ s2 t2 (env_bindN _ _ _ (env_ext e2 he) (q2 vs rfl))) (fun _ => run_fail o t2)
  | red sg args bargs body res k ihb ihk =>
    intro ν s hs he
    simp only [exec]
    refine run_bind o (redRun_run o s _ _ _ (fun xs s' e' t' l' => run_ite o
        (fun _ => ihb _ s' t' (env_bindN _ _ _ (env_ext e' he) l')) (fun _ => run_fail o t')) s (ext_refl s) hs)
      fun vs s2 e2 t2 q2 => run_ite o (fun _ => ihk _ s2 t2 (env_bindN _ _ _ (env_ext e2 he) q2)) (fun _ => run_fail o t2)

/-! ### Whole launches -/

theorem depsClosed_of_trOK {s : HS} (h : TrOK s) : Weak.DepsClosed s.trace.toList := by
  intro a _ b hb c hc hab hbc
  simp only [rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, (h.1 c hc).1 b hb hbc.2 _ hab.2⟩

theorem trOK_init (L : Launch) : TrOK L.initState :=
  ⟨fun c hc => by simp [Launch.initState] at hc, fun r hr => by simp [Launch.initState] at hr⟩

theorem env_default (s : HS) : EnvOK (fun _ => default) s := fun _ T h => absurd h (default_not_token T)

theorem paramVals_lok (K : Kernel) (L : Launch) (s : HS) : LOK (paramVals K L) s := by
  intro v hv T hT
  subst hT
  simp only [paramVals, List.mem_mapIdx] at hv
  obtain ⟨i, _, hi⟩ := hv
  revert hi
  split <;> intro hi <;> cases hi

theorem run_setBlk {Q : β → HS → Prop} {b : Nat} {k : Eff β} {s : HS}
    (h : Run o Q k { s with blk := b }) : Run o Q (Eff.setBlk b k) s := by
  unfold Run at h ⊢
  simp only [handle]
  refine ⟨h.1, ?_, h.2.2⟩
  obtain ⟨⟨q, hq, hqi⟩, hn⟩ := h.2.1
  exact ⟨⟨q, hq, hqi⟩, hn⟩

theorem trOK_blk {s : HS} (h : TrOK s) (b : Nat) : TrOK { s with blk := b } := h

theorem block_run_ok (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) (s : HS) (hs : TrOK s) :
    Run o ROK (Eff.setBlk k (.ret ()) >>= fun _ =>
      exec fm { blk := k, grid := L.grid } K.body (bindN (fun _ => default) 0 (paramVals K L))) s :=
  run_bind o (run_setBlk o (run_ret o (Q := fun _ _ => True) (trOK_blk hs k) trivial)) fun _ s1 _ t1 _ =>
    exec_ok o fm _ K.body _ s1 t1 (env_bindN _ _ _ (env_default s1) (paramVals_lok K L s1))

/-- **Token closure of block runs** (the full-model semantics, MD-24). -/
theorem blockRun_closed (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) (b : BlockOracle) :
    Weak.DepsClosed (blockRun fm K L k b).2.trace.toList :=
  depsClosed_of_trOK (block_run_ok b.toOracle fm K L k L.initState (trOK_init L)).1

/-- **Instance structure of block runs:** a read and a write of one instance at one address are one
atomic lane's RMW pair (MD-22). -/
theorem blockRun_inst (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) (b : BlockOracle) :
    InstOK (blockRun fm K L k b).2.trace.toList :=
  (block_run_ok b.toOracle fm K L k L.initState (trOK_init L)).1.2

theorem runBlocks_ok (fm : FloatModel) (K : Kernel) (L : Launch) :
    ∀ n s, TrOK s → Run o (fun _ _ => True) (runBlocks fm K L n) s := by
  intro n
  induction n with
  | zero => intro s hs; exact run_pure o hs trivial
  | succ n ih =>
    intro s hs
    simp only [runBlocks]
    refine run_bind o (ih s hs) fun _ s1 _ t1 _ => ?_
    refine run_bind o (run_setBlk o (run_ret o (Q := fun _ _ => True) (trOK_blk t1 n) trivial)) fun _ s2 _ t2 _ => ?_
    refine run_bind o (exec_ok o fm _ K.body _ s2 t2 (env_bindN _ _ _ (env_default s2) (paramVals_lok K L s2)))
      fun ⟨c, _⟩ s3 _ t3 _ => ?_
    cases c <;> first | exact run_pure o t3 trivial | exact run_liftM o t3 (fun _ _ => trivial)

/-- **Token closure of v1 runs**: the trace of every launch (any oracle) has transitively closed
token dependencies, so `Meta.Weak.weak_compat` applies to it given only that its accesses are
weak. -/
theorem run_closed (fm : FloatModel) (P : Op) (L : Launch) : Weak.DepsClosed (run fm o P L).2.trace.toList := by
  unfold run program
  split
  · rw [handle_lift]; intro c hc; simp [unsup, Launch.initState] at hc
  · exact depsClosed_of_trOK (runBlocks_ok o fm _ L L.grid L.initState (trOK_init L)).1

/-- **Weak compatibility for interpreter runs.** For every launch and oracle, if the run's accesses
are all weak, then the trace is legal and race-free in the full model exactly when its reads are
v1-consistent and it is v1-race-free. The only hypothesis left is that the accesses are weak. -/
theorem run_weak_compat (fm : FloatModel) (P : Op) (L : Launch)
    (hw : Weak.AllWeak (run fm o P L).2.trace.toList) :
    (MM.Legal (MM.Events.exe (run fm o P L).2.trace.toList) L.init ∧
      ¬ MM.RacyExec (MM.Events.exe (run fm o P L).2.trace.toList) L.init) ↔
    (ConsistentRF (run fm o P L).2.trace.toList L.init ∧ RaceFree (run fm o P L).2.trace.toList) :=
  Weak.weak_compat (Weak.wf_of_good _ (good_final o _ _ (good_initial _)) hw (run_closed o fm P L)) L.init

end TIV.Meta.Tok
