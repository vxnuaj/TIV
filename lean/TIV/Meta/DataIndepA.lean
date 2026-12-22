/-
Data independence with atomics (step 5 of the TODO plan).

`DataIndep` relates runs on launches whose initial contents differ, for kernels whose control flow
and addresses do not depend on loaded values (`tchk`); a loaded value is "tainted". An atomic's
result there would be tainted too, so a lock's spin loop would be rejected. Here the lock's memory is
clean: the two launches agree on it, and only atomics write it. Then, for canonical runs, an atomic
reads the same value in both runs, and its result is untainted.

The clean addresses `C` are those where an access of the lock's element type `E` succeeds (decided
by the allocation containing the address, so no disjointness lemma is needed). The relation carries,
besides `HSR`, the handler invariant `Good` of both states (memory is the sequential value of the
trace), an empty attribute register between operations, and equal sequential values on `C`. Run 1
must satisfy a side condition on its events, checked on its final trace: every write to `C` is an
atomic write, and every atomic access is to `C`.
-/
import TIV.Meta.DataIndep
import TIV.Meta.TokClosed

namespace TIV.Meta.DIA

open TIV TIV.Sem TIV.Meta

/-- Clean addresses: an access of element type `E` succeeds. -/
def Clean (E : ElemTy) (allocs : Array Alloc) (a : Nat) : Prop := access allocs a E false = none

/-- The side condition on one event of run 1. -/
def SideEv (E : ElemTy) (allocs : Array Alloc) (e : Event) : Prop :=
  (e.kind = .write → Clean E allocs e.addr → e.rmw ≠ none) ∧ (e.rmw ≠ none → Clean E allocs e.addr)

/-- The side condition on the events a run adds. -/
def Side (E : ElemTy) (s s' : HS) : Prop :=
  ∃ q, s'.trace.toList = s.trace.toList ++ q ∧ ∀ e ∈ q, SideEv E s.allocs e

/-- Related states. -/
structure SA (E : ElemTy) (s1 s2 : HS) : Prop where
  h : HSR s1 s2
  g1 : Good s1
  g2 : Good s2
  attr : s1.attr = {}
  lk : ∀ a, Clean E s1.allocs a → seqValue s1.trace.toList s1.init a = seqValue s2.trace.toList s2.init a

/-- Related runs of canonical oracles (`o1`, `o2` may be any oracles whose read answer is the
memory value, as the canonical one). -/
def RelMA (E : ElemTy) (o1 o2 : Oracle) (R : α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, SA E s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') → Side E s1 s1' →
    ∃ a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ R a1 a2 ∧ SA E s1' s2'

variable {E : ElemTy} {o1 o2 : Oracle}

theorem side_split {s s1 s' : HS} (h : Side E s s') (h1 : ∃ q, s1.trace.toList = s.trace.toList ++ q)
    (h2 : ∃ q, s'.trace.toList = s1.trace.toList ++ q) (ha : s1.allocs = s.allocs) :
    Side E s s1 ∧ Side E s1 s' := by
  obtain ⟨q, hq, hside⟩ := h
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  rw [hq2, hq1, List.append_assoc] at hq
  have := List.append_cancel_left hq
  subst this
  exact ⟨⟨q1, hq1, fun e he => hside e (List.mem_append_left _ he)⟩,
    ⟨q2, hq2, fun e he => by rw [ha]; exact hside e (List.mem_append_right _ he)⟩⟩

theorem relMA_pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) : RelMA E o1 o2 R (pure a) (pure b) := by
  intro s1 s2 hs a1 s1' h1 _
  simp only [pure, handle] at h1; cases h1
  exact ⟨b, s2, rfl, h, hs⟩

theorem relMA_bind {R : α → β → Prop} {S : γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelMA E o1 o2 R t1 t2)
    (hf : ∀ a b, R a b → RelMA E o1 o2 S (f1 a) (f2 b)) : RelMA E o1 o2 S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs c1 s1' h1 hside
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hm
    have hsp := side_split hside (by obtain ⟨q, hq⟩ := handle_ext o1 t1 s1; rw [hm] at hq; exact ⟨q, hq⟩)
      (by obtain ⟨q, hq⟩ := handle_ext o1 (f1 a) s1m; rw [h1] at hq; exact ⟨q, hq⟩)
      (by have := handle_allocs o1 t1 s1; rw [hm] at this; exact this)
    obtain ⟨b, s2m, h2, hab, hs'⟩ := h s1 s2 hs a s1m hm hsp.1
    obtain ⟨c2, s2', h3, hc, hs''⟩ := hf a b hab s1m s2m hs' c1 s1' h1 hsp.2
    exact ⟨c2, s2', by rw [handle_bind, h2]; exact h3, hc, hs''⟩
  · cases h1

theorem relMA_lift {R : α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R a b) : RelMA E o1 o2 R (liftM x1) (liftM x2) := by
  intro s1 s2 hs a1 s1' h1 _
  rw [handle_lift] at h1
  cases hx : x1 with
  | ok a =>
    rw [hx] at h1; cases h1
    obtain ⟨b, hb, hr⟩ := h _ hx
    exact ⟨b, s2, by rw [handle_lift, hb], hr, hs⟩
  | error e => rw [hx] at h1; cases h1

theorem relMA_fail {R : α → β → Prop} {e : Fail} {t2 : Eff β} : RelMA E o1 o2 R (.fail e) t2 := by
  intro s1 s2 _ a1 s1' h1; simp [handle] at h1

theorem relMA_liftFail {R : α → β → Prop} {e : Fail} {t2 : Eff β} : RelMA E o1 o2 R (liftM (.error e : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1; rw [handle_lift] at h1; cases h1

theorem relMA_mono {R R' : α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelMA E o1 o2 R t1 t2)
    (hR : ∀ a b, R a b → R' a b) : RelMA E o1 o2 R' t1 t2 := by
  intro s1 s2 hs a1 s1' h1 hside
  obtain ⟨a2, s2', h2, hr, hs'⟩ := h s1 s2 hs a1 s1' h1 hside
  exact ⟨a2, s2', h2, hR _ _ hr, hs'⟩

theorem relMA_tick {R : α → β → Prop} {k1 : Unit → Eff α} {k2 : Unit → Eff β}
    (h : RelMA E o1 o2 R (k1 ()) (k2 ())) : RelMA E o1 o2 R (.tick k1) (.tick k2) := by
  intro s1 s2 hs a1 s1' h1 hside
  simp only [handle] at h1 ⊢
  exact h _ _ hs a1 s1' h1 hside

/-! ### Lifting `RelM` facts for steps without atomic events -/

theorem seqValue_no_write (tr q : List Event) (init : Nat → Nat) (a : Nat) (h : ∀ e ∈ q, isWriteTo a e = false) :
    seqValue (tr ++ q) init a = seqValue tr init a := by
  have : q.filter (isWriteTo a) = [] := List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]
  simp [seqValue, List.filter_append, this]

theorem strip_tail {tr1 tr2 q1 q2 : List Event} (h0 : tr1.map strip = tr2.map strip)
    (h1 : (tr1 ++ q1).map strip = (tr2 ++ q2).map strip) : q1.map strip = q2.map strip := by
  simp only [List.map_append] at h1
  rw [h0] at h1
  exact List.append_cancel_left h1

theorem isWriteTo_strip (a : Nat) (e : Event) : isWriteTo a (strip e) = isWriteTo a e := rfl

/-- `t` pushes only untagged events and leaves the attribute register empty. -/
def PushA (o : Oracle) (t : Eff α) : Prop :=
  ∀ s, s.attr = {} → (∀ e ∈ newEvs (handle o t s) s, e.rmw = none) ∧ (handle o t s).2.attr = {}

theorem relMA_of_relM {R : α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelM o1 o2 R t1 t2) (hw : PushA o1 t1) :
    RelMA E o1 o2 R t1 t2 := by
  intro s1 s2 hs a1 s1' h1 hside
  obtain ⟨a2, s2', h2, hr, hs'⟩ := h s1 s2 hs.h a1 s1' h1
  refine ⟨a2, s2', h2, hr, ⟨hs', by have := good_final o1 t1 s1 hs.g1; rw [h1] at this; exact this,
    by have := good_final o2 t2 s2 hs.g2; rw [h2] at this; exact this,
    by have := (hw s1 hs.attr).2; rw [h1] at this; exact this, fun a ha => ?_⟩⟩
  obtain ⟨q1, hq1⟩ := handle_ext o1 t1 s1
  obtain ⟨q2, hq2⟩ := handle_ext o2 t2 s2
  rw [h1] at hq1; rw [h2] at hq2
  have hnew : ∀ e ∈ q1, e.rmw = none := by
    intro e he; have := (hw s1 hs.attr).1 e; rw [h1, newEvs_of hq1] at this; exact this he
  have hal : s1'.allocs = s1.allocs := by have := handle_allocs o1 t1 s1; rw [h1] at this; exact this
  rw [hal] at ha
  obtain ⟨qs, hqs, hsd⟩ := hside
  rw [hq1] at hqs
  have hqq : q1 = qs := List.append_cancel_left hqs
  subst hqq
  have hno1 : ∀ e ∈ q1, isWriteTo a e = false := by
    intro e he
    cases hwe : isWriteTo a e
    · rfl
    · exfalso
      obtain ⟨hk, hadr⟩ := Weak.isWriteTo_iff.mp hwe
      exact (hsd e he).1 hk (by rw [hadr]; exact ha) (hnew e he)
  have hst := strip_tail hs.h.tr (by rw [← hq1, ← hq2]; exact hs'.tr)
  have hno2 : ∀ e ∈ q2, isWriteTo a e = false := by
    intro e he
    have : strip e ∈ q1.map strip := by rw [hst]; exact List.mem_map_of_mem he
    obtain ⟨e', he', hee⟩ := List.mem_map.mp this
    rw [← isWriteTo_strip, ← hee, isWriteTo_strip]; exact hno1 e' he'
  have hi1 : s1'.init = s1.init := by have := handle_init o1 t1 s1; rw [h1] at this; exact this
  have hi2 : s2'.init = s2.init := by have := handle_init o2 t2 s2; rw [h2] at this; exact this
  rw [hq1, hq2, hi1, hi2, seqValue_no_write _ _ _ _ hno1, seqValue_no_write _ _ _ _ hno2]
  exact hs.lk a ha

/-! ### Weak steps push only untagged events -/

theorem pushA_ret (o : Oracle) (a : α) : PushA o (Eff.ret a) := fun s h => ⟨by simp [handle, newEvs, drop_trace_self], h⟩
theorem pushA_pure (o : Oracle) (a : α) : PushA o (pure a : Eff α) := pushA_ret o a
theorem pushA_liftM (o : Oracle) (x : PM α) : PushA o (liftM x) := by
  intro s h; rw [handle_lift]; cases x <;> exact ⟨by simp [newEvs, drop_trace_self], h⟩
theorem pushA_unspec (o : Oracle) : PushA o unspecValue := by
  intro s h; simp only [unspecValue, handle]; exact ⟨by simp [newEvs, drop_trace_self], h⟩
theorem pushA_freshInst (o : Oracle) : PushA o freshInst := by
  intro s h; simp only [freshInst, handle]; exact ⟨by simp [newEvs, HS.fresh, drop_trace_self], h⟩
theorem pushA_bind {o : Oracle} {t : Eff α} {f : α → Eff β} (h1 : PushA o t) (h2 : ∀ a, PushA o (f a)) :
    PushA o (t >>= f) := by
  intro s hs
  rw [handle_bind]
  obtain ⟨q1, e1⟩ := handle_ext o t s
  have ⟨hn1, ha1⟩ := h1 s hs
  cases hP : handle o t s with
  | mk r s1 =>
    rw [hP] at e1 hn1 ha1
    cases r with
    | ok a =>
      obtain ⟨q2, e2⟩ := handle_ext o (f a) s1
      have ⟨hn2, ha2⟩ := h2 a s1 ha1
      refine ⟨fun e he => ?_, ha2⟩
      rw [newEvs_of (q := q1 ++ q2) (by simp only; rw [e2, e1]; simp)] at he
      rcases List.mem_append.mp he with he | he
      · exact hn1 e (by rw [newEvs_of e1]; exact he)
      · exact hn2 e (by rw [newEvs_of e2]; exact he)
    | error _ => exact ⟨hn1, ha1⟩
theorem pushA_ite {o : Oracle} {c : Prop} [Decidable c] {a b : Eff α} (ha : PushA o a) (hb : PushA o b) :
    PushA o (if c then a else b) := by split <;> assumption
theorem pushA_rd (o : Oracle) (addr : Nat) (e : ElemTy) (D : List Nat) : PushA o (rd addr e D) := by
  intro s h; simp only [rd, handle]; split
  · exact ⟨by simp [newEvs, drop_trace_self], h⟩
  · refine ⟨fun x hx => ?_, rfl⟩
    simp [newEvs, HS.pushRead] at hx; subst hx; simp [HS.readEv, HS.event, h]
theorem pushA_wr (o : Oracle) (addr : Nat) (e : ElemTy) (v : Nat) (D : List Nat) : PushA o (wr addr e v D) := by
  intro s h; simp only [wr, handle]; split
  · exact ⟨by simp [newEvs, drop_trace_self], h⟩
  · refine ⟨fun x hx => ?_, rfl⟩
    simp [newEvs, HS.pushWrite] at hx; subst hx; simp [HS.event, h]

macro "pusha" : tactic => `(tactic| repeat (first
  | exact pushA_pure _ _ | exact pushA_ret _ _ | exact pushA_liftM _ _ | exact pushA_unspec _
  | exact pushA_freshInst _ | exact pushA_rd _ _ _ _ | exact pushA_wr _ _ _ _ _
  | refine pushA_bind ?_ (fun _ => ?_) | refine pushA_ite ?_ ?_ | split | (apply_assumption)))

theorem loadPtrLanes_pushA (o : Oracle) (p : Tile) (m pad : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, PushA o (loadPtrLanes p m pad pe D is acc) := by
  intro is; induction is with
  | nil => intro acc; exact pushA_pure o acc
  | cons i is ih => intro acc; simp only [loadPtrLanes]; pusha
theorem loadViewLanes_pushA (o : Oracle) (e : ElemTy) (pad : Option Nat) (D : List Nat) :
    ∀ xs acc, PushA o (loadViewLanes e pad D xs acc) := by
  intro xs; induction xs with
  | nil => intro acc; exact pushA_pure o acc
  | cons x xs ih => intro acc; simp only [loadViewLanes]; pusha
theorem storeLanes_pushA (o : Oracle) (p v : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is, PushA o (storeLanes p v m pe D is) := by
  intro is; induction is with
  | nil => exact pushA_pure o ()
  | cons i is ih => simp only [storeLanes, storeLane]; pusha
theorem storeViewLanes_pushA (o : Oracle) (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (D : List Nat) :
    ∀ is, PushA o (storeViewLanes v addrs e D is) := by
  intro is; induction is with
  | nil => exact pushA_pure o ()
  | cons i is ih => simp only [storeViewLanes]; pusha

theorem loadPtrStep_pushA (o : Oracle) oty p ms pads ds : PushA o (loadPtrStep oty p ms pads ds) := by
  unfold loadPtrStep
  exact pushA_bind (pushA_liftM o _) fun ⟨m, pad, pe, deps, shape, e⟩ =>
    pushA_bind (pushA_freshInst o) fun _ => pushA_bind (loadPtrLanes_pushA o _ _ _ _ _ _ _) fun _ => pushA_pure o _
theorem loadViewStep_pushA (o : Oracle) oty inb vs idxs ds : PushA o (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep
  exact pushA_bind (pushA_liftM o _) fun ⟨pv, addrs, deps, shape, e⟩ =>
    pushA_bind (pushA_freshInst o) fun _ => pushA_bind (loadViewLanes_pushA o _ _ _ _ _) fun _ => pushA_pure o _
theorem storeStep_pushA (o : Oracle) p v ms ds : PushA o (storeStep p v ms ds) := by
  unfold storeStep
  exact pushA_bind (pushA_liftM o _) fun ⟨m, pe, deps⟩ => pushA_bind (pushA_liftM o _) fun _ =>
    pushA_bind (pushA_freshInst o) fun _ => pushA_bind (storeLanes_pushA o _ _ _ _ _ _) fun _ => pushA_pure o _
theorem storeViewStep_pushA (o : Oracle) inb v vs idxs ds : PushA o (storeViewStep inb v vs idxs ds) := by
  unfold storeViewStep
  exact pushA_bind (pushA_liftM o _) fun ⟨pv, addrs, deps⟩ => pushA_bind (pushA_liftM o _) fun _ =>
    pushA_bind (pushA_freshInst o) fun _ => pushA_bind (storeViewLanes_pushA o _ _ _ _ _) fun _ => pushA_pure o _

/-! ### Atomic accesses under canonical oracles -/

abbrev Cn := Oracle.canonical

theorem relMA_rdA (h1r : o1.read = none) (h2r : o2.read = none) (la : MemAttr) (hla : la.rmw ≠ none) (ad : Nat) (pe : ElemTy) (D : List Nat) :
    RelMA E o1 o2 (· = ·) (rdA la ad pe D) (rdA la ad pe D) := by
  intro s1 s2 hs a1 s1' h1 hside
  simp only [rdA, handle] at h1 ⊢
  have hacc := access_congr hs.h.allocs ad pe false
  cases hn : access s1.allocs ad pe false with
  | some err => simp only [hn] at h1; cases h1
  | none =>
    have hn2 : access s2.allocs ad pe false = none := by rw [← hacc]; exact hn
    simp only [hn, handle, Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [hn2, handle]
    have hcl : Clean E s1.allocs ad := by
      obtain ⟨q, hq, hsd⟩ := hside
      simp only [HS.pushRead, Array.toList_push] at hq
      have hq' := List.append_cancel_left hq
      have h2 := (hsd _ (by rw [← hq']; exact List.mem_singleton_self _)).2 (by simpa [HS.readEv, HS.event] using hla)
      simpa [HS.readEv, HS.event] using h2
    have hval : s1.mem.getD ad (s1.init ad) = s2.mem.getD ad (s2.init ad) := by
      rw [hs.g1.1 ad, hs.g2.1 ad]; exact hs.lk ad hcl
    refine ⟨_, _, rfl, ?_, ⟨⟨hs.h.allocs, hs.h.blk, hs.h.cur, hs.h.next, hs.h.nunspec, hs.h.nreduce, ?_, rfl⟩,
      good_read { s1 with attr := la } hs.g1 _ _ _, good_read { s2 with attr := la } hs.g2 _ _ _, rfl, fun a ha => ?_⟩⟩
    · simp only [Oracle.answer, h1r, h2r, HS.readEv, HS.event, HS.init] at hval ⊢; exact hval
    · apply hsr_push hs.h; simp [strip, HS.readEv, HS.event, hs.h.blk, hs.h.cur]
    · simp only [HS.pushRead, Array.toList_push]
      rw [seqValue_append_read _ _ _ _ (by simp [HS.readEv, HS.event]), seqValue_append_read _ _ _ _ (by simp [HS.readEv, HS.event])]
      exact hs.lk a ha

theorem relMA_wrA (la : MemAttr) (ad : Nat) (pe : ElemTy) (v : Nat) (D : List Nat) :
    RelMA E o1 o2 (· = ·) (wrA la ad pe v D) (wrA la ad pe v D) := by
  intro s1 s2 hs a1 s1' h1 _
  simp only [wrA, handle] at h1
  have hacc := access_congr hs.h.allocs ad pe true
  cases hn : access s1.allocs ad pe true with
  | some err => simp only [hn] at h1; cases h1
  | none =>
    have hn2 : access s2.allocs ad pe true = none := by rw [← hacc]; exact hn
    simp only [hn, handle, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    refine ⟨(), ({ s2 with attr := la } : HS).pushWrite ad v D, by simp [wrA, handle, hn2], rfl, ⟨⟨hs.h.allocs, hs.h.blk, hs.h.cur, hs.h.next, hs.h.nunspec, hs.h.nreduce, ?_, rfl⟩,
      good_write { s1 with attr := la } hs.g1 _ _ _, good_write { s2 with attr := la } hs.g2 _ _ _, rfl, fun a ha => ?_⟩⟩
    · apply hsr_push hs.h; simp [strip, HS.event, hs.h.blk, hs.h.cur]
    · simp only [HS.pushWrite, Array.toList_push]
      rw [seqValue_append_write _ _ _ _ (by simp [HS.event]), seqValue_append_write _ _ _ _ (by simp [HS.event])]
      by_cases hwa : ad = a
      · simp [HS.event, hwa]
      · simp only [HS.event, hwa, ite_false]; exact hs.lk a ha

theorem relMA_freshInst : RelMA E o1 o2 (· = ·) freshInst freshInst := by
  intro s1 s2 hs a1 s1' h1 _
  simp only [freshInst, handle, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨s2.next, s2.fresh, by simp only [freshInst, handle], hs.h.next, ⟨⟨hs.h.allocs, hs.h.blk, hs.h.next,
    by simp [HS.fresh, hs.h.next], hs.h.nunspec, hs.h.nreduce, hs.h.tr, hs.h.attr⟩, good_fresh _ hs.g1, good_fresh _ hs.g2,
    hs.attr, hs.lk⟩⟩

theorem relMA_liftEq {x : PM α} : RelMA E o1 o2 (· = ·) (liftM x) (liftM x) :=
  relMA_lift fun a h => ⟨a, h, rfl⟩

theorem relMA_unspecValue : RelMA E o1 o2 (fun _ _ => True) unspecValue unspecValue := by
  intro s1 s2 hs a1 s1' h1 _
  simp only [unspecValue, handle, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨o2.unspec s2.nunspec, { s2 with nunspec := s2.nunspec + 1 }, rfl, trivial, ⟨⟨hs.h.allocs, hs.h.blk, hs.h.cur, hs.h.next,
    by simp [hs.h.nunspec], hs.h.nreduce, hs.h.tr, hs.h.attr⟩, hs.g1, hs.g2, hs.attr, hs.lk⟩⟩

theorem relMA_bind_eq {S : γ → δ → Prop} {t : Eff α} {f1 : α → Eff γ} {f2 : α → Eff δ}
    (h : RelMA E o1 o2 (· = ·) t t) (hf : ∀ a, RelMA E o1 o2 S (f1 a) (f2 a)) : RelMA E o1 o2 S (t >>= f1) (t >>= f2) :=
  relMA_bind h fun a b hab => by subst hab; exact hf a

theorem casLanes_relA (h1r : o1.read = none) (h2r : o2.read = none) (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc, RelMA E o1 o2 (· = ·) (casLanes a p cmp val m pe D is acc) (casLanes a p cmp val m pe D is acc) := by
  intro is
  induction is with
  | nil => intro acc; exact relMA_pure rfl
  | cons i is ih =>
    intro acc
    simp only [casLanes]
    split
    · exact relMA_bind_eq (relMA_rdA h1r h2r _ (by simp) _ _ _) fun x =>
        relMA_bind_eq (relMA_wrA _ _ _ _ _) fun _ => ih _
    · exact ih _

theorem rmwLanes_relA (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (a : MemAttr) (mode : Nat)
    (p arg : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ is acc1 acc2, pat acc1 = pat acc2 → RelMA E o1 o2 (fun r1 r2 => pat r1 = pat r2)
      (rmwLanes fm a mode p arg m pe D is acc1) (rmwLanes fm a mode p arg m pe D is acc2) := by
  intro is
  induction is with
  | nil => intro acc1 acc2 h; exact relMA_pure h
  | cons i is ih =>
    intro acc1 acc2 h
    simp only [rmwLanes]
    split
    · exact relMA_bind_eq (relMA_rdA h1r h2r _ (by simp) _ _ _) fun x =>
        relMA_bind_eq relMA_liftEq fun _ => relMA_bind_eq (relMA_wrA _ _ _ _ _) fun _ =>
          ih _ _ (by rw [pat_push, pat_push, h])
    · exact relMA_bind relMA_unspecValue fun u1 u2 _ => ih _ _ (by rw [pat_push, pat_push, h]; rfl)

theorem casStep_relA (h1r : o1.read = none) (h2r : o2.read = none) (a : MemAttr) (p cmp val : Tile) (ms ds : List Val) :
    RelMA E o1 o2 (· = ·) (casStep a p cmp val ms ds) (casStep a p cmp val ms ds) := by
  unfold casStep
  exact relMA_bind_eq relMA_liftEq fun ⟨m, pe, deps⟩ => relMA_bind_eq relMA_freshInst fun _ =>
    relMA_bind_eq (casLanes_relA h1r h2r _ _ _ _ _ _ _ _ _) fun _ => relMA_pure rfl

/-- An `atomic_rmw_tko` with untainted operands: equal tokens; the result tile may differ only in
masked-out (unspecified) lanes, so it is related as tainted. -/
theorem rmwStep_relA (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (a : MemAttr) (mode : Nat)
    (p arg : Tile) (ms ds : List Val) :
    RelMA E o1 o2 (fun r1 r2 => VRA [true, false] r1 r2 ∧ r1.length = 2) (rmwStep fm a mode p arg ms ds)
      (rmwStep fm a mode p arg ms ds) := by
  unfold rmwStep
  refine relMA_bind_eq relMA_liftEq fun ⟨m, pe, deps⟩ => relMA_bind_eq relMA_freshInst fun inst =>
    relMA_bind (rmwLanes_relA h1r h2r _ _ _ _ _ _ _ _ _ #[] #[] rfl) fun l1 l2 hl => relMA_pure ?_
  refine ⟨⟨rfl, fun i h1 h2 => ?_⟩, rfl⟩
  match i, h1 with
  | 0, _ => exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hl⟩
  | 1, _ => rfl

/-! ### Memory steps and the taint check with atomics -/

def isAtomicOp (n : String) : Bool := n == "atomic_cas_tko" || n == "atomic_rmw_tko" || n == "atomic_red_view_tko"

/-- Memory operations the extended check accepts: weak ones as `memOK`, and atomics with all
operands untainted (their results are then untainted too). -/
def memOKA (s : Sig) (ta : List Bool) : Bool := memOK s ta || (isAtomicOp s.toOp.short && ta.all (!·))

def memOutTA (s : Sig) (n : Nat) : List Bool :=
  if s.toOp.short == "atomic_rmw_tko" then true :: List.replicate (n - 1) false
  else if isAtomicOp s.toOp.short then List.replicate n false else memOutT s n

theorem memStep_pushA_weak (o : Oracle) (fm : FloatModel) (s : Sig) (hw : memWeak s = true) (vs : List Val) :
    PushA o (memStep fm s.toOp vs) := by
  simp only [memWeak, Bool.and_eq_true, List.contains, List.elem, beq_iff_eq] at hw
  obtain ⟨hwk, hn⟩ := hw
  unfold memStep
  dsimp only
  split
  · rw [if_pos hwk]; exact loadPtrStep_pushA o _ _ _ _ _
  · rw [if_pos hwk]; exact storeStep_pushA o _ _ _ _
  · rw [if_pos hwk]; exact loadViewStep_pushA o _ _ _ _ _
  · rw [if_pos hwk]; exact storeViewStep_pushA o _ _ _ _ _
  · rename_i h; simp_all
  · rename_i h; simp_all
  · rename_i h; simp_all
  · exact pushA_liftM o _

theorem vra_untainted {ta : List Bool} {vs1 vs2 : List Val} (h : VRA ta vs1 vs2) (hlen : ta.length = vs1.length)
    (ha : ta.all (!·) = true) : vs1 = vs2 := by
  apply List.ext_getElem h.1
  intro i h1 h2
  have hi : ta.getD i true = false := by
    have : i < ta.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    have := List.all_eq_true.mp ha _ (List.getElem_mem this); simpa using this
  have := vra_eq_at h hi h1
  simpa [List.getElem!_eq_getElem?_getD, h1, h2] using this

theorem vra_rmw_out {r1 r2 : List Val} (h : VRA [true, false] r1 r2) (hl : r1.length = 2) (n : Nat) :
    VRA (true :: List.replicate (n - 1) false) r1 r2 := by
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := h.2 i h1 h2
  match i with
  | 0 => simpa using this
  | 1 => cases n with
    | zero => simp only [List.getD_cons_succ, List.replicate_zero, List.getD_nil] at this ⊢; exact vr_mono' this
    | succ n => cases n with
      | zero => simp only [List.getD_cons_succ, List.replicate_zero, List.getD_nil]; exact vr_mono' this
      | succ n => simpa using this
  | k + 2 => omega
where
  vr_mono' {b : Bool} {x y : Val} (h : VR b x y) : VR true x y := by simpa [VR] using vr_sim h

/-- `atomic_red_view_tko` on equal operands: its token result is equal in both runs. -/
theorem redViewStep_relA (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (a : MemAttr) (mode : Nat)
    (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) :
    RelMA E o1 o2 (fun r1 r2 => VRA [false] r1 r2 ∧ r1.length = 1) (redViewStep fm a mode inb v vs idxs ds)
      (redViewStep fm a mode inb v vs idxs ds) := by
  unfold redViewStep
  exact relMA_bind_eq relMA_liftEq fun ⟨pv, addrs, _⟩ => relMA_bind_eq relMA_liftEq fun _ =>
    relMA_bind (rmwStep_relA h1r h2r _ _ _ _ _ _ _) fun r1 r2 h => relMA_pure ⟨vra_drop h.1 1, by simp [h.2]⟩

theorem vra_red_out {r1 r2 : List Val} (h : VRA [false] r1 r2) (hl : r1.length = 1) (n : Nat) :
    VRA (List.replicate n false) r1 r2 := by
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := h.2 i h1 h2
  match i, n with
  | 0, 0 => simp only [List.getD_cons_zero, List.replicate_zero, List.getD_nil] at this ⊢; exact vr_mono' this
  | 0, _ + 1 => simpa using this
  | _ + 1, _ => omega
where
  vr_mono' {b : Bool} {x y : Val} (h : VR b x y) : VR true x y := by simpa [VR] using vr_sim h

set_option maxHeartbeats 4000000 in
theorem memStep_relA (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (s : Sig) (ta : List Bool)
    (vs1 vs2 : List Val) (hv : VRA ta vs1 vs2) (hlen : ta.length = vs1.length) (hok : memOKA s ta = true) (n : Nat) :
    RelMA E o1 o2 (VRA (memOutTA s n)) (memStep fm s.toOp vs1) (memStep fm s.toOp vs2) := by
  unfold memOKA at hok
  rcases Bool.or_eq_true_iff.mp hok with hw | ha
  · have hwk : memWeak s = true := by simp only [memOK, Bool.and_eq_true] at hw; exact hw.1
    have hn : s.toOp.short ≠ "atomic_cas_tko" ∧ s.toOp.short ≠ "atomic_rmw_tko" ∧ s.toOp.short ≠ "atomic_red_view_tko" := by
      simp only [memWeak, Bool.and_eq_true, List.contains, List.elem, beq_iff_eq] at hwk
      obtain ⟨_, h⟩ := hwk
      refine ⟨?_, ?_, ?_⟩ <;> (intro he; rw [he] at h; simp at h)
    have hna : isAtomicOp s.toOp.short = false := by
      simp only [isAtomicOp, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩
    have : memOutTA s n = memOutT s n := by
      unfold memOutTA; rw [if_neg (by simpa using hn.2.1), if_neg (by simp [hna])]
    rw [this]
    exact relMA_of_relM (memStep_rel fm s ta vs1 vs2 hv hlen hw n) (memStep_pushA_weak o1 fm s hwk vs1)
  · simp only [Bool.and_eq_true] at ha
    obtain ⟨hat, hall⟩ := ha
    have e := vra_untainted hv hlen hall
    subst e
    simp only [isAtomicOp, Bool.or_eq_true, beq_iff_eq] at hat
    unfold memStep
    dsimp only
    rcases hat with (h | h) | h
    · have : memOutTA s n = List.replicate n false := by unfold memOutTA; rw [h]; rfl
      rw [this, h]
      exact relMA_mono (R := (· = ·)) (casStep_relA h1r h2r _ _ _ _ _ _) fun a b hab => by subst hab; exact vra_refl _ _
    · have : memOutTA s n = true :: List.replicate (n - 1) false := by unfold memOutTA; rw [h]; rfl
      rw [this, h]
      exact relMA_mono (rmwStep_relA h1r h2r _ _ _ _ _ _ _) fun a b hab => vra_rmw_out hab.1 hab.2 n
    · have : memOutTA s n = List.replicate n false := by unfold memOutTA; rw [h]; rfl
      rw [this, h]
      exact relMA_mono (redViewStep_relA h1r h2r _ _ _ _ _ _ _ _) fun a b hab => vra_red_out hab.1 hab.2 n

theorem pushA_order (o : Oracle) (n : Nat) : PushA o (Eff.order n Eff.ret : M (List Nat)) := by
  intro s h; simp only [handle]; exact ⟨by simp [newEvs, drop_trace_self], h⟩

theorem mapE_pushA {α β : Type} (o : Oracle) (f : α → M β) (hf : ∀ x, PushA o (f x)) : ∀ xs, PushA o (mapE f xs) := by
  intro xs; induction xs with
  | nil => exact pushA_pure o _
  | cons x xs ih => simp only [mapE]; exact pushA_bind (hf x) fun _ => pushA_bind ih fun _ => pushA_pure o _

theorem combFold_pushA (o : Oracle) (comb : List Val → M (SCtrl × List Val)) (hb : ∀ xs, PushA o (comb xs)) :
    ∀ es accs, PushA o (combFold comb es accs) := by
  intro es; induction es with
  | nil => intro _; exact pushA_pure o _
  | cons e es ih =>
    intro accs; simp only [combFold]
    refine pushA_bind (hb _) fun ⟨c, vs⟩ => ?_
    cases c with
    | yld => exact ih _
    | _ => exact pushA_liftM o _

theorem reduceRun_pushA (o : Oracle) (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, PushA o (comb xs)) : PushA o (reduceRun op vals comb) := by
  simp only [reduceRun]
  exact pushA_bind (pushA_order o _) fun _ => pushA_bind (mapE_pushA o _ (fun _ => combFold_pushA o comb hb _ _) _)
    fun _ => pushA_pure o _

theorem exec_pure_done_pushA (o : Oracle) (fm : FloatModel) (cx : Ctx) (s' : Sig) (args : List Nat) (r : Nat) (c : SCtrl)
    (outs : List Nat) (ν : AEnv) : PushA o (exec fm cx (.pure s' args r 1 (.done c outs)) ν) := by
  simp only [exec]
  split
  · refine pushA_ite ?_ ?_
    · first | exact pushA_pure o _ | (simp only [exec]; exact pushA_pure o _)
    · intro st h; simp only [handle]; exact ⟨by simp [newEvs, drop_trace_self], h⟩
  · intro st h; simp only [handle]; exact ⟨by simp [newEvs, drop_trace_self], h⟩

/-! ### The extended taint check and the interpreter relation -/

/-- `tchk` with atomics (`memOKA`); `reduce` is not accepted. -/
def tchkA : STree → (Nat → Bool) → Option (List Bool)
  | .done _ as, T => some (as.map T)
  | .bid _ res k, T => tchkA k (tbind T res 3 [false, false, false])
  | .pure s args res n k, T =>
    let ta := args.map T
    if ta.all (!·) then tchkA k (tbind T res n (List.replicate n false))
    else if (simOp s.toOp.short ta || simArith s.toOp ta) && n == 1 then tchkA k (tbind T res 1 [true]) else none
  | .mem s args res n k, T =>
    if memOKA s (args.map T) then tchkA k (tbind T res n (memOutTA s n)) else none
  | .mov srcs res k, T => tchkA k (tbind T res srcs.length (srcs.map T))
  | .ite c t e, T =>
    if T c then none else
    match tchkA t T, tchkA e T with
    | some a, some b => some (tjoin a b)
    | _, _ => none
  | .loop _ lb ub st init iv body res n k, T =>
    if T lb || T ub || T st then none else
    match fixLoop (fun c => tchkA body (tbind T iv (init.length + 1) (false :: c))) (init.length + 1) (init.map T) with
    | some c => tchkA k (tbind T res n c)
    | none => none
  | .wloop init bargs body res n k, T =>
    match fixLoop (fun c => tchkA body (tbind T bargs init.length c)) (init.length + 1) (init.map T) with
    | some c => tchkA k (tbind T res n c)
    | none => none
  | .red s args bargs body res k, T =>
    if redOK s args bargs body then tchkA k (tbind T res s.outs.length (List.replicate s.outs.length true)) else none

theorem relMA_ub {R : α → β → Prop} {m : String} {t2 : Eff β} : RelMA E o1 o2 R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1; rw [handle_lift] at h1; simp [ub] at h1

theorem relMA_bool_match {R : α → β → Prop} (b : Bool) {t1 e1 : Eff α} {t2 e2 : Eff β}
    (ht : RelMA E o1 o2 R t1 t2) (he : RelMA E o1 o2 R e1 e2) :
    RelMA E o1 o2 R (match b with | true => t1 | false => e1) (match b with | true => t2 | false => e2) := by
  cases b <;> assumption

theorem loopIter_relA (b1 b2 : Int → List Val → M (SCtrl × List Val)) (c : List Bool) (stp hi maxv : Int)
    (hb : ∀ iv cs1 cs2, VRA c cs1 cs2 → RelMA E o1 o2 (OR c) (b1 iv cs1) (b2 iv cs2)) :
    ∀ n iv cs1 cs2, VRA c cs1 cs2 →
      RelMA E o1 o2 (VRA c) (loopIter b1 stp hi maxv n iv cs1) (loopIter b2 stp hi maxv n iv cs2) := by
  intro n
  induction n with
  | zero => intro iv cs1 cs2 h; exact relMA_pure h
  | succ n ih =>
    intro iv cs1 cs2 h
    simp only [loopIter]
    split
    · exact relMA_pure h
    · refine relMA_tick (relMA_bind (hb iv cs1 cs2 h) fun r1 r2 hr => ?_)
      obtain ⟨c1, vs1⟩ := r1
      obtain ⟨c2, vs2⟩ := r2
      obtain ⟨hc, hv⟩ := hr
      simp only at hc hv
      subst hc
      cases c1 with
      | cont =>
        simp only
        split
        · exact relMA_bind (R := fun _ _ : Unit => True) relMA_ub fun _ _ _ => ih _ _ _ hv
        · first
          | exact ih _ _ _ hv
          | exact relMA_bind (relMA_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih _ _ _ hv
      | _ => exact relMA_ub

theorem loopWhile_relA (b1 b2 : List Val → M (SCtrl × List Val)) (c : List Bool)
    (hb : ∀ cs1 cs2, VRA c cs1 cs2 → RelMA E o1 o2 (OR c) (b1 cs1) (b2 cs2)) :
    ∀ n cs1 cs2, VRA c cs1 cs2 → RelMA E o1 o2 (ORel c) (loopWhile b1 n cs1) (loopWhile b2 n cs2) := by
  intro n
  induction n with
  | zero => intro cs1 cs2 _ s1 s2 _ a1 s1' h1; simp [loopWhile, handle] at h1
  | succ n ih =>
    intro cs1 cs2 h
    simp only [loopWhile]
    refine relMA_tick (relMA_bind (hb cs1 cs2 h) fun r1 r2 hr => ?_)
    obtain ⟨c1, vs1⟩ := r1
    obtain ⟨c2, vs2⟩ := r2
    obtain ⟨hc, hv⟩ := hr
    simp only at hc hv
    subst hc
    cases c1 with
    | cont => exact ih _ _ hv
    | brk => exact relMA_pure hv
    | ret => exact relMA_pure trivial
    | _ => exact relMA_ub

set_option maxHeartbeats 4000000 in
theorem exec_relA (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (hm : MmaSize fm) (cx : Ctx) :
    ∀ (t : STree) (T : Nat → Bool) (outs : List Bool), tchkA t T = some outs →
      ∀ ν1 ν2, ER T ν1 ν2 → RelMA E o1 o2 (OR outs) (exec fm cx t ν1) (exec fm cx t ν2) := by
  intro t
  induction t with
  | done c as =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA, Option.some.injEq] at h; subst h
    exact relMA_pure ⟨rfl, vra_map hν as⟩
  | bid g res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res 3 (by cases g <;> rfl))
  | pure s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · rename_i hall
      have e := map_untainted hν hall
      simp only [exec]
      rw [← e]
      cases hp : pureStep fm s.toOp (args.map ν1.get) with
      | error err => exact relMA_fail
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl]; exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res n hl)
        · rw [if_neg hl]; exact relMA_fail
    · split at h
      · rename_i _ hsim
        simp only [Bool.and_eq_true, beq_iff_eq] at hsim
        obtain ⟨hop, hn⟩ := hsim
        subst hn
        simp only [exec]
        cases hp : pureStep fm s.toOp (args.map ν1.get) with
        | error err => exact relMA_fail
        | ok rs1 =>
          obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm hm s.toOp (args.map T) _ _ (vra_map hν args) (by simp) hop rs1 hp
          rw [e2]
          simp only
          by_cases hl : rs1.length = 1
          · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
            exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
          · rw [if_neg hl]; exact relMA_fail
      · cases h
  | mem s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · rename_i hok
      simp only [exec]
      refine relMA_bind (memStep_relA h1r h2r fm s (args.map T) _ _ (vra_map hν args) (by simp) hok n) fun rs1 rs2 hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1 ▸ hl)]
        exact ih _ _ h _ _ (er_bind hν hrs res n hl)
      · rw [if_neg hl]; exact relMA_ub
    · cases h
  | mov srcs res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_map hν srcs) res srcs.length (by simp))
  | ite c t e iht ihe =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · cases h
    · rename_i hc
      have e : ν1 c = ν2 c := er_untainted hν (by simpa using hc)
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relMA_bind_eq relMA_liftEq fun ct => relMA_bind_eq relMA_liftEq fun bb => ?_
        exact relMA_bool_match _ (relMA_mono (iht _ _ ha _ _ hν) fun _ _ hr => or_mono hr (tle_join_l a b))
          (relMA_mono (ihe _ _ hb _ _ hν) fun _ _ hr => or_mono hr (tle_join_r a b))
      · cases h
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · cases h
    · rename_i hb
      simp only [Bool.or_eq_true, not_or] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      split at h
      · rename_i c hc
        obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
        have hge := fixLoop_ge _ _ _ _ hc
        have e1 := er_untainted hν (by simpa using h1)
        have e2 := er_untainted hν (by simpa using h2)
        have e3 := er_untainted hν (by simpa using h3)
        simp only [exec, AEnv.get, e1, e2, e3]
        refine relMA_bind_eq relMA_liftEq fun ⟨el, lo, hi, stp, maxv, bound⟩ => ?_
        refine relMA_bind (loopIter_relA _ _ c stp hi maxv ?_ bound lo _ _ (vra_mono (vra_map hν init) hge))
          fun vs1 vs2 hvs => ?_
        · intro i cs1 cs2 hcs
          by_cases hl : cs1.length = init.length
          · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
            exact relMA_mono (ihb _ _ hy _ _ (er_bind hν (vra_cons_false hcs _) iv (init.length + 1) (by simp [hl])))
              fun _ _ hr => or_mono hr hle
          · rw [if_neg hl]; exact relMA_fail
        · by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relMA_fail
      · cases h
  | wloop init bargs body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · rename_i c hc
      obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
      have hge := fixLoop_ge _ _ _ _ hc
      simp only [exec]
      refine relMA_bind (loopWhile_relA _ _ c ?_ loopBound _ _ (vra_mono (vra_map hν init) hge)) fun r1 r2 hr => ?_
      · intro cs1 cs2 hcs
        by_cases hl : cs1.length = init.length
        · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
          exact relMA_mono (ihb _ _ hy _ _ (er_bind hν hcs bargs init.length hl)) fun _ _ hr => or_mono hr hle
        · rw [if_neg hl]; exact relMA_fail
      · match r1, r2, hr with
        | none, none, _ => exact relMA_pure ⟨rfl, vra_refl _ _⟩
        | some vs1, some vs2, hvs =>
          simp only
          by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relMA_fail
    · cases h
  | red s args bargs body res k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkA] at h
    split at h
    · rename_i hok
      unfold redOK at hok
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
      obtain ⟨⟨⟨⟨⟨hns, ho⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
      have hred : ∀ v c, redRun s.toOp v c = reduceRun s.toOp v c := fun v c => by
        unfold redRun; split
        · rename_i hh; simp_all
        · rfl
      match body, hbody with
      | .pure s' [b0, b1] r 1 (.done .yld [r']), hbody =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
        obtain ⟨⟨⟨⟨hf, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
        subst b0 b1 r'
        obtain ⟨a, rfl⟩ := len1 ha
        have hc : ∀ ν : AEnv, ∀ acc x, (fun xs => if xs.length = bargs.length then
            exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
            else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fm (floatKey s'.toOp) acc [x]]) := by
          intro ν acc x
          simp only [List.length_cons, List.length_nil, hb, ite_true]
          rw [comb_red fm cx s' _ r hf (by simp_all) ν acc x]
          rfl
        have hpa : ∀ xs, PushA o1 ((fun xs => if xs.length = bargs.length then
            exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν1 bargs.head! xs)
            else .fail (.ub "reduce arity")) xs) := by
          intro xs
          show PushA o1 (if xs.length = bargs.length then _ else _)
          split
          · exact exec_pure_done_pushA o1 fm cx _ _ _ _ _ _
          · intro st h; simp only [handle]; exact ⟨by simp [newEvs, drop_trace_self], h⟩
        simp only [exec, hred, List.map_cons, List.map_nil]
        refine relMA_bind (relMA_of_relM (reduceRun_rel fm s.toOp (floatKey s'.toOp) hid _ _ (vr_sim (hν a)) _ _ (hc ν1) (hc ν2))
          (reduceRun_pushA o1 _ _ _ hpa)) fun vs1 vs2 hvs => ?_
        by_cases hl : vs1.length = s.outs.length
        · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
          exact ihk _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
        · rw [if_neg hl]; exact relMA_fail
    · cases h

end TIV.Meta.DIA
