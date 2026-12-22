import TIV.Meta.CrossModel
import TIV.Meta.Deviation
import TIV.Meta.Program

/-! # Memory-level taint (MoE)

`tchkX` taints every loaded value, since memory may hold float results that differ between two float
models. That rejects kernels whose addresses come from loaded data (MoE's routing indices). Loads are
untainted when the run reads only memory it never wrote, draws no unspecified value and performs no
reduction: then both runs start from the same memory, write the same addresses, and every read sees the
initial contents. Those three facts are checked on the canonical run under `fm1` (the witness run,
`Proph` of its final state) and used as a prophecy in a lockstep relation between the two runs
(`RelW`): a run's final state bounds what its earlier states can have done. -/

namespace TIV.Meta.MT

open TIV TIV.Sem TIV.Meta

/-! ### Reads after writes -/

/-- No event reads an address an earlier event wrote (`W`: addresses written before the list). -/
def noRAWB : List Event → List Nat → Bool
  | [], _ => true
  | e :: es, W =>
    (if e.kind == .read then !W.contains e.addr else true) &&
      noRAWB es (if e.kind == .write then e.addr :: W else W)

/-- `a` is written by some event of `l`. -/
def IsW (l : List Event) (a : Nat) : Prop := ∃ e ∈ l, e.kind = .write ∧ e.addr = a

theorem noRAWB_prefix : ∀ (p q : List Event) (W : List Nat), noRAWB (p ++ q) W = true → noRAWB p W = true
  | [], _, _, _ => rfl
  | e :: p, q, W, h => by
    simp only [List.cons_append, noRAWB, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noRAWB_prefix p q _ h.2⟩

/-- A read of `noRAWB`-clean events sees an address no earlier event wrote. -/
theorem noRAWB_read : ∀ (p : List Event) (e : Event) (q : List Event) (W : List Nat),
    noRAWB (p ++ e :: q) W = true → e.kind = .read → e.addr ∉ W ∧ ¬ IsW p e.addr
  | [], e, q, W, h, hk => by
    simp only [List.nil_append, noRAWB, hk, beq_self_eq_true, if_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.contains_eq_any_beq] at h
    refine ⟨fun hm => ?_, fun ⟨x, hx, _⟩ => by simp at hx⟩
    have : W.any (fun x => e.addr == x) = true := List.any_eq_true.mpr ⟨e.addr, hm, by simp⟩
    rw [this] at h; exact absurd h.1 (by simp)
  | x :: p, e, q, W, h, hk => by
    simp only [List.cons_append, noRAWB, Bool.and_eq_true] at h
    have ih := noRAWB_read p e q _ h.2 hk
    refine ⟨fun hm => ih.1 (by split <;> simp [hm]), fun ⟨y, hy, hyw, hya⟩ => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · apply ih.1; rw [if_pos (by simp [hyw])]; simp [hya]
    · exact ih.2 ⟨y, hy, hyw, hya⟩

/-! ### The prophecy and the memory invariant -/

/-- What the canonical run's final state guarantees: no read after a write to the same address, no
unspecified value drawn, no reduction performed. -/
def Proph (s : HS) : Prop := noRAWB s.trace.toList [] = true ∧ s.nunspec = 0 ∧ s.nreduce = 0

theorem proph_mid (o : Oracle) (t : Eff α) (s : HS) (h : Proph (handle o t s).2) : Proph s := by
  obtain ⟨q, hq⟩ := handle_ext o t s
  refine ⟨?_, ?_, ?_⟩
  · have := h.1; rw [hq] at this; exact noRAWB_prefix _ _ _ this
  · have := Dev.nunspec_mono o t s; have := h.2.1; omega
  · have := Dev.nreduce_mono o t s; have := h.2.2; omega

/-- Same allocations, and the same memory at every address not written so far. -/
def MemEq (s1 s2 : HS) : Prop :=
  s1.allocs = s2.allocs ∧ ∀ a, ¬ IsW s1.trace.toList a → s1.mem.get? a = s2.mem.get? a

theorem memEq_refl (s : HS) : MemEq s s := ⟨rfl, fun _ _ => rfl⟩

variable {o1 o2 : Oracle}

/-- Lockstep relation of two runs: related start states and the prophecy on the first run's end give
an outcome of the second run, related values, and related end states. -/
def RelW (o1 o2 : Oracle) (R : α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, HSR s1 s2 → MemEq s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') → Proph s1' →
    ∃ a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ R a1 a2 ∧ HSR s1' s2' ∧ MemEq s1' s2'

theorem relW_pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) : RelW o1 o2 R (pure a) (pure b) := by
  intro s1 s2 hs hm a1 s1' h1 _
  simp only [pure, handle] at h1; cases h1
  exact ⟨b, s2, rfl, h, hs, hm⟩

theorem relW_bind {R : α → β → Prop} {S : γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelW o1 o2 R t1 t2)
    (hf : ∀ a b, R a b → RelW o1 o2 S (f1 a) (f2 b)) : RelW o1 o2 S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs hm c1 s1' h1 hp
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hmid
    have hpm : Proph s1m := by
      have := proph_mid o1 (f1 a) s1m (by rw [h1]; exact hp); exact this
    obtain ⟨b, s2m, h2, hab, hs', hm'⟩ := h s1 s2 hs hm a s1m hmid hpm
    obtain ⟨c2, s2', h3, hc, hs'', hm''⟩ := hf a b hab s1m s2m hs' hm' c1 s1' h1 hp
    exact ⟨c2, s2', by rw [handle_bind, h2]; exact h3, hc, hs'', hm''⟩
  · cases h1

theorem relW_mono {R R' : α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelW o1 o2 R t1 t2)
    (hR : ∀ a b, R a b → R' a b) : RelW o1 o2 R' t1 t2 := by
  intro s1 s2 hs hm a1 s1' h1 hp
  obtain ⟨a2, s2', h2, hr, hs', hm'⟩ := h s1 s2 hs hm a1 s1' h1 hp
  exact ⟨a2, s2', h2, hR _ _ hr, hs', hm'⟩

theorem relW_fail {R : α → β → Prop} {e : Fail} {t2 : Eff β} : RelW o1 o2 R (.fail e) t2 := by
  intro s1 s2 _ _ a1 s1' h1; simp [handle] at h1

theorem relW_ub {R : α → β → Prop} {m : String} {t2 : Eff β} : RelW o1 o2 R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ _ a1 s1' h1; rw [handle_lift] at h1; simp [ub] at h1

theorem relW_unsup {R : α → β → Prop} {m : String} {t2 : Eff β} : RelW o1 o2 R (liftM (unsup m : PM α)) t2 := by
  intro s1 s2 _ _ a1 s1' h1; rw [handle_lift] at h1; simp [unsup] at h1

theorem relW_lift {R : α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R a b) : RelW o1 o2 R (liftM x1) (liftM x2) := by
  intro s1 s2 hs hm a1 s1' h1 _
  rw [handle_lift] at h1
  cases hx : x1 with
  | ok a =>
    rw [hx] at h1; cases h1
    obtain ⟨b, hb, hr⟩ := h _ hx
    exact ⟨b, s2, by rw [handle_lift, hb], hr, hs, hm⟩
  | error e => rw [hx] at h1; cases h1

theorem relW_liftEq {x : PM α} : RelW o1 o2 (· = ·) (liftM x) (liftM x) :=
  relW_lift fun a h => ⟨a, h, rfl⟩

theorem relW_bind_eq {S : γ → δ → Prop} {t1 t2 : Eff α} {f1 : α → Eff γ} {f2 : α → Eff δ}
    (h : RelW o1 o2 (· = ·) t1 t2) (hf : ∀ a, RelW o1 o2 S (f1 a) (f2 a)) : RelW o1 o2 S (t1 >>= f1) (t2 >>= f2) :=
  relW_bind h fun a b hab => by subst hab; exact hf a

theorem relW_tick {R : α → β → Prop} {k1 : Unit → Eff α} {k2 : Unit → Eff β}
    (h : RelW o1 o2 R (k1 ()) (k2 ())) : RelW o1 o2 R (.tick k1) (.tick k2) := by
  intro s1 s2 hs hm a1 s1' h1 hp
  simp only [handle] at h1 ⊢
  exact h _ _ hs hm a1 s1' h1 hp

theorem relW_setBlk {R : α → β → Prop} {b : Nat} {k1 : Eff α} {k2 : Eff β} (h : RelW o1 o2 R k1 k2) :
    RelW o1 o2 R (.setBlk b k1) (.setBlk b k2) := by
  intro s1 s2 hs hm a1 s1' h1 hp
  simp only [handle] at h1 ⊢
  exact h { s1 with blk := b } { s2 with blk := b } ⟨hs.allocs, rfl, hs.cur, hs.next, hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩
    ⟨hm.1, fun a ha => hm.2 a ha⟩ a1 s1' h1 hp

theorem relW_bool_match {R : α → β → Prop} (b : Bool) {t1 e1 : Eff α} {t2 e2 : Eff β}
    (ht : RelW o1 o2 R t1 t2) (he : RelW o1 o2 R e1 e2) :
    RelW o1 o2 R (match b with | true => t1 | false => e1) (match b with | true => t2 | false => e2) := by
  cases b <;> assumption


/-! ### The same computation on related states -/

theorem isW_push_read (l : List Event) (e : Event) (h : e.kind = .read) (a : Nat) :
    IsW (l ++ [e]) a ↔ IsW l a := by
  constructor
  · rintro ⟨x, hx, hk, ha⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, hx, hk, ha⟩
    · simp at hx; subst hx; rw [h] at hk; cases hk
  · rintro ⟨x, hx, hk, ha⟩; exact ⟨x, List.mem_append_left _ hx, hk, ha⟩

theorem isW_push_write (l : List Event) (e : Event) (h : e.kind = .write) (a : Nat) :
    IsW (l ++ [e]) a ↔ (IsW l a ∨ e.addr = a) := by
  constructor
  · rintro ⟨x, hx, hk, ha⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl ⟨x, hx, hk, ha⟩
    · simp at hx; subst hx; exact Or.inr ha
  · rintro (⟨x, hx, hk, ha⟩ | ha)
    · exact ⟨x, List.mem_append_left _ hx, hk, ha⟩
    · exact ⟨e, by simp, h, ha⟩

/-- **One computation, two related states.** Under the prophecy, a computation run from related states
gives the same value: reads see memory never written (`noRAWB`), and unspecified values and reduction
orders, the only other oracle answers, are never drawn. -/
theorem relW_same (h1 : o1.read = none) (h2 : o2.read = none) : ∀ (t : Eff α), RelW o1 o2 (· = ·) t t := by
  intro t
  induction t with
  | ret a => exact relW_pure rfl
  | fail e => exact relW_fail
  | fresh k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    simp only [handle] at hr ⊢
    rw [← hs.next]
    exact ih s1.next s1.fresh s2.fresh ⟨hs.allocs, hs.blk, hs.next, by simp [HS.fresh, hs.next], hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩
      ⟨hm.1, fun a ha => hm.2 a ha⟩ a1 s1' hr hp
  | read addr e deps k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    rw [handle] at hr; rw [handle, ← hm.1]
    cases hacc : access s1.allocs addr e false with
    | some err => rw [hacc] at hr; cases hr
    | none =>
      rw [hacc] at hr
      simp only at hr ⊢
      -- the value read: the current memory, never written at `addr` (prophecy)
      have hans : ∀ (o : Oracle), o.read = none → ∀ (s : HS), o.answer s (s.readEv addr deps) = s.mem.getD addr (s.init addr) := by
        intro o ho s; simp [Oracle.answer, ho, HS.readEv, HS.event]
      have hnw : ¬ IsW s1.trace.toList addr := by
        obtain ⟨q, hq⟩ := handle_ext o1 _ (s1.pushRead (s1.readEv addr deps) (o1.answer s1 (s1.readEv addr deps)))
        rw [hr] at hq
        have hpt : (s1.pushRead (s1.readEv addr deps) (o1.answer s1 (s1.readEv addr deps))).trace.toList =
            s1.trace.toList ++ [{ s1.readEv addr deps with val := o1.answer s1 (s1.readEv addr deps) }] := by
          simp [HS.pushRead]
        have hp1 := hp.1
        simp only at hq
        rw [hq, hpt, List.append_assoc, List.singleton_append] at hp1
        exact (noRAWB_read _ _ _ _ hp1 (by simp [HS.readEv, HS.event])).2
      have hval : o1.answer s1 (s1.readEv addr deps) = o2.answer s2 (s2.readEv addr deps) := by
        rw [hans o1 h1, hans o2 h2]
        simp only [Std.HashMap.getD_eq_getD_getElem?, HS.init]
        rw [show s1.mem[addr]? = s2.mem[addr]? from hm.2 addr hnw, hm.1]
      rw [← hval]
      refine ih (o1.answer s1 (s1.readEv addr deps)) (s1.pushRead (s1.readEv addr deps) (o1.answer s1 (s1.readEv addr deps)))
        (s2.pushRead (s2.readEv addr deps) (o1.answer s1 (s1.readEv addr deps)))
        ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩ ⟨by simp [HS.pushRead, hm.1], ?_⟩ a1 s1' hr hp
      · apply hsr_push hs
        simp [strip, HS.readEv, HS.event, hs.blk, hs.cur, hs.attr]
      · intro a ha
        simp only [HS.pushRead] at ha ⊢
        rw [Array.toList_push, isW_push_read _ _ (by simp [HS.readEv, HS.event])] at ha
        exact hm.2 a ha
  | write addr e v deps k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    rw [handle] at hr; rw [handle, ← hm.1]
    cases hacc : access s1.allocs addr e true with
    | some err => rw [hacc] at hr; cases hr
    | none =>
      rw [hacc] at hr
      simp only at hr ⊢
      refine ih (s1.pushWrite addr v deps) (s2.pushWrite addr v deps) ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩
        ⟨by simp [HS.pushWrite, hm.1], ?_⟩ a1 s1' hr hp
      · apply hsr_push hs
        simp [strip, HS.event, hs.blk, hs.cur, hs.attr]
      · intro a ha
        simp only [HS.pushWrite] at ha ⊢
        rw [Array.toList_push, isW_push_write _ _ (by simp [HS.event])] at ha
        simp only [HS.event, not_or] at ha
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq, ha.2, if_false]
        exact hm.2 a ha.1
  | unspec k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    simp only [handle] at hr
    have := Dev.nunspec_mono o1 (k (o1.unspec s1.nunspec)) { s1 with nunspec := s1.nunspec + 1 }
    rw [hr] at this; simp at this; have := hp.2.1; omega
  | order n k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    simp only [handle] at hr
    have := Dev.nreduce_mono o1 (k (o1.orderOf s1.nreduce n)) { s1 with nreduce := s1.nreduce + 1 }
    rw [hr] at this; simp at this; have := hp.2.2; omega
  | setBlk b k ih => exact relW_setBlk ih
  | attr a k ih =>
    intro s1 s2 hs hm a1 s1' hr hp
    simp only [handle] at hr ⊢
    exact ih { s1 with attr := a } { s2 with attr := a } ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, hs.tr, rfl⟩
      ⟨hm.1, fun x hx => hm.2 x hx⟩ a1 s1' hr hp
  | tick k ih => exact relW_tick (ih ())


/-! ### Stores of related values -/

theorem relW_wr {addr : Nat} {e : ElemTy} {x1 x2 : Nat} {deps : List Nat} :
    RelW o1 o2 (fun _ _ => True) (wr addr e x1 deps) (wr addr e x2 deps) := by
  intro s1 s2 hs hm a1 s1' hr _
  simp only [wr] at hr ⊢
  rw [handle] at hr; rw [handle, ← hm.1]
  cases hacc : access s1.allocs addr e true with
  | some err => rw [hacc] at hr; cases hr
  | none =>
    rw [hacc] at hr
    simp only [handle] at hr ⊢
    cases hr
    refine ⟨(), _, rfl, trivial, ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩, ⟨by simp [HS.pushWrite, hm.1], ?_⟩⟩
    · apply hsr_push hs
      simp [strip, HS.event, hs.blk, hs.cur, hs.attr]
    · intro a ha
      simp only [HS.pushWrite] at ha ⊢
      rw [Array.toList_push, isW_push_write _ _ (by simp [HS.event])] at ha
      simp only [HS.event, not_or] at ha
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq, ha.2, if_false]
      exact hm.2 a ha.1

theorem storeLanes_relW (p v1 v2 : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) (hv : pat v1.lanes = pat v2.lanes) :
    ∀ is, RelW o1 o2 (fun _ _ => True) (storeLanes p v1 m pe deps is) (storeLanes p v2 m pe deps is) := by
  intro is
  induction is with
  | nil => exact relW_pure trivial
  | cons i is ih =>
    simp only [storeLanes]
    split
    · refine relW_bind (R := fun _ _ : Unit => True) ?_ fun _ _ _ => ih
      simp only [storeLane]
      rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1]; exact relW_ub
      · rw [h1, h2]; exact relW_wr
    · first
      | exact ih
      | exact relW_bind (relW_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

theorem storeViewLanes_relW (v1 v2 : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat)
    (hv : pat v1.lanes = pat v2.lanes) :
    ∀ is, RelW o1 o2 (fun _ _ => True) (storeViewLanes v1 addrs e deps is) (storeViewLanes v2 addrs e deps is) := by
  intro is
  induction is with
  | nil => exact relW_pure trivial
  | cons i is ih =>
    simp only [storeViewLanes]
    split
    · rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1, h2]; exact relW_bind (R := fun _ _ : Unit => True) relW_ub fun _ _ _ => ih
      · rw [h1, h2]; exact relW_bind relW_wr fun _ _ _ => ih
    · first
      | exact ih
      | exact relW_bind (relW_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

theorem storeStep_relW (h1 : o1.read = none) (h2 : o2.read = none) (p v1 v2 : Tile) (ms ds : List Val)
    (hv : pat v1.lanes = pat v2.lanes) :
    RelW o1 o2 (· = ·) (storeStep p v1 ms ds) (storeStep p v2 ms ds) := by
  unfold storeStep
  refine relW_bind_eq relW_liftEq fun ⟨m, pe, deps⟩ => ?_
  simp only
  rw [storeValOk_pat p v1 v2 m hv]
  refine relW_bind_eq relW_liftEq fun _ => ?_
  refine relW_bind_eq (relW_same h1 h2 _) fun inst => ?_
  exact relW_bind (storeLanes_relW p v1 v2 m pe deps hv _) fun _ _ _ => relW_pure rfl

theorem storeViewStep_relW (h1 : o1.read = none) (h2 : o2.read = none) (inb : Nat → List Bool) (v1 v2 : Tile)
    (vs idxs ds : List Val) (hv : pat v1.lanes = pat v2.lanes) :
    RelW o1 o2 (· = ·) (storeViewStep inb v1 vs idxs ds) (storeViewStep inb v2 vs idxs ds) := by
  unfold storeViewStep
  refine relW_bind_eq relW_liftEq fun ⟨pv, addrs, deps⟩ => ?_
  simp only
  rw [viewValOk_pat v1 v2 addrs hv]
  refine relW_bind_eq relW_liftEq fun _ => ?_
  refine relW_bind_eq (relW_same h1 h2 _) fun inst => ?_
  exact relW_bind (storeViewLanes_relW v1 v2 addrs _ deps hv _) fun _ _ _ => relW_pure rfl

/-- **A memory step.** Loads (all operands untainted) give equal results; stores of related values give
equal tokens. -/
theorem memStep_relW (h1 : o1.read = none) (h2 : o2.read = none) (fm : FloatModel) (s : Sig) (ta : List Bool)
    (vs1 vs2 : List Val) (hv : VRA ta vs1 vs2) (hlen : ta.length = vs1.length) (hok : memOK s ta = true) (n : Nat) :
    RelW o1 o2 (VRA (List.replicate n false)) (memStep fm s.toOp vs1) (memStep fm s.toOp vs2) := by
  simp only [memOK, Bool.and_eq_true] at hok
  obtain ⟨hw, hok⟩ := hok
  have hwk : isWeakOp s.toOp = true := by simp only [memWeak, Bool.and_eq_true] at hw; exact hw.1
  simp only [memOK0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hok
  rcases hok with (hall | ⟨⟨⟨hsh, hsg⟩, h0⟩, hrest⟩) | ⟨⟨hsh, hsg⟩, hrest⟩
  · have e := vra_eq hv fun i hi => by
      by_cases hi' : i < ta.length
      · have := hall (ta[i]) (List.getElem_mem hi')
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact this
      · exfalso; omega
    subst e
    exact relW_mono (relW_same h1 h2 _) fun a b hab => by subst hab; exact vra_refl _ _
  · obtain ⟨r, hr⟩ := seg11_eq hsg
    match vs1, vs2, hv, hlen with
    | [], [], hv, _ => exact relW_mono (relW_same h1 h2 _) fun a b hab => by subst hab; exact vra_refl _ _
    | [a1], [a2], hv, _ =>
      have : a1 = a2 := by have := hv.2 0 (by simp) (by simp); rw [h0] at this; exact this
      subst this; exact relW_mono (relW_same h1 h2 _) fun a b hab => by subst hab; exact vra_refl _ _
    | a1 :: x1 :: tl1, a2 :: x2 :: tl2, hv, hlen =>
      have ea : a1 = a2 := by have := hv.2 0 (by simp) (by simp); rw [h0] at this; exact this
      have et : tl1 = tl2 := by
        have h2' := vra_drop hv 2
        exact vra_eq h2' (drop_false hrest _ hlen)
      have hx : Sim x1 x2 := vr_sim (hv.2 1 (by simp) (by simp))
      subst ea et
      unfold memStep
      simp only [hsh, hwk, if_true, hr, splitSegs_11, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
      exact relW_mono (storeStep_relW h1 h2 _ _ _ _ _ (sim_ts hx).2.2) fun a b hab => by subst hab; exact vra_refl _ _
    | [], _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _, [], hv, _ => exact absurd hv.1 (by simp)
    | [_], _ :: _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _ :: _, [_], hv, _ => exact absurd hv.1 (by simp)
  · obtain ⟨r, hr⟩ := seg1_eq hsg
    match vs1, vs2, hv, hlen with
    | [], [], hv, _ => exact relW_mono (relW_same h1 h2 _) fun a b hab => by subst hab; exact vra_refl _ _
    | x1 :: tl1, x2 :: tl2, hv, hlen =>
      have et : tl1 = tl2 := by
        have h2' := vra_drop hv 1
        exact vra_eq h2' (drop_false hrest _ hlen)
      have hx : Sim x1 x2 := vr_sim (hv.2 0 (by simp) (by simp))
      subst et
      unfold memStep
      simp only [hsh, hwk, if_true, hr, splitSegs_1, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
      exact relW_mono (storeViewStep_relW h1 h2 _ _ _ _ _ _ (sim_ts hx).2.2) fun a b hab => by subst hab; exact vra_refl _ _
    | [], _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _, [], hv, _ => exact absurd hv.1 (by simp)


/-! ### Loops -/

theorem loopIter_relW (b1 b2 : Int → List Val → M (SCtrl × List Val)) (c : List Bool) (stp hi maxv : Int)
    (hb : ∀ iv cs1 cs2, VRA c cs1 cs2 → RelW o1 o2 (OR c) (b1 iv cs1) (b2 iv cs2)) :
    ∀ n iv cs1 cs2, VRA c cs1 cs2 →
      RelW o1 o2 (VRA c) (loopIter b1 stp hi maxv n iv cs1) (loopIter b2 stp hi maxv n iv cs2) := by
  intro n
  induction n with
  | zero => intro iv cs1 cs2 h; exact relW_pure h
  | succ n ih =>
    intro iv cs1 cs2 h
    simp only [loopIter]
    split
    · exact relW_pure h
    · refine relW_tick (relW_bind (hb iv cs1 cs2 h) fun r1 r2 hr => ?_)
      obtain ⟨c1, vs1⟩ := r1
      obtain ⟨c2, vs2⟩ := r2
      obtain ⟨hc, hv⟩ := hr
      simp only at hc hv
      subst hc
      cases c1 with
      | cont =>
        simp only
        split
        · exact relW_bind (R := fun _ _ : Unit => True) relW_ub fun _ _ _ => ih _ _ _ hv
        · first
          | exact ih _ _ _ hv
          | exact relW_bind (relW_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih _ _ _ hv
      | _ => exact relW_ub

theorem loopWhile_relW (b1 b2 : List Val → M (SCtrl × List Val)) (c : List Bool)
    (hb : ∀ cs1 cs2, VRA c cs1 cs2 → RelW o1 o2 (OR c) (b1 cs1) (b2 cs2)) :
    ∀ n cs1 cs2, VRA c cs1 cs2 → RelW o1 o2 (ORel c) (loopWhile b1 n cs1) (loopWhile b2 n cs2) := by
  intro n
  induction n with
  | zero => intro cs1 cs2 _ s1 s2 _ _ a1 s1' h1; simp [loopWhile, handle] at h1
  | succ n ih =>
    intro cs1 cs2 h
    simp only [loopWhile]
    refine relW_tick (relW_bind (hb cs1 cs2 h) fun r1 r2 hr => ?_)
    obtain ⟨c1, vs1⟩ := r1
    obtain ⟨c2, vs2⟩ := r2
    obtain ⟨hc, hv⟩ := hr
    simp only at hc hv
    subst hc
    cases c1 with
    | cont => exact ih _ _ hv
    | brk => exact relW_pure hv
    | ret => exact relW_pure trivial
    | _ => exact relW_ub


/-! ### The taint check with untainted loads -/

def tchkW : STree → (Nat → Bool) → Option (List Bool)
  | .done _ as, T => some (as.map T)
  | .bid _ res k, T => tchkW k (tbind T res 3 [false, false, false])
  | .pure s args res n k, T =>
    let ta := args.map T
    if ta.all (!·) && xIndep s.toOp then tchkW k (tbind T res n (List.replicate n false))
    else if floatOpNames.contains s.toOp.short && n == 1 then tchkW k (tbind T res 1 [true])
    else if (simOp s.toOp.short ta || simArith s.toOp ta) && xIndep s.toOp && n == 1 then tchkW k (tbind T res 1 [true])
    else if (s.toOp.short == "mmaf" || s.toOp.short == "mmai") && n == 1 then tchkW k (tbind T res 1 [true])
    else if (s.toOp.short == "ftof" || s.toOp.short == "itof") && n == 1 then tchkW k (tbind T res 1 [true])
    else if s.toOp.short == "fpowi" && ta.length == 2 && ta.getD 1 true == false && n == 1 then
      tchkW k (tbind T res 1 [true])
    else none
  | .mem s args res n k, T =>
    if memOK s (args.map T) && memIndep s.toOp then
      tchkW k (tbind T res n (List.replicate n false))
    else none
  | .mov srcs res k, T => tchkW k (tbind T res srcs.length (srcs.map T))
  | .ite c t e, T =>
    if T c then none else
    match tchkW t T, tchkW e T with
    | some a, some b => some (tjoin a b)
    | _, _ => none
  | .loop _ lb ub st init iv body res n k, T =>
    if T lb || T ub || T st then none else
    match fixLoop (fun c => tchkW body (tbind T iv (init.length + 1) (false :: c))) (init.length + 1) (init.map T) with
    | some c => tchkW k (tbind T res n c)
    | none => none
  | .wloop init bargs body res n k, T =>
    match fixLoop (fun c => tchkW body (tbind T bargs init.length c)) (init.length + 1) (init.map T) with
    | some c => tchkW k (tbind T res n c)
    | none => none
  | .red .., _ => none



/-! ### The lockstep theorem -/

theorem exec_relW (h1 : o1.read = none) (h2 : o2.read = none) (fm1 fm2 : FloatModel) (hm : MmaSize fm1) (hm1 : MmaShape fm1) (hm2 : MmaShape fm2)
    (hs : fm1.strictUB = fm2.strictUB) (cx : Ctx) :
    ∀ (t : STree) (T : Nat → Bool) (outs : List Bool), tchkW t T = some outs →
      ∀ ν1 ν2, ER T ν1 ν2 → RelW o1 o2 (OR outs) (exec fm1 cx t ν1) (exec fm2 cx t ν2) := by
  intro t
  induction t with
  | done c as =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW, Option.some.injEq] at h; subst h
    exact relW_pure ⟨rfl, vra_map hν as⟩
  | bid g res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res 3 (by cases g <;> rfl))
  | pure s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    split at h
    · rename_i hall
      simp only [Bool.and_eq_true] at hall
      have e := map_untainted hν hall.1
      simp only [exec]
      rw [← e, pureStep_x fm1 fm2 hs s.toOp _ hall.2]
      cases hp : pureStep fm2 s.toOp (args.map ν1.get) with
      | error err => exact relW_fail
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl]; exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res n hl)
        · rw [if_neg hl]; exact relW_fail
    · split at h
      · rename_i _ hfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hfl
        obtain ⟨hf, hn⟩ := hfl
        subst hn
        simp only [exec, pureStep_float fm1 s.toOp _ hf, pureStep_float fm2 s.toOp _ hf, List.length_singleton, if_true]
        exact ih _ _ h _ _ (er_bind hν (lr_vra (lr_one (sim_tile (floatLanes_ts2 fm1 fm2 _
          (simL_tsl (vra_simL (vra_map hν args))))))) res 1 rfl)
      · split at h
        · rename_i _ _ hsim
          simp only [Bool.and_eq_true, beq_iff_eq] at hsim
          obtain ⟨⟨hop, hx⟩, hn⟩ := hsim
          subst hn
          simp only [exec]
          rw [← pureStep_x fm1 fm2 hs s.toOp (args.map ν2.get) hx]
          cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
          | error err => exact relW_fail
          | ok rs1 =>
            obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm1 hm s.toOp (args.map T) _ _ (vra_map hν args) (by simp) hop rs1 hp
            rw [e2]
            simp only
            by_cases hl : rs1.length = 1
            · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
              exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
            · rw [if_neg hl]; exact relW_fail
        · split at h
          · rename_i _ _ _ hmm
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmm
            obtain ⟨hop, hn⟩ := hmm
            subst hn
            simp only [exec]
            cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
            | error err => exact relW_fail
            | ok rs1 =>
              obtain ⟨rs2, e2, hv⟩ := pureStep_mma2 fm1 fm2 hm1 hm2 s.toOp hop _ _ (vra_simL (vra_map hν args)) rs1 hp
              rw [e2]
              simp only
              by_cases hl : rs1.length = 1
              · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
              · rw [if_neg hl]; exact relW_fail
          · split at h
            · rename_i _ _ _ _ hcv
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcv
              obtain ⟨hop, hn⟩ := hcv
              subst hn
              simp only [exec]
              cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
              | error err => exact relW_fail
              | ok rs1 =>
                obtain ⟨rs2, e2, hv⟩ := pureStep_conv2 fm1 fm2 s.toOp hop _ _ (vra_simL (vra_map hν args)) rs1 hp
                rw [e2]
                simp only
                by_cases hl : rs1.length = 1
                · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                  exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
                · rw [if_neg hl]; exact relW_fail
            · split at h
              · rename_i _ _ _ _ _ hfp
                simp only [Bool.and_eq_true, beq_iff_eq] at hfp
                obtain ⟨⟨⟨hop, hlen⟩, ht1⟩, hn⟩ := hfp
                subst hn
                simp only [exec]
                have hva := vra_map hν args
                have hk : (args.map ν1.get)[1]! = (args.map ν2.get)[1]! :=
                  vra_eq_at hva ht1 (by simp at hlen ⊢; omega)
                cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
                | error err => exact relW_fail
                | ok rs1 =>
                  obtain ⟨rs2, e2, hv⟩ := pureStep_fpowi2 fm1 fm2 s.toOp hop _ _ (simL_get (vra_simL hva) 0) hk rs1 hp
                  rw [e2]
                  simp only
                  by_cases hl : rs1.length = 1
                  · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                    exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
                  · rw [if_neg hl]; exact relW_fail
              · cases h
  | mem s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      simp only [exec]
      rw [← memStep_x fm1 fm2 s.toOp _ hok.2]
      refine relW_bind (memStep_relW h1 h2 fm1 s (args.map T) _ _ (vra_map hν args) (by simp) hok.1 n) fun rs1 rs2 hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1 ▸ hl)]
        exact ih _ _ h _ _ (er_bind hν hrs res n hl)
      · rw [if_neg hl]; exact relW_ub
    · cases h
  | mov srcs res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_map hν srcs) res srcs.length (by simp))
  | ite c t e iht ihe =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    split at h
    · cases h
    · rename_i hc
      have e : ν1 c = ν2 c := er_untainted hν (by simpa using hc)
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relW_bind_eq relW_liftEq fun ct => relW_bind_eq relW_liftEq fun bb => ?_
        exact relW_bool_match _ (relW_mono (iht _ _ ha _ _ hν) fun _ _ hr => or_mono hr (tle_join_l a b))
          (relW_mono (ihe _ _ hb _ _ hν) fun _ _ hr => or_mono hr (tle_join_r a b))
      · cases h
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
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
        refine relW_bind_eq relW_liftEq fun ⟨el, lo, hi, stp, maxv, bound⟩ => ?_
        refine relW_bind (loopIter_relW _ _ c stp hi maxv ?_ bound lo _ _ (vra_mono (vra_map hν init) hge))
          fun vs1 vs2 hvs => ?_
        · intro i cs1 cs2 hcs
          by_cases hl : cs1.length = init.length
          · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
            exact relW_mono (ihb _ _ hy _ _ (er_bind hν (vra_cons_false hcs _) iv (init.length + 1) (by simp [hl])))
              fun _ _ hr => or_mono hr hle
          · rw [if_neg hl]; exact relW_fail
        · by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relW_fail
      · cases h
  | wloop init bargs body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkW] at h
    split at h
    · rename_i c hc
      obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
      have hge := fixLoop_ge _ _ _ _ hc
      simp only [exec]
      refine relW_bind (loopWhile_relW _ _ c ?_ loopBound _ _ (vra_mono (vra_map hν init) hge)) fun r1 r2 hr => ?_
      · intro cs1 cs2 hcs
        by_cases hl : cs1.length = init.length
        · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
          exact relW_mono (ihb _ _ hy _ _ (er_bind hν hcs bargs init.length hl)) fun _ _ hr => or_mono hr hle
        · rw [if_neg hl]; exact relW_fail
      · match r1, r2, hr with
        | none, none, _ => exact relW_pure ⟨rfl, vra_refl _ _⟩
        | some vs1, some vs2, hvs =>
          simp only
          by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relW_fail
    · cases h
  | red s args bargs body res k ihb ihk =>
    intro T outs h
    simp [tchkW] at h



theorem runBlocks_relW (h1 : o1.read = none) (h2 : o2.read = none) (fm1 fm2 : FloatModel) (hm : MmaSize fm1)
    (hm1 : MmaShape fm1) (hm2 : MmaShape fm2) (hs : fm1.strictUB = fm2.strictUB) (K : Kernel)
    (L : Launch) (outs : List Bool) (ht : tchkW K.body (fun _ => false) = some outs) :
    ∀ k, RelW o1 o2 (fun _ _ => True) (runBlocks fm1 K L k) (runBlocks fm2 K L k) := by
  intro k
  induction k with
  | zero => exact relW_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relW_bind ih fun _ _ _ => relW_bind (relW_setBlk (relW_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    refine relW_bind (exec_relW h1 h2 fm1 fm2 hm hm1 hm2 hs _ K.body _ outs ht _ _ fun a => rfl) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    obtain ⟨hc, -⟩ := hr
    simp only at hc
    subst hc
    cases c1 with
    | ret => exact relW_pure trivial
    | next => exact relW_pure trivial
    | _ => exact relW_ub

/-- **Definedness transfers between float models, loads untainted.** If `tchkW` accepts the kernel and
its canonical run under `fm1` completes race-free with no read after a write to the same address, no
unspecified value and no reduction, the kernel is `Defined` under `fm2`. -/
theorem defined_of_taintW (fm1 fm2 : FloatModel) (hm : MmaSize fm1) (hm1 : MmaShape fm1) (hm2 : MmaShape fm2)
    (hs : fm1.strictUB = fm2.strictUB) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (outs : List Bool) (ht : tchkW K.body (fun _ => false) = some outs)
    (s : HS) (hrun : handle Oracle.canonical (program fm1 P L) L.initState = (.ok (), s))
    (hp : Proph s) (hrf : RaceFree s.trace.toList) : Defined fm2 P L := by
  rw [defined_iff_canonical]
  intro o ho
  have hrel : RelW Oracle.canonical o (fun _ _ => True) (program fm1 P L) (program fm2 P L) := by
    simp only [program, hK]
    exact runBlocks_relW rfl ho fm1 fm2 hm hm1 hm2 hs K L outs ht _
  obtain ⟨a2, s2, h2, -, hs2, -⟩ := hrel L.initState L.initState (hsr_refl _) (memEq_refl _) () s hrun hp
  show (handle o (program fm2 P L) L.initState).1 = _ ∧ RaceFree (handle o (program fm2 P L) L.initState).2.trace.toList
  rw [h2]
  exact ⟨rfl, raceFree_strip hs2.tr hrf⟩

end TIV.Meta.MT
