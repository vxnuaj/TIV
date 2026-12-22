/-
Data independence (not implemented): if the canonical execution of a kernel completes
race-free, and a static taint check shows that values depending on choices (memory reads, unspecified
lanes, reduction orders) never decide control, addresses or failure, then every execution completes
race-free, so the kernel is `Defined`.

Part A: a one-directional relational lemma over the handler. `RelM o1 o2 R t1 t2`: whenever `t1`
completes under `o1` from a state, `t2` completes under `o2` from any related state, with related
results and states. States are related when they agree on everything except recorded values.
-/
import TIV.Meta.Verified

namespace TIV.Meta

open TIV TIV.Sem

/-- An event with its value forgotten. -/
def strip (e : Event) : Event := { e with val := 0 }

theorem accessL_congr (addr : Nat) (elem : ElemTy) (w : Bool) :
    ∀ (as bs : List Alloc), as.map Alloc.shape = bs.map Alloc.shape → accessL addr elem w as = accessL addr elem w bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq, Alloc.shape, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    simp only [accessL, h1, h2, h3, h4, accessL_congr addr elem w as bs h5]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Accesses depend only on the allocations' shapes, not their initial contents. -/
theorem access_congr {a b : Array Alloc} (h : a.toList.map Alloc.shape = b.toList.map Alloc.shape) (addr : Nat)
    (elem : ElemTy) (w : Bool) : access a addr elem w = access b addr elem w :=
  accessL_congr addr elem w _ _ h

/-- States that agree on everything except memory contents (initial or current) and recorded values. -/
structure HSR (s1 s2 : HS) : Prop where
  allocs : s1.allocs.toList.map Alloc.shape = s2.allocs.toList.map Alloc.shape
  blk : s1.blk = s2.blk
  cur : s1.cur = s2.cur
  next : s1.next = s2.next
  nunspec : s1.nunspec = s2.nunspec
  nreduce : s1.nreduce = s2.nreduce
  tr : s1.trace.toList.map strip = s2.trace.toList.map strip
  attr : s1.attr = s2.attr

theorem hsr_refl (s : HS) : HSR s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def RelM (o1 o2 : Oracle) (R : α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, HSR s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') →
    ∃ a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ R a1 a2 ∧ HSR s1' s2'

variable {o1 o2 : Oracle}

theorem relM_pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) : RelM o1 o2 R (pure a) (pure b) := by
  intro s1 s2 hs a1 s1' h1
  simp only [pure, handle] at h1; cases h1
  exact ⟨b, s2, rfl, h, hs⟩

theorem relM_bind {R : α → β → Prop} {S : γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelM o1 o2 R t1 t2)
    (hf : ∀ a b, R a b → RelM o1 o2 S (f1 a) (f2 b)) : RelM o1 o2 S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs c1 s1' h1
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hm
    obtain ⟨b, s2m, h2, hab, hs'⟩ := h s1 s2 hs a s1m hm
    obtain ⟨c2, s2', h3, hc, hs''⟩ := hf a b hab s1m s2m hs' c1 s1' h1
    exact ⟨c2, s2', by rw [handle_bind, h2]; exact h3, hc, hs''⟩
  · cases h1

theorem relM_lift {R : α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R a b) : RelM o1 o2 R (liftM x1) (liftM x2) := by
  intro s1 s2 hs a1 s1' h1
  rw [handle_lift] at h1
  cases hx : x1 with
  | ok a =>
    rw [hx] at h1; cases h1
    obtain ⟨b, hb, hr⟩ := h _ hx
    exact ⟨b, s2, by rw [handle_lift, hb], hr, hs⟩
  | error e => rw [hx] at h1; cases h1

theorem relM_fail {R : α → β → Prop} {e : Fail} {t2 : Eff β} : RelM o1 o2 R (.fail e) t2 := by
  intro s1 s2 _ a1 s1' h1; simp [handle] at h1

theorem relM_mono {R R' : α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelM o1 o2 R t1 t2)
    (hR : ∀ a b, R a b → R' a b) : RelM o1 o2 R' t1 t2 := by
  intro s1 s2 hs a1 s1' h1
  obtain ⟨a2, s2', h2, hr, hs'⟩ := h s1 s2 hs a1 s1' h1
  exact ⟨a2, s2', h2, hR _ _ hr, hs'⟩

theorem hsr_push {s1 s2 : HS} {e1 e2 : Event} (h : HSR s1 s2) (he : strip e1 = strip e2) :
    (s1.trace.push e1).toList.map strip = (s2.trace.push e2).toList.map strip := by
  simp [h.tr, he]

theorem relM_read {R : α → β → Prop} {addr : Nat} {e : ElemTy} {deps : List Nat}
    {k1 : Nat → Eff α} {k2 : Nat → Eff β} (h : ∀ v1 v2, RelM o1 o2 R (k1 v1) (k2 v2)) :
    RelM o1 o2 R (.read addr e deps k1) (.read addr e deps k2) := by
  intro s1 s2 hs a1 s1' h1
  rw [handle] at h1; rw [handle, ← access_congr hs.allocs]
  cases hacc : access s1.allocs addr e false with
  | some err => rw [hacc] at h1; cases h1
  | none =>
    rw [hacc] at h1
    simp only at h1 ⊢
    refine h _ _ (s1.pushRead (s1.readEv addr deps) (o1.answer s1 (s1.readEv addr deps)))
      (s2.pushRead (s2.readEv addr deps) (o2.answer s2 (s2.readEv addr deps))) ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩ a1 s1' h1
    apply hsr_push hs
    simp [strip, HS.readEv, HS.event, hs.blk, hs.cur, hs.attr]

theorem relM_write {R : α → β → Prop} {addr : Nat} {e : ElemTy} {v1 v2 : Nat} {deps : List Nat}
    {k1 : Eff α} {k2 : Eff β} (h : RelM o1 o2 R k1 k2) :
    RelM o1 o2 R (.write addr e v1 deps k1) (.write addr e v2 deps k2) := by
  intro s1 s2 hs a1 s1' h1
  rw [handle] at h1; rw [handle, ← access_congr hs.allocs]
  cases hacc : access s1.allocs addr e true with
  | some err => rw [hacc] at h1; cases h1
  | none =>
    rw [hacc] at h1
    simp only at h1 ⊢
    refine h (s1.pushWrite addr v1 deps) (s2.pushWrite addr v2 deps) ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, hs.nreduce, ?_, rfl⟩ a1 s1' h1
    apply hsr_push hs
    simp [strip, HS.event, hs.blk, hs.cur, hs.attr]

theorem relM_fresh {R : α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : ∀ n, RelM o1 o2 R (k1 n) (k2 n)) : RelM o1 o2 R (.fresh k1) (.fresh k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← hs.next]
  exact h s1.next s1.fresh s2.fresh ⟨hs.allocs, hs.blk, hs.next, by simp [HS.fresh, hs.next], hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩ a1 s1' h1

theorem relM_unspec {R : α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : ∀ v1 v2, RelM o1 o2 R (k1 v1) (k2 v2)) : RelM o1 o2 R (.unspec k1) (.unspec k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h (o1.unspec s1.nunspec) (o2.unspec s2.nunspec) { s1 with nunspec := s1.nunspec + 1 } { s2 with nunspec := s2.nunspec + 1 }
    ⟨hs.allocs, hs.blk, hs.cur, hs.next, by simp [hs.nunspec], hs.nreduce, hs.tr, hs.attr⟩ a1 s1' h1

theorem orderOf_perm (o : Oracle) (k n : Nat) : (o.orderOf k n).Perm (List.range n) := by
  simp only [Oracle.orderOf]
  split
  · rename_i h; exact List.isPerm_iff.mp h
  · exact List.Perm.refl _

theorem relM_order {R : α → β → Prop} {n : Nat} {k1 : List Nat → Eff α} {k2 : List Nat → Eff β}
    (h : ∀ l1 l2, l1.Perm (List.range n) → l2.Perm (List.range n) → RelM o1 o2 R (k1 l1) (k2 l2)) :
    RelM o1 o2 R (.order n k1) (.order n k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h (o1.orderOf s1.nreduce n) (o2.orderOf s2.nreduce n) (orderOf_perm _ _ _) (orderOf_perm _ _ _)
    { s1 with nreduce := s1.nreduce + 1 } { s2 with nreduce := s2.nreduce + 1 }
    ⟨hs.allocs, hs.blk, hs.cur, hs.next, hs.nunspec, by simp [hs.nreduce], hs.tr, hs.attr⟩ a1 s1' h1

theorem relM_setBlk {R : α → β → Prop} {b : Nat} {k1 : Eff α} {k2 : Eff β} (h : RelM o1 o2 R k1 k2) :
    RelM o1 o2 R (.setBlk b k1) (.setBlk b k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h { s1 with blk := b } { s2 with blk := b } ⟨hs.allocs, rfl, hs.cur, hs.next, hs.nunspec, hs.nreduce, hs.tr, hs.attr⟩ a1 s1' h1

theorem relM_tick {R : α → β → Prop} {k1 : Unit → Eff α} {k2 : Unit → Eff β}
    (h : RelM o1 o2 R (k1 ()) (k2 ())) : RelM o1 o2 R (.tick k1) (.tick k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h _ _ hs a1 s1' h1

theorem raceFree_strip {tr1 tr2 : List Event} (h : tr1.map strip = tr2.map strip) (hr : RaceFree tr1) :
    RaceFree tr2 := by
  have e1 : ∀ a b : Event, conflict (strip a) (strip b) = conflict a b := by intro a b; rfl
  have e2 : ∀ a b : Event, hb (strip a) (strip b) = hb a b := by intro a b; rfl
  have h1 : RaceFree (tr1.map strip) := by
    unfold RaceFree at *; rw [List.pairwise_map]; exact hr.imp fun h' hc => by rw [e2, e2]; exact h' (by rw [← e1]; exact hc)
  rw [h] at h1
  unfold RaceFree at *; rw [List.pairwise_map] at h1
  exact h1.imp fun h' hc => by have := h' (by rw [e1]; exact hc); rwa [e2, e2] at this

/-! ### Part B: related values -/

/-- The poison pattern of a lane array. -/
def pat (a : Array Lane) : List Bool := a.toList.map Lane.isPoison

/-- Tiles with the same type and poison pattern (their bits may differ). -/
def TS (t1 t2 : Tile) : Prop := t1.shape = t2.shape ∧ t1.elem = t2.elem ∧ pat t1.lanes = pat t2.lanes

/-- Values that are equal, or tiles with the same type and poison pattern. -/
def Sim (a b : Val) : Prop := a = b ∨ ∃ t1 t2, a = .tile t1 ∧ b = .tile t2 ∧ TS t1 t2

/-- Related values: equal when untainted, `Sim` when tainted. -/
def VR (tainted : Bool) (a b : Val) : Prop := if tainted then Sim a b else a = b

theorem vr_sim {b : Bool} {x y : Val} (h : VR b x y) : Sim x y := by
  cases b
  · simp only [VR] at h; exact Or.inl h
  · simpa [VR] using h

theorem pat_push (a : Array Lane) (l : Lane) : pat (a.push l) = pat a ++ [l.isPoison] := by
  simp [pat]

theorem relM_rd {addr : Nat} {e : ElemTy} {deps : List Nat} :
    RelM o1 o2 (fun _ _ => True) (rd addr e deps) (rd addr e deps) :=
  relM_read fun _ _ => relM_pure trivial

theorem relM_unspecValue : RelM o1 o2 (fun _ _ => True) unspecValue unspecValue :=
  relM_unspec fun _ _ => relM_pure trivial

/-- The lanes of the two loads have the same poison pattern. -/
theorem loadPtrLanes_rel (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (is : List Nat) (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelM o1 o2 (fun a b => pat a = pat b) (loadPtrLanes p m pad pe deps is acc1) (loadPtrLanes p m pad pe deps is acc2) := by
  intro is
  induction is with
  | nil => intro acc1 acc2 h; exact relM_pure h
  | cons i is ih =>
    intro acc1 acc2 h
    simp only [loadPtrLanes]
    have step : ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelM o1 o2 (fun a b => pat a = pat b) (loadPtrLanes p m pad pe deps is (acc1.push l1))
          (loadPtrLanes p m pad pe deps is (acc2.push l2)) :=
      fun l1 l2 hl => ih _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relM_bind relM_rd fun _ _ _ => relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step
    · split
      · exact relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step
      · exact relM_bind relM_unspecValue fun _ _ _ => relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step

theorem loadViewLanes_rel (e : ElemTy) (pad : Option Nat) (deps : List Nat) :
    ∀ (as : List (Option Nat)) (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelM o1 o2 (fun a b => pat a = pat b) (loadViewLanes e pad deps as acc1) (loadViewLanes e pad deps as acc2) := by
  intro as
  induction as with
  | nil => intro acc1 acc2 h; exact relM_pure h
  | cons a as ih =>
    intro acc1 acc2 h
    simp only [loadViewLanes]
    have step : ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelM o1 o2 (fun a b => pat a = pat b) (loadViewLanes e pad deps as (acc1.push l1))
          (loadViewLanes e pad deps as (acc2.push l2)) :=
      fun l1 l2 hl => ih _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relM_bind relM_rd fun _ _ _ => relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step
    · split
      · exact relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step
      · exact relM_bind relM_unspecValue fun _ _ _ => relM_bind (relM_pure (R := fun l1 l2 : Lane => l1.isPoison = l2.isPoison) rfl) step

theorem pat_get {a b : Array Lane} (h : pat a = pat b) (i : Nat) : (a[i]!).isPoison = (b[i]!).isPoison := by
  have hs : a.size = b.size := by
    have := congrArg List.length h; simpa [pat] using this
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi, getElem!_pos b i (by omega)]
    have := congrArg (fun l => l[i]?) h
    simp [pat, hi, (by omega : i < b.size)] at this
    exact this
  · rw [getElem!_neg a i hi, getElem!_neg b i (by omega)]

theorem lane_cases {l1 l2 : Lane} (h : l1.isPoison = l2.isPoison) :
    (l1 = .poison ∧ l2 = .poison) ∨ ∃ x1 x2, l1 = .v x1 ∧ l2 = .v x2 := by
  cases l1 <;> cases l2 <;> simp_all [Lane.isPoison]

theorem relM_wr {addr : Nat} {e : ElemTy} {x1 x2 : Nat} {deps : List Nat} :
    RelM o1 o2 (fun _ _ => True) (wr addr e x1 deps) (wr addr e x2 deps) :=
  relM_write (relM_pure trivial)

theorem relM_ub {R : α → β → Prop} {m : String} {t2 : Eff β} :
    RelM o1 o2 R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1
  rw [handle_lift] at h1; simp [ub] at h1

theorem storeLanes_rel (p v1 v2 : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) (hv : pat v1.lanes = pat v2.lanes) :
    ∀ is, RelM o1 o2 (fun _ _ => True) (storeLanes p v1 m pe deps is) (storeLanes p v2 m pe deps is) := by
  intro is
  induction is with
  | nil => exact relM_pure trivial
  | cons i is ih =>
    simp only [storeLanes]
    split
    · refine relM_bind (R := fun _ _ : Unit => True) ?_ fun _ _ _ => ih
      simp only [storeLane]
      rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1]; exact relM_ub
      · rw [h1, h2]; exact relM_wr
    · first
      | exact ih
      | exact relM_bind (relM_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

theorem storeViewLanes_rel (v1 v2 : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat)
    (hv : pat v1.lanes = pat v2.lanes) :
    ∀ is, RelM o1 o2 (fun _ _ => True) (storeViewLanes v1 addrs e deps is) (storeViewLanes v2 addrs e deps is) := by
  intro is
  induction is with
  | nil => exact relM_pure trivial
  | cons i is ih =>
    simp only [storeViewLanes]
    split
    · rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1, h2]; exact relM_bind (R := fun _ _ : Unit => True) relM_ub fun _ _ _ => ih
      · rw [h1, h2]; exact relM_bind relM_wr fun _ _ _ => ih
    · first
      | exact ih
      | exact relM_bind (relM_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih

/-- Related result lists, position `i` tainted when `T i`. -/
def LR (T : Nat → Bool) (xs ys : List Val) : Prop :=
  xs.length = ys.length ∧ ∀ i, VR (T i) (xs.getD i default) (ys.getD i default)

theorem relM_liftEq {x : PM α} : RelM o1 o2 (· = ·) (liftM x) (liftM x) :=
  relM_lift fun a h => ⟨a, h, rfl⟩

theorem relM_freshInst : RelM o1 o2 (· = ·) freshInst freshInst :=
  relM_fresh fun n => relM_pure rfl

/-- A bind whose first computation is identical on both sides. -/
theorem relM_bind_eq {S : γ → δ → Prop} {t1 t2 : Eff α} {f1 : α → Eff γ} {f2 : α → Eff δ}
    (h : RelM o1 o2 (· = ·) t1 t2) (hf : ∀ a, RelM o1 o2 S (f1 a) (f2 a)) : RelM o1 o2 S (t1 >>= f1) (t2 >>= f2) :=
  relM_bind h fun a b hab => by subst hab; exact hf a

theorem lr_load (shape : List Nat) (e : ElemTy) (l1 l2 : Array Lane) (inst : Nat) (deps : List Nat) (h : pat l1 = pat l2) :
    LR (fun i => i == 0) [.tile { shape, elem := e, lanes := l1 }, .token (inst :: deps)]
      [.tile { shape, elem := e, lanes := l2 }, .token (inst :: deps)] := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact Or.inr ⟨_, _, rfl, rfl, rfl, rfl, h⟩
  | 1 => rfl
  | _ + 2 => rfl

theorem loadPtrStep_rel (oty : Ty) (p : Tile) (ms pads ds : List Val) :
    RelM o1 o2 (LR fun i => i == 0) (loadPtrStep oty p ms pads ds) (loadPtrStep oty p ms pads ds) := by
  unfold loadPtrStep
  refine relM_bind_eq relM_liftEq fun ⟨m, pad, pe, deps, shape, e⟩ => ?_
  refine relM_bind_eq relM_freshInst fun inst => ?_
  exact relM_bind (loadPtrLanes_rel p m pad pe deps _ _ _ rfl) fun l1 l2 h => relM_pure (lr_load shape e l1 l2 inst deps h)

theorem loadViewStep_rel (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) :
    RelM o1 o2 (LR fun i => i == 0) (loadViewStep oty inb vs idxs ds) (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep
  refine relM_bind_eq relM_liftEq fun ⟨pv, addrs, deps, shape, e⟩ => ?_
  refine relM_bind_eq relM_freshInst fun inst => ?_
  exact relM_bind (loadViewLanes_rel _ _ deps _ _ _ rfl) fun l1 l2 h => relM_pure (lr_load shape e l1 l2 inst deps h)

theorem storeValOk_pat (p v1 v2 : Tile) (m : Option Tile) (h : pat v1.lanes = pat v2.lanes) :
    storeValOk p v1 m = storeValOk p v2 m := by
  unfold storeValOk
  simp only [pat_get h]

theorem viewValOk_pat (v1 v2 : Tile) (addrs : Array (Option Nat)) (h : pat v1.lanes = pat v2.lanes) :
    viewValOk v1 addrs = viewValOk v2 addrs := by
  unfold viewValOk
  simp only [pat_get h]

theorem storeStep_rel (p v1 v2 : Tile) (ms ds : List Val) (hv : pat v1.lanes = pat v2.lanes) :
    RelM o1 o2 (· = ·) (storeStep p v1 ms ds) (storeStep p v2 ms ds) := by
  unfold storeStep
  refine relM_bind_eq relM_liftEq fun ⟨m, pe, deps⟩ => ?_
  simp only
  rw [storeValOk_pat p v1 v2 m hv]
  refine relM_bind_eq relM_liftEq fun _ => ?_
  refine relM_bind_eq relM_freshInst fun inst => ?_
  exact relM_bind (storeLanes_rel p v1 v2 m pe deps hv _) fun _ _ _ => relM_pure rfl

theorem storeViewStep_rel (inb : Nat → List Bool) (v1 v2 : Tile) (vs idxs ds : List Val) (hv : pat v1.lanes = pat v2.lanes) :
    RelM o1 o2 (· = ·) (storeViewStep inb v1 vs idxs ds) (storeViewStep inb v2 vs idxs ds) := by
  unfold storeViewStep
  refine relM_bind_eq relM_liftEq fun ⟨pv, addrs, deps⟩ => ?_
  simp only
  rw [viewValOk_pat v1 v2 addrs hv]
  refine relM_bind_eq relM_liftEq fun _ => ?_
  refine relM_bind_eq relM_freshInst fun inst => ?_
  exact relM_bind (storeViewLanes_rel v1 v2 addrs _ deps hv _) fun _ _ _ => relM_pure rfl

/-! ### Part C: pure operations on related values -/

theorem ts_refl (t : Tile) : TS t t := ⟨rfl, rfl, rfl⟩

theorem sim_ts {a b : Val} (h : Sim a b) : TS a.tileD b.tileD := by
  rcases h with rfl | ⟨t1, t2, rfl, rfl, h⟩
  · exact ts_refl _
  · exact h

theorem ts_size {t1 t2 : Tile} (h : TS t1 t2) : t1.lanes.size = t2.lanes.size := by
  have := congrArg List.length h.2.2; simpa [pat] using this

/-- Pointwise related tile lists. -/
def TSL : List Tile → List Tile → Prop
  | [], [] => True
  | a :: as, b :: bs => TS a b ∧ TSL as bs
  | _, _ => False

theorem tsl_head {ts1 ts2 : List Tile} (h : TSL ts1 ts2) : TS ts1[0]! ts2[0]! := by
  match ts1, ts2, h with
  | [], [], _ => exact ts_refl _
  | a :: _, b :: _, h => exact h.1

theorem tsl_any {ts1 ts2 : List Tile} (h : TSL ts1 ts2) (i : Nat) :
    (ts1.map (·.lanes[i]!)).any Lane.isPoison = (ts2.map (·.lanes[i]!)).any Lane.isPoison := by
  induction ts1 generalizing ts2 with
  | nil => match ts2, h with | [], _ => rfl
  | cons a as ih =>
    match ts2, h with
    | b :: bs, h =>
      simp only [List.map_cons, List.any_cons]
      rw [pat_get h.1.2.2 i, ih h.2]

theorem floatLanes_ts (fm : FloatModel) (n : String) {ts1 ts2 : List Tile} (h : TSL ts1 ts2) :
    TS (floatLanes fm n ts1) (floatLanes fm n ts2) := by
  have h0 := tsl_head h
  refine ⟨h0.1, h0.2.1, ?_⟩
  simp only [floatLanes, pat, Array.toList_map, List.map_map]
  rw [ts_size h0]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [tsl_any h i]
  split <;> rfl

/-- Pointwise `Sim` value lists. -/
def SimL : List Val → List Val → Prop
  | [], [] => True
  | a :: as, b :: bs => Sim a b ∧ SimL as bs
  | _, _ => False

theorem simL_tsl {vs1 vs2 : List Val} (h : SimL vs1 vs2) : TSL (vs1.map Val.tileD) (vs2.map Val.tileD) := by
  induction vs1 generalizing vs2 with
  | nil => match vs2, h with | [], _ => trivial
  | cons a as ih => match vs2, h with | b :: bs, h => exact ⟨sim_ts h.1, ih h.2⟩

theorem simL_get {vs1 vs2 : List Val} (h : SimL vs1 vs2) (i : Nat) : Sim vs1[i]! vs2[i]! := by
  induction vs1 generalizing vs2 i with
  | nil => match vs2, h with | [], _ => exact Or.inl rfl
  | cons a as ih =>
    match vs2, h, i with
    | b :: bs, h, 0 => exact h.1
    | b :: bs, h, i + 1 => exact ih h.2 i

theorem lr_one {a b : Val} (h : Sim a b) : LR (fun _ => true) [a] [b] := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => simpa [VR] using h
  | _ + 1 => simp [VR]; exact Or.inl rfl

theorem sim_tile {t1 t2 : Tile} (h : TS t1 t2) : Sim (.tile t1) (.tile t2) := Or.inr ⟨t1, t2, rfl, rfl, h⟩

theorem pureStep_float (fm : FloatModel) (op : Op) (vals : List Val) (h : floatOpNames.contains op.short = true) :
    pureStep fm op vals = .ok [.tile (floatLanes fm (floatKey op) (vals.map Val.tileD))] := by
  simp only [floatOpNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [pureStep, h] <;> rfl

theorem pat_map {a : Array Lane} {f : Lane → Lane} (hf : ∀ l, (f l).isPoison = l.isPoison) : pat (a.map f) = pat a := by
  simp only [pat, Array.toList_map, List.map_map]
  apply List.map_congr_left; intro l _; exact hf l

/-- Integer and comparison operations whose lanes are computed one by one and never become poison:
`mini`/`maxi`, `cmpi`, `cmpf`, `exti`, and `trunci` without an overflow flag. -/
def simLane (op : Op) (T : List Bool) : Bool :=
  (["mini", "maxi", "cmpi", "cmpf"].contains op.short && T.length == 2) ||
  (op.short == "exti" && T.length == 1) ||
  (op.short == "trunci" && (enumV op "overflow").getD "none" == "none" && T.length == 1)

/-- Unflagged integer arithmetic, and the lane-wise operations above: lanes are poison exactly where an
operand lane is. -/
def simArith (op : Op) (T : List Bool) : Bool :=
  (Check.arithNames.contains op.short && (enumV op "overflow").getD "none" == "none" && T.length == 2) || simLane op T

/-- Tainted operands are allowed for these operations: the result's type and poison pattern depend only
on the operands' types and poison patterns, and success only on those and the untainted operands. -/
def simOp0 (op : String) (T : List Bool) : Bool :=
  floatOpNames.contains op ||
  (["ftof", "itof", "reshape", "broadcast", "permute"].contains op && T.length == 1) ||
  (op == "select" && T.length == 3 && T[0]! == false) ||
  (op == "fpowi" && T.length == 2 && T[1]! == false) ||
  ((op == "mmaf" || op == "mmai") && T.length == 3)

/-- `extract` with untainted indices: the result has the source's poison pattern at fixed positions. -/
def simExtract (op : String) (T : List Bool) : Bool :=
  op == "extract" && !T.isEmpty && (T.drop 1).all (· == false)

/-- `cat` of two tiles: every result lane is a source lane at a position fixed by the shapes. -/
def simCat (op : String) (T : List Bool) : Bool := op == "cat" && T.length == 2

def simOp (op : String) (T : List Bool) : Bool := simCat op T || (simOp0 op T || simExtract op T)

theorem pat_range_map {n : Nat} {f g : Nat → Lane} (h : ∀ i, (f i).isPoison = (g i).isPoison) :
    pat ((Array.range n).map f) = pat ((Array.range n).map g) := by
  simp only [pat, Array.toList_map, List.map_map]
  apply List.map_congr_left; intro i _; exact h i

theorem select_rel (fm : FloatModel) (op : Op) (hop : op.short = "select") (c x1 y1 x2 y2 : Val)
    (hx : Sim x1 x2) (hy : Sim y1 y2) (rs1 : List Val) (hr : pureStep fm op [c, x1, y1] = .ok rs1) :
    ∃ rs2, pureStep fm op [c, x2, y2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have tx := sim_ts hx
  have ty := sim_ts hy
  simp only [pureStep, hop, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ] at hr ⊢
  split
  · rename_i hsz
    rw [if_pos hsz] at hr
    split
    · rename_i hl
      rw [hl] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
      simp only [pat, Array.toList_map, List.map_map]
      have := congrArg List.length tx.2.2
      simp only [pat, List.length_map] at this
      apply List.ext_getElem (by simpa using this)
      intro i _ _; simp
    · rename_i b hl
      rw [hl] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      refine ⟨_, rfl, lr_one ?_⟩
      split
      · exact hx
      · exact hy
  · rename_i hsz
    rw [if_neg hsz] at hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
    rw [ts_size tx]
    apply pat_range_map
    intro i
    split
    · rfl
    · split
      · exact pat_get tx.2.2 i
      · exact pat_get ty.2.2 i

theorem unary_rel (fm : FloatModel) (op : Op) (hop : ["ftof", "itof", "reshape", "broadcast", "permute"].contains op.short = true)
    (a1 a2 : Val) (ha : Sim a1 a2) (rs1 : List Val) (hr : pureStep fm op [a1] = .ok rs1) :
    ∃ rs2, pureStep fm op [a2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have ta := sim_ts ha
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hop
  rcases hop with h | h | h | h | h <;>
    simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq] at hr ⊢ <;>
    subst hr <;> refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
  · rw [pat_map (fun l => by cases l <;> rfl), pat_map (fun l => by cases l <;> rfl)]; exact ta.2.2
  · rw [pat_map (fun l => by cases l <;> rfl), pat_map (fun l => by cases l <;> rfl)]; exact ta.2.2
  · exact ta.2.2
  · simp only [mkTile]
    apply pat_range_map
    intro i
    rw [ta.1]
    exact pat_get ta.2.2 _
  · simp only [mkTile]
    apply pat_range_map
    intro i
    rw [ta.1]
    exact pat_get ta.2.2 _

/-- The float model's `mma` returns arrays whose size depends only on the operand sizes. -/
def MmaSize (fm : FloatModel) : Prop :=
  ∀ ea ec m k n (A B C A' B' C' : Array Nat), A.size = A'.size → B.size = B'.size → C.size = C'.size →
    (fm.mma ea ec m k n A B C).size = (fm.mma ea ec m k n A' B' C').size

theorem execModel_mmaSize : MmaSize execModel := by
  intro ea ec m k n A B C A' B' C' _ _ _
  simp [execModel, execMma]

theorem any_poison_eq {a b : Array Lane} (h : pat a = pat b) : a.any Lane.isPoison = b.any Lane.isPoison := by
  have e : ∀ x : Array Lane, x.any Lane.isPoison = (pat x).any id := by
    intro x; simp [pat, Array.any_toList, List.any_map]
  rw [e, e, h]

theorem pat_mapv (r : Array Nat) : pat (r.map Lane.v) = List.replicate r.size false := by
  simp [pat, List.map_map, Function.comp_def, Lane.isPoison, List.map_const']

theorem pat_poison (a : Array Lane) : pat (a.map fun _ => Lane.poison) = List.replicate a.size true := by
  simp [pat, List.map_map, Function.comp_def, Lane.isPoison, List.map_const']

theorem pat_size {a b : Array Lane} (h : pat a = pat b) : a.size = b.size := by
  have := congrArg List.length h; simpa [pat] using this

theorem mma_fold_pat (fm : FloatModel) (hm : MmaSize fm) (ea ec : ElemTy) (m k nn : Nat)
    (a1 a2 b1 b2 c1 c2 : Array Lane) (ha : a1.size = a2.size) (hb : b1.size = b2.size) (hc : c1.size = c2.size) :
    ∀ (qs : List Nat) (o1 o2 : Array Lane), pat o1 = pat o2 →
      pat (qs.foldl (fun (out : Array Lane) q =>
        out ++ (fm.mma ea ec m k nn ((a1.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b1.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c1.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)).map Lane.v) o1) =
      pat (qs.foldl (fun (out : Array Lane) q =>
        out ++ (fm.mma ea ec m k nn ((a2.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b2.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c2.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)).map Lane.v) o2) := by
  intro qs
  induction qs with
  | nil => intro o1 o2 h; exact h
  | cons q qs ih =>
    intro o1 o2 h
    simp only [List.foldl_cons]
    apply ih
    have e : ∀ (x y : Array Lane), pat (x ++ y) = pat x ++ pat y := by intro x y; simp [pat]
    have hs := hm ea ec m k nn ((a1.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
      ((b1.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c1.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)
      ((a2.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
      ((b2.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c2.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)
      (by simp [Array.size_extract, ha]) (by simp [Array.size_extract, hb]) (by simp [Array.size_extract, hc])
    rw [e, e, h, pat_mapv, pat_mapv, hs]

theorem mma_rel (fm : FloatModel) (hm : MmaSize fm) (op : Op) (hop : op.short = "mmaf" ∨ op.short = "mmai")
    (a1 b1 c1 a2 b2 c2 : Val) (ha : Sim a1 a2) (hb : Sim b1 b2) (hc : Sim c1 c2) (rs1 : List Val)
    (hr : pureStep fm op [a1, b1, c1] = .ok rs1) :
    ∃ rs2, pureStep fm op [a2, b2, c2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have ta := sim_ts ha
  have tb := sim_ts hb
  have tc := sim_ts hc
  have hpa := any_poison_eq ta.2.2
  have hpb := any_poison_eq tb.2.2
  have hpc := any_poison_eq tc.2.2
  have sa := pat_size ta.2.2
  have sb := pat_size tb.2.2
  have sc := pat_size tc.2.2
  rcases hop with hop | hop <;>
  · simp only [pureStep, hop, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, List.any_cons,
      List.any_nil, Bool.or_false] at hr ⊢
    rw [← hpa, ← hpb, ← hpc, ← ta.1, ← tb.1, ← ta.2.1, ← tc.2.1]
    by_cases hp : (a1.tileD.lanes.any Lane.isPoison || (b1.tileD.lanes.any Lane.isPoison || c1.tileD.lanes.any Lane.isPoison)) = true
    · rw [if_pos hp] at hr; rw [if_pos hp]
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      exact ⟨_, rfl, lr_one (sim_tile ⟨tc.1, rfl, by rw [pat_poison, pat_poison, sc]⟩)⟩
    · rw [if_neg hp] at hr; rw [if_neg hp]
      split
      next m k _ nn h1 h2 =>
        rw [h1, h2] at hr
        simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
        refine ⟨_, rfl, lr_one (sim_tile ⟨tc.1, rfl, ?_⟩)⟩
        rw [pat_mapv, pat_mapv, hm a1.tileD.elem c1.tileD.elem m k nn (a1.tileD.lanes.map Lane.bits)
          (b1.tileD.lanes.map Lane.bits) (c1.tileD.lanes.map Lane.bits) (a2.tileD.lanes.map Lane.bits)
          (b2.tileD.lanes.map Lane.bits) (c2.tileD.lanes.map Lane.bits) (by simp [sa]) (by simp [sb]) (by simp [sc])]
      next bt m k _ _ nn h1 h2 =>
        rw [h1, h2] at hr
        simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
        exact ⟨_, rfl, lr_one (sim_tile ⟨tc.1, rfl, mma_fold_pat fm hm _ _ _ _ _ _ _ _ _ _ _ sa sb sc _ _ _ rfl⟩)⟩
      next h1 h2 =>
        exfalso
        split at hr
        · next _ _ _ _ e1 e2 => exact h1 _ _ _ _ e1 e2
        · next _ _ _ _ _ _ e1 e2 => exact h2 _ _ _ _ _ _ e1 e2
        · simp [unsup] at hr

theorem lift2_poison {f : Nat → Nat → Lane} (hf : ∀ x y, (f x y).isPoison = false) (a b : Lane) :
    (lift2 f a b).isPoison = (a.isPoison || b.isPoison) := by
  cases a <;> cases b
  · simp only [lift2]; rw [hf]; rfl
  all_goals rfl

theorem zip_pat {f g : Nat → Nat → Lane} (hf : ∀ x y, (f x y).isPoison = false) (hg : ∀ x y, (g x y).isPoison = false) :
    ∀ (l1 l2 m : List Lane), l1.map Lane.isPoison = l2.map Lane.isPoison →
      ((l1.zip m).map fun p => lift2 f p.1 p.2).map Lane.isPoison = ((l2.zip m).map fun p => lift2 g p.1 p.2).map Lane.isPoison
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | a :: as, b :: bs, c :: cs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, lift2_poison hf, lift2_poison hg, h.1, List.cons.injEq, true_and]
    exact zip_pat hf hg as bs cs h.2

theorem fpowi_rel (fm : FloatModel) (op : Op) (hop : op.short = "fpowi") (x1 x2 k : Val) (hx : Sim x1 x2)
    (rs1 : List Val) (hr : pureStep fm op [x1, k] = .ok rs1) :
    ∃ rs2, pureStep fm op [x2, k] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have tx := sim_ts hx
  simp only [pureStep, hop, asTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, pure, Except.pure,
    bind, Except.bind, Except.ok.injEq] at hr ⊢
  subst hr
  refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
  simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
  exact zip_pat (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ tx.2.2

/-! ### Part D: the static taint check and the relational execution theorem -/

/-- Related environments. -/
def ER (T : Nat → Bool) (ν1 ν2 : AEnv) : Prop := ∀ a, VR (T a) (ν1 a) (ν2 a)

/-- Related lists; positions beyond `bs` count as tainted. -/
def VRA (bs : List Bool) (xs ys : List Val) : Prop :=
  xs.length = ys.length ∧ ∀ i (h1 : i < xs.length) (h2 : i < ys.length), VR (bs.getD i true) xs[i] ys[i]

/-- Taints of atoms `res .. res+n-1` set from `bs`. -/
def tbind (T : Nat → Bool) (res n : Nat) (bs : List Bool) : Nat → Bool :=
  fun a => if res ≤ a ∧ a < res + n then bs.getD (a - res) true else T a

/-- `b ≤ b'` pointwise (positions beyond `b'` count as tainted). -/
def tle (b b' : List Bool) : Bool :=
  decide (b'.length ≤ b.length) && (List.range b.length).all fun i => !b.getD i true || b'.getD i true

theorem vr_mono {b b' : Bool} {x y : Val} (h : VR b x y) (hb : b = true → b' = true) : VR b' x y := by
  cases b <;> cases b'
  · exact h
  · simp only [VR] at h ⊢; simp only [if_true]; exact Or.inl h
  · simp at hb
  · exact h

theorem vra_mono {b b' : List Bool} {xs ys : List Val} (h : VRA b xs ys) (hle : tle b b' = true) : VRA b' xs ys := by
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq] at hle
  refine ⟨h.1, fun i h1 h2 => vr_mono (h.2 i h1 h2) fun hb => ?_⟩
  by_cases hi : i < b.length
  · have := List.all_eq_true.mp hle.2 i (List.mem_range.mpr hi)
    simp only [hb, Bool.not_true, Bool.false_or] at this; exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem er_bind {T : Nat → Bool} {ν1 ν2 : AEnv} (h : ER T ν1 ν2) {bs : List Bool} {vs1 vs2 : List Val}
    (hv : VRA bs vs1 vs2) (res n : Nat) (hn : vs1.length = n) :
    ER (tbind T res n bs) (bindN ν1 res vs1) (bindN ν2 res vs2) := by
  intro a
  rw [bindN_apply, bindN_apply]
  simp only [tbind]
  by_cases ha : res ≤ a ∧ a < res + n
  · rw [if_pos ha, if_pos (by omega), if_pos (by rw [← hv.1]; omega)]
    have h1 : a - res < vs1.length := by omega
    have h2 : a - res < vs2.length := by rw [← hv.1]; omega
    have e1 : vs1.getD (a - res) default = vs1[a - res] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    have e2 : vs2.getD (a - res) default = vs2[a - res] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [e1, e2]
    have := hv.2 _ h1 h2
    rwa [List.getD_eq_getElem?_getD] at this
  · rw [if_neg ha, if_neg (by omega), if_neg (by rw [← hv.1]; omega)]
    exact h a

theorem vra_map {T : Nat → Bool} {ν1 ν2 : AEnv} (h : ER T ν1 ν2) (as : List Nat) :
    VRA (as.map T) (as.map ν1.get) (as.map ν2.get) :=
  ⟨by simp, fun i h1 h2 => by
    have hi : i < as.length := by simpa using h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simpa [AEnv.get] using h as[i]⟩

/-- Loop-carried taints: grow `c` by the body's yields until they are below it. -/
def fixLoop (g : List Bool → Option (List Bool)) : Nat → List Bool → Option (List Bool)
  | 0, c => match g c with | some y => if tle y c then some c else none | none => none
  | k + 1, c => match g c with
    | some y => if tle y c then some c else fixLoop g k ((List.range c.length).map fun i => c.getD i true || y.getD i true)
    | none => none

theorem fixLoop_sound (g : List Bool → Option (List Bool)) : ∀ k c c', fixLoop g k c = some c' →
    ∃ y, g c' = some y ∧ tle y c' = true := by
  intro k
  induction k with
  | zero =>
    intro c c' h; simp only [fixLoop] at h
    split at h
    · rename_i y hy; split at h
      · cases h; exact ⟨y, hy, by assumption⟩
      · cases h
    · cases h
  | succ k ih =>
    intro c c' h; simp only [fixLoop] at h
    split at h
    · rename_i y hy; split at h
      · cases h; exact ⟨y, hy, by assumption⟩
      · exact ih _ _ h
    · cases h

def isLoadOp (n : String) : Bool := n == "load_ptr_tko" || n == "load_view_tko"

def seg1 : List Nat → Bool
  | 1 :: _ => true
  | _ => false

/-- The memory operations data independence covers: v1's weak loads and stores (orderings and
atomics are outside it). -/
def memWeak (s : Sig) : Bool :=
  isWeakOp s.toOp && ["load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko"].contains s.toOp.short

def memOK0 (s : Sig) (ta : List Bool) : Bool :=
  ta.all (!·) ||
  (s.toOp.short == "store_ptr_tko" && Check.seg11 (segsOf s.toOp) && ta.getD 0 true == false && (ta.drop 2).all (!·)) ||
  (s.toOp.short == "store_view_tko" && seg1 (segsOf s.toOp) && (ta.drop 1).all (!·))

/-- Memory operations accept a tainted stored value; every other operand must be untainted. -/
def memOK (s : Sig) (ta : List Bool) : Bool :=
  memWeak s && memOK0 s ta

/-- A `reduce` the theorem covers: one operand, combined by one float operation of the two region
arguments and yielded. -/
def redOK (s : Sig) (args bargs : List Nat) (body : STree) : Bool :=
  !(s.toOp.short == "scan") && s.outs.length == 1 && args.length == 1 && bargs.length == 2 && !(reduceIds s.toOp).isEmpty &&
  match body with
  | .pure s' [b0, b1] r 1 (.done .yld [r']) =>
    floatOpNames.contains s'.toOp.short && b0 == bargs.head! && b1 == bargs.head! + 1 && r' == r &&
      !(r == bargs.head! || r == bargs.head! + 1)
  | _ => false

/-- A `scan` the theorem covers: one operand, combined by one float operation of the two region arguments
and yielded (as `redOK`, for `scan`). -/
def scanOK (s : Sig) (args bargs : List Nat) (body : STree) : Bool :=
  s.toOp.short == "scan" && s.outs.length == 1 && args.length == 1 && bargs.length == 2 && !(reduceIds s.toOp).isEmpty &&
  match body with
  | .pure s' [b0, b1] r 1 (.done .yld [r']) =>
    floatOpNames.contains s'.toOp.short && b0 == bargs.head! && b1 == bargs.head! + 1 && r' == r &&
      !(r == bargs.head! || r == bargs.head! + 1)
  | _ => false

/-- A `reduce` or `scan` the theorem covers with an integer combiner: one operand, combined by one integer
operation without an overflow flag (`addi`, ...) of the two region arguments and yielded. -/
def redIntOK (s : Sig) (args bargs : List Nat) (body : STree) : Bool :=
  s.outs.length == 1 && args.length == 1 && bargs.length == 2 && !(reduceIds s.toOp).isEmpty &&
  match body with
  | .pure s' [b0, b1] r 1 (.done .yld [r']) =>
    Check.arithNames.contains s'.toOp.short && (enumV s'.toOp "overflow").getD "none" == "none" &&
      b0 == bargs.head! && b1 == bargs.head! + 1 && r' == r && !(r == bargs.head! || r == bargs.head! + 1)
  | _ => false

def tjoin (a b : List Bool) : List Bool :=
  if a.length = b.length then List.zipWith (· || ·) a b else []

/-- The static taint check. `some outs`: the taints of the values the tree finishes with. -/
def tchk : STree → (Nat → Bool) → Option (List Bool)
  | .done _ as, T => some (as.map T)
  | .bid _ res k, T => tchk k (tbind T res 3 [false, false, false])
  | .pure s args res n k, T =>
    let ta := args.map T
    if ta.all (!·) then tchk k (tbind T res n (List.replicate n false))
    else if (simOp s.toOp.short ta || simArith s.toOp ta) && n == 1 then tchk k (tbind T res 1 [true]) else none
  | .mem s args res n k, T =>
    if memOK s (args.map T) then
      tchk k (tbind T res n (if isLoadOp s.toOp.short then true :: List.replicate (n - 1) false else List.replicate n false))
    else none
  | .mov srcs res k, T => tchk k (tbind T res srcs.length (srcs.map T))
  | .ite c t e, T =>
    if T c then none else
    match tchk t T, tchk e T with
    | some a, some b => some (tjoin a b)
    | _, _ => none
  | .loop _ lb ub st init iv body res n k, T =>
    if T lb || T ub || T st then none else
    match fixLoop (fun c => tchk body (tbind T iv (init.length + 1) (false :: c))) (init.length + 1) (init.map T) with
    | some c => tchk k (tbind T res n c)
    | none => none
  | .wloop init bargs body res n k, T =>
    match fixLoop (fun c => tchk body (tbind T bargs init.length c)) (init.length + 1) (init.map T) with
    | some c => tchk k (tbind T res n c)
    | none => none
  | .red s args bargs body res k, T =>
    if redOK s args bargs body || scanOK s args bargs body || redIntOK s args bargs body then
      tchk k (tbind T res s.outs.length (List.replicate s.outs.length true)) else none

/-! #### Pure operations and loops -/

theorem vra_simL {ta : List Bool} {vs1 vs2 : List Val} (h : VRA ta vs1 vs2) : SimL vs1 vs2 := by
  obtain ⟨hl, hv⟩ := h
  induction vs1 generalizing vs2 ta with
  | nil => match vs2, hl with | [], _ => trivial
  | cons a as ih =>
    match vs2, hl with
    | b :: bs, hl =>
      refine ⟨vr_sim (hv 0 (by simp) (by simp)), ih (ta := ta.drop 1) (by simpa using hl) fun i h1 h2 => ?_⟩
      have := hv (i + 1) (by simpa using h1) (by simpa using h2)
      simp only [List.getElem_cons_succ] at this
      have e : (ta.drop 1).getD i true = ta.getD (i + 1) true := by
        simp [List.getD_eq_getElem?_getD]
      rw [e]; exact this

theorem vra_eq_at {ta : List Bool} {vs1 vs2 : List Val} (h : VRA ta vs1 vs2) {i : Nat} (hi : ta.getD i true = false)
    (h1 : i < vs1.length) : vs1[i]! = vs2[i]! := by
  have h2 : i < vs2.length := by rw [← h.1]; exact h1
  have := h.2 i h1 h2
  rw [hi] at this
  simp only [VR] at this
  rw [getElem!_pos vs1 i h1, getElem!_pos vs2 i h2]; exact this

theorem lr_vra {xs ys : List Val} (h : LR (fun _ => true) xs ys) : VRA [true] xs ys := by
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := h.2 i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  have e : [true].getD i true = true := by cases i <;> simp
  rw [e]; exact this

theorem zip_pat2 {f g : Nat → Nat → Lane} (hf : ∀ x y, (f x y).isPoison = false) (hg : ∀ x y, (g x y).isPoison = false) :
    ∀ (l1 l2 m1 m2 : List Lane), l1.map Lane.isPoison = l2.map Lane.isPoison → m1.map Lane.isPoison = m2.map Lane.isPoison →
      ((l1.zip m1).map fun p => lift2 f p.1 p.2).map Lane.isPoison = ((l2.zip m2).map fun p => lift2 g p.1 p.2).map Lane.isPoison
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], _, _, h, _ => by simp at h
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp at h
  | a :: as, b :: bs, c :: cs, d :: ds, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    simp only [List.zip_cons_cons, List.map_cons, lift2_poison hf, lift2_poison hg, h1.1, h2.1, List.cons.injEq, true_and]
    exact zip_pat2 hf hg as bs cs ds h1.2 h2.2

theorem arith_rel (fm : FloatModel) (op : Op) (h : Check.arithNames.contains op.short = true)
    (hf : (enumV op "overflow").getD "none" = "none") (x1 y1 x2 y2 : Val) (hx : Sim x1 x2) (hy : Sim y1 y2)
    (rs1 : List Val) (hr : pureStep fm op [x1, y1] = .ok rs1) :
    ∃ rs2, pureStep fm op [x2, y2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have tx := sim_ts hx
  have ty := sim_ts hy
  have key : ∀ nm, op.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
      ∃ rs2, pureStep fm op [x2, y2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
    intro nm hn hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [pureStep, hn, asTile, hf, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, strict_none,
        Bool.false_eq_true, ite_false, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr ⊢
      subst hr
      refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
      simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
      rw [← tx.2.1]
      exact zip_pat2 (fun x y => by obtain ⟨z, hz, -⟩ := intBin_fit _ _ x y; rw [hz]; rfl)
        (fun x y => by obtain ⟨z, hz, -⟩ := intBin_fit _ _ x y; rw [hz]; rfl) _ _ _ _ tx.2.2 ty.2.2
  simp only [Check.arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h | h <;> exact key _ h (by simp)

/-- `mini`/`maxi`, `cmpi` and `cmpf`: every result lane is a value lane where both operand lanes are values. -/
theorem lane2_rel (fm : FloatModel) (op : Op) (h : ["mini", "maxi", "cmpi", "cmpf"].contains op.short = true)
    (x1 y1 x2 y2 : Val) (hx : Sim x1 x2) (hy : Sim y1 y2)
    (rs1 : List Val) (hr : pureStep fm op [x1, y1] = .ok rs1) :
    ∃ rs2, pureStep fm op [x2, y2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have tx := sim_ts hx
  have ty := sim_ts hy
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h <;>
    simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ,
      pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr ⊢ <;>
    subst hr
  · refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
    simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
    exact zip_pat2 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ tx.2.2 ty.2.2
  · refine ⟨_, rfl, lr_one (sim_tile ⟨tx.1, tx.2.1, ?_⟩)⟩
    simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
    exact zip_pat2 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ tx.2.2 ty.2.2
  · refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
    simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
    exact zip_pat2 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ tx.2.2 ty.2.2
  · refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
    simp only [pat, zipLanes, Array.toList_map, Array.toList_zip]
    exact zip_pat2 (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ tx.2.2 ty.2.2

/-- `exti`, and `trunci` without an overflow flag: lane maps that keep exactly the poison lanes. -/
theorem lane1_rel (fm : FloatModel) (op : Op)
    (h : op.short = "exti" ∨ (op.short = "trunci" ∧ (enumV op "overflow").getD "none" = "none"))
    (a1 a2 : Val) (ha : Sim a1 a2) (rs1 : List Val) (hr : pureStep fm op [a1] = .ok rs1) :
    ∃ rs2, pureStep fm op [a2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have ta := sim_ts ha
  rcases h with h | ⟨h, hf⟩
  · simp only [pureStep, h, asTile, tyTile, pure_bind, List.getElem!_cons_zero, pure, Except.pure, bind,
      Except.bind, Except.ok.injEq] at hr ⊢
    subst hr
    refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
    rw [pat_map (fun l => by cases l <;> rfl), pat_map (fun l => by cases l <;> rfl)]; exact ta.2.2
  · simp only [pureStep, h, hf, asTile, tyTile, pure_bind, List.getElem!_cons_zero, strict_none,
      Bool.false_eq_true, ite_false, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr ⊢
    subst hr
    refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
    rw [pat_map (fun l => by cases l <;> simp [truncLane, Lane.isPoison]),
      pat_map (fun l => by cases l <;> simp [truncLane, Lane.isPoison])]; exact ta.2.2

/-- A pure operation with tainted operands that `simOp` allows. -/
theorem extract_rel (fm : FloatModel) (op : Op) (hop : op.short = "extract") (s1 s2 : Val) (r : List Val)
    (hs : Sim s1 s2) (rs1 : List Val) (hr : pureStep fm op (s1 :: r) = .ok rs1) :
    ∃ rs2, pureStep fm op (s2 :: r) = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have ta := sim_ts hs
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero,
    pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr ⊢
  subst hr
  refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
  simp only [mkTile]
  apply pat_range_map
  intro i
  rw [ta.1]
  split
  · rfl
  · exact pat_get ta.2.2 _

theorem cat_rel (fm : FloatModel) (op : Op) (hop : op.short = "cat") (x1 y1 x2 y2 : Val)
    (hx : Sim x1 x2) (hy : Sim y1 y2) (rs1 : List Val) (hr : pureStep fm op [x1, y1] = .ok rs1) :
    ∃ rs2, pureStep fm op [x2, y2] = .ok rs2 ∧ LR (fun _ => true) rs1 rs2 := by
  have tx := sim_ts hx
  have ty := sim_ts hy
  simp only [pureStep, hop, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ,
    pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hr ⊢
  subst hr
  refine ⟨_, rfl, lr_one (sim_tile ⟨rfl, rfl, ?_⟩)⟩
  simp only [mkTile]
  apply pat_range_map
  intro i
  rw [tx.1, ty.1]
  split
  · exact pat_get tx.2.2 _
  · exact pat_get ty.2.2 _

theorem vra_tail_eq {ta : List Bool} {v1 v2 : Val} {r1 r2 : List Val} (h : VRA ta (v1 :: r1) (v2 :: r2))
    (hlen : ta.length = r1.length + 1) (ht : (ta.drop 1).all (· == false) = true) : r1 = r2 := by
  have hl : r1.length = r2.length := by have := h.1; simpa using this
  apply List.ext_getElem hl
  intro i h1 h2
  have hv := h.2 (i + 1) (by simp; omega) (by simp; omega)
  have hti : ta.getD (i + 1) true = false := by
    have hi : i + 1 < ta.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hm : ta[i + 1] ∈ ta.drop 1 := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
    have := List.all_eq_true.mp ht _ hm
    simpa using this
  rw [hti] at hv
  simpa [VR] using hv

theorem pureStep_rel (fm : FloatModel) (hm : MmaSize fm) (op : Op) (ta : List Bool) (vs1 vs2 : List Val)
    (hv : VRA ta vs1 vs2) (hlen : ta.length = vs1.length) (hop0 : (simOp op.short ta || simArith op ta) = true) (rs1 : List Val)
    (hr : pureStep fm op vs1 = .ok rs1) : ∃ rs2, pureStep fm op vs2 = .ok rs2 ∧ VRA [true] rs1 rs2 := by
  have hs := vra_simL hv
  have hl2 : vs2.length = vs1.length := hv.1.symm
  rcases Bool.or_eq_true_iff.mp hop0 with hop | hsa
  rotate_left
  · simp only [simArith] at hsa
    rcases Bool.or_eq_true_iff.mp hsa with hsa | hsl
    rotate_left
    · simp only [simLane, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsl
      rcases hsl with (⟨h4, h2⟩ | ⟨he, h1⟩) | ⟨⟨ht, hf⟩, h1⟩
      · obtain ⟨x1, y1, rfl⟩ := len2 (hlen ▸ h2)
        obtain ⟨x2, y2, rfl⟩ := len2 (hl2.trans (hlen ▸ h2))
        obtain ⟨rs2, e2, h⟩ := lane2_rel fm op h4 x1 y1 x2 y2 hs.1 hs.2.1 rs1 hr
        exact ⟨rs2, e2, lr_vra h⟩
      · obtain ⟨a1, rfl⟩ := len1 (hlen ▸ h1)
        obtain ⟨a2, rfl⟩ := len1 (hl2.trans (hlen ▸ h1))
        obtain ⟨rs2, e2, h⟩ := lane1_rel fm op (Or.inl he) a1 a2 hs.1 rs1 hr
        exact ⟨rs2, e2, lr_vra h⟩
      · obtain ⟨a1, rfl⟩ := len1 (hlen ▸ h1)
        obtain ⟨a2, rfl⟩ := len1 (hl2.trans (hlen ▸ h1))
        obtain ⟨rs2, e2, h⟩ := lane1_rel fm op (Or.inr ⟨ht, hf⟩) a1 a2 hs.1 rs1 hr
        exact ⟨rs2, e2, lr_vra h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hsa
    obtain ⟨⟨ha, hf⟩, h2⟩ := hsa
    obtain ⟨x1, y1, rfl⟩ := len2 (hlen ▸ h2)
    obtain ⟨x2, y2, rfl⟩ := len2 (hl2.trans (hlen ▸ h2))
    obtain ⟨rs2, e2, h⟩ := arith_rel fm op ha hf x1 y1 x2 y2 hs.1 hs.2.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩
  rcases Bool.or_eq_true_iff.mp (show (simCat op.short ta || (simOp0 op.short ta || simExtract op.short ta)) = true from hop) with hcat | hop
  · simp only [simCat, Bool.and_eq_true, beq_iff_eq] at hcat
    obtain ⟨hc, h2⟩ := hcat
    obtain ⟨x1, y1, rfl⟩ := len2 (hlen ▸ h2)
    obtain ⟨x2, y2, rfl⟩ := len2 (hl2.trans (hlen ▸ h2))
    obtain ⟨rs2, e2, h⟩ := cat_rel fm op hc x1 y1 x2 y2 hs.1 hs.2.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩
  rcases Bool.or_eq_true_iff.mp hop with hop | hex
  rotate_left
  · simp only [simExtract, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hex
    obtain ⟨⟨hex, hne⟩, htl⟩ := hex
    match vs1, vs2, hv, hs with
    | s1 :: r1, s2 :: r2, hv, hs =>
      have e := vra_tail_eq hv (by simpa using hlen) htl
      subst e
      obtain ⟨rs2, e2, h⟩ := extract_rel fm op hex s1 s2 r1 hs.1 rs1 hr
      exact ⟨rs2, e2, lr_vra h⟩
    | [], _, _, _ => simp at hlen; subst hlen; simp at hne
  simp only [simOp0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
  rcases hop with (((hf | ⟨hu, h1⟩) | ⟨⟨hsel, h3⟩, hc⟩) | ⟨⟨hfp, h2⟩, hk⟩) | ⟨hmm, h3⟩
  · rw [pureStep_float fm op vs1 hf] at hr
    cases hr
    exact ⟨_, pureStep_float fm op vs2 hf, lr_vra (lr_one (sim_tile (floatLanes_ts fm _ (simL_tsl hs))))⟩
  · obtain ⟨a1, rfl⟩ := len1 (hlen ▸ h1)
    obtain ⟨a2, rfl⟩ := len1 (hl2.trans (hlen ▸ h1))
    obtain ⟨rs2, e2, h⟩ := unary_rel fm op hu a1 a2 hs.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩
  · obtain ⟨c1, x1, y1, rfl⟩ := len3 (hlen ▸ h3)
    obtain ⟨c2, x2, y2, rfl⟩ := len3 (hl2.trans (hlen ▸ h3))
    have hc' : c1 = c2 := by
      have := vra_eq_at hv (i := 0) (by cases ta with | nil => simp at h3 | cons t ts => simpa using hc) (by simp)
      simpa using this
    subst hc'
    obtain ⟨rs2, e2, h⟩ := select_rel fm op hsel c1 x1 y1 x2 y2 hs.2.1 hs.2.2.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩
  · obtain ⟨x1, k1, rfl⟩ := len2 (hlen ▸ h2)
    obtain ⟨x2, k2, rfl⟩ := len2 (hl2.trans (hlen ▸ h2))
    have hk' : k1 = k2 := by
      obtain ⟨t0, t1, rfl⟩ := len2 h2
      have := vra_eq_at hv (i := 1) (by simpa using hk) (by simp)
      simpa using this
    subst hk'
    obtain ⟨rs2, e2, h⟩ := fpowi_rel fm op hfp x1 x2 k1 hs.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩
  · obtain ⟨a1, b1, c1, rfl⟩ := len3 (hlen ▸ h3)
    obtain ⟨a2, b2, c2, rfl⟩ := len3 (hl2.trans (hlen ▸ h3))
    obtain ⟨rs2, e2, h⟩ := mma_rel fm hm op hmm a1 b1 c1 a2 b2 c2 hs.1 hs.2.1 hs.2.2.1 rs1 hr
    exact ⟨rs2, e2, lr_vra h⟩

/-- Related `exec` results: same control, related values. -/
def OR (outs : List Bool) (r1 r2 : SCtrl × List Val) : Prop := r1.1 = r2.1 ∧ VRA outs r1.2 r2.2

theorem vra_refl (bs : List Bool) (xs : List Val) : VRA bs xs xs :=
  ⟨rfl, fun i _ _ => by cases bs.getD i true <;> simp [VR, Sim]⟩

theorem tle_refl (b : List Bool) : tle b b = true := by
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨Nat.le_refl _, fun i _ => ?_⟩
  generalize b.getD i true = x; cases x <;> rfl

theorem tle_trans {a b c : List Bool} (h1 : tle a b = true) (h2 : tle b c = true) : tle a c = true := by
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at *
  refine ⟨by omega, fun i hi => ?_⟩
  have e1 := h1.2 i hi
  by_cases hb : i < b.length
  · have e2 := h2.2 i hb
    revert e1 e2
    generalize a.getD i true = x; generalize b.getD i true = y; generalize c.getD i true = z
    cases x <;> cases y <;> cases z <;> simp
  · have : c.getD i true = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this]; simp

theorem tle_or (c y : List Bool) : tle c ((List.range c.length).map fun i => c.getD i true || y.getD i true) = true := by
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_map,
    List.length_range]
  refine ⟨Nat.le_refl _, fun i hi => ?_⟩
  have e : ((List.range c.length).map fun i => c.getD i true || y.getD i true).getD i true =
      (c.getD i true || y.getD i true) := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [e]
  generalize c.getD i true = x; generalize y.getD i true = z
  cases x <;> cases z <;> rfl

theorem fixLoop_ge (g : List Bool → Option (List Bool)) : ∀ k c c', fixLoop g k c = some c' → tle c c' = true := by
  intro k
  induction k with
  | zero =>
    intro c c' h; simp only [fixLoop] at h
    split at h
    · split at h
      · cases h; exact tle_refl _
      · cases h
    · cases h
  | succ k ih =>
    intro c c' h; simp only [fixLoop] at h
    split at h
    · split at h
      · cases h; exact tle_refl _
      · exact tle_trans (tle_or _ _) (ih _ _ h)
    · cases h

theorem or_mono {a b : List Bool} {r1 r2 : SCtrl × List Val} (h : OR a r1 r2) (hle : tle a b = true) : OR b r1 r2 :=
  ⟨h.1, vra_mono h.2 hle⟩

theorem loopIter_rel (b1 b2 : Int → List Val → M (SCtrl × List Val)) (c : List Bool) (stp hi maxv : Int)
    (hb : ∀ iv cs1 cs2, VRA c cs1 cs2 → RelM o1 o2 (OR c) (b1 iv cs1) (b2 iv cs2)) :
    ∀ n iv cs1 cs2, VRA c cs1 cs2 →
      RelM o1 o2 (VRA c) (loopIter b1 stp hi maxv n iv cs1) (loopIter b2 stp hi maxv n iv cs2) := by
  intro n
  induction n with
  | zero => intro iv cs1 cs2 h; exact relM_pure h
  | succ n ih =>
    intro iv cs1 cs2 h
    simp only [loopIter]
    split
    · exact relM_pure h
    · refine relM_tick (relM_bind (hb iv cs1 cs2 h) fun r1 r2 hr => ?_)
      obtain ⟨c1, vs1⟩ := r1
      obtain ⟨c2, vs2⟩ := r2
      obtain ⟨hc, hv⟩ := hr
      simp only at hc hv
      subst hc
      cases c1 with
      | cont =>
        simp only
        split
        · exact relM_bind (R := fun _ _ : Unit => True) relM_ub fun _ _ _ => ih _ _ _ hv
        · first
          | exact ih _ _ _ hv
          | exact relM_bind (relM_pure (R := fun _ _ : Unit => True) (a := ()) (b := ()) trivial) fun _ _ _ => ih _ _ _ hv
      | _ => exact relM_ub

def ORel (c : List Bool) : Option (List Val) → Option (List Val) → Prop
  | none, none => True
  | some a, some b => VRA c a b
  | _, _ => False

theorem relM_unsup {R : α → β → Prop} {m : String} {t2 : Eff β} :
    RelM o1 o2 R (liftM (unsup m : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1
  rw [handle_lift] at h1; simp [unsup] at h1

theorem loopWhile_rel (b1 b2 : List Val → M (SCtrl × List Val)) (c : List Bool)
    (hb : ∀ cs1 cs2, VRA c cs1 cs2 → RelM o1 o2 (OR c) (b1 cs1) (b2 cs2)) :
    ∀ n cs1 cs2, VRA c cs1 cs2 → RelM o1 o2 (ORel c) (loopWhile b1 n cs1) (loopWhile b2 n cs2) := by
  intro n
  induction n with
  | zero => intro cs1 cs2 _ s1 s2 _ a1 s1' h1; simp [loopWhile, handle] at h1
  | succ n ih =>
    intro cs1 cs2 h
    simp only [loopWhile]
    refine relM_tick (relM_bind (hb cs1 cs2 h) fun r1 r2 hr => ?_)
    obtain ⟨c1, vs1⟩ := r1
    obtain ⟨c2, vs2⟩ := r2
    obtain ⟨hc, hv⟩ := hr
    simp only at hc hv
    subst hc
    cases c1 with
    | cont => exact ih _ _ hv
    | brk => exact relM_pure hv
    | ret => exact relM_pure trivial
    | _ => exact relM_ub

/-! #### `reduce` with a float combiner -/

/-- One combination step of a single-operand float reduction. -/
def redStep (fm : FloatModel) (n : String) (acc : Val) (e : List Val) : Val :=
  .tile (floatLanes fm n [acc.tileD, (e[0]!).tileD])

/-- The combiner `exec` builds for a `reduce` that `redOK` accepts. -/
theorem comb_red (fm : FloatModel) (cx : Ctx) (s' : Sig) (bh r : Nat) (hf : floatOpNames.contains s'.toOp.short = true)
    (hr : ¬(r = bh ∨ r = bh + 1)) (ν : AEnv) (acc x : Val) :
    exec fm cx (.pure s' [bh, bh + 1] r 1 (.done .yld [r])) (bindN ν bh [acc, x]) =
      .ret (.yld, [.tile (floatLanes fm (floatKey s'.toOp) [acc.tileD, x.tileD])]) := by
  have g0 : (bindN ν bh [acc, x]).get bh = acc := by simp [AEnv.get, bindN, AEnv.set]
  have g1 : (bindN ν bh [acc, x]).get (bh + 1) = x := by simp [AEnv.get, bindN, AEnv.set]
  have hps := pureStep_float fm s'.toOp [acc, x] hf
  simp only [exec, List.map_cons, List.map_nil, g0, g1, hps, List.length_cons, List.length_nil]
  simp [bindN, AEnv.set, AEnv.get]
  rfl

/-- With singleton element lists, the fold is a pure computation. -/
theorem combFold_red (comb : List Val → M (SCtrl × List Val)) (fm : FloatModel) (n : String)
    (hc : ∀ acc x, comb [acc, x] = .ret (.yld, [redStep fm n acc [x]])) :
    ∀ (es : List (List Val)) (acc : Val), (∀ e ∈ es, e.length = 1) →
      combFold comb es [acc] = .ret [es.foldl (redStep fm n) acc] := by
  intro es
  induction es with
  | nil => intro acc _; rfl
  | cons e es ih =>
    intro acc he
    match e, he e (List.mem_cons_self) with
    | [x], _ =>
      simp only [combFold, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append]
      rw [hc]
      exact ih _ fun e' h' => he e' (List.mem_cons_of_mem _ h')

theorem redStep_one (fm : FloatModel) (n : String) (acc : Tile) (h : acc.lanes.size = 1) (e : List Val) :
    ∃ t, redStep fm n (.tile acc) e = .tile t ∧ t.shape = acc.shape ∧ t.elem = acc.elem ∧ t.lanes.size = 1 ∧
      t.lanes[0]!.isPoison = (acc.lanes[0]!.isPoison || (e[0]!).tileD.lanes[0]!.isPoison) := by
  refine ⟨_, rfl, rfl, rfl, by simp [floatLanes, tileD_tile, h], ?_⟩
  simp only [floatLanes, tileD_tile, List.getElem!_cons_zero]
  rw [getElem!_pos _ 0 (by simp [h])]
  simp only [Array.getElem_map, Array.getElem_range, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false]
  split <;> rename_i hh <;> simp_all [Lane.isPoison]

/-- A one-lane accumulator stays one lane; it is poison exactly when some combined lane was. -/
theorem foldl_redStep (fm : FloatModel) (n : String) : ∀ (es : List (List Val)) (acc : Tile), acc.lanes.size = 1 →
    ∃ t, es.foldl (redStep fm n) (.tile acc) = .tile t ∧ t.shape = acc.shape ∧ t.elem = acc.elem ∧ t.lanes.size = 1 ∧
      t.lanes[0]!.isPoison = (acc.lanes[0]!.isPoison || es.any fun e => (e[0]!).tileD.lanes[0]!.isPoison) := by
  intro es
  induction es with
  | nil => intro acc h; exact ⟨acc, rfl, rfl, rfl, h, by simp⟩
  | cons e es ih =>
    intro acc h
    simp only [List.foldl_cons]
    obtain ⟨t1, e1, s1, l1, z1, p1⟩ := redStep_one fm n acc h e
    rw [e1]
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := ih t1 z1
    refine ⟨t, h1, by rw [h2, s1], by rw [h3, l1], h4, ?_⟩
    rw [h5, p1, List.any_cons, Bool.or_assoc]

theorem mapE_ret {f : α → M β} {g : α → β} : ∀ l : List α, (∀ x ∈ l, f x = .ret (g x)) → mapE f l = .ret (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [mapE]
    rw [h x List.mem_cons_self, mapE_ret xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem relM_order_bind {R : α → β → Prop} {n : Nat} {f1 : List Nat → Eff α} {f2 : List Nat → Eff β}
    (h : ∀ l1 l2, l1.Perm (List.range n) → l2.Perm (List.range n) → RelM o1 o2 R (f1 l1) (f2 l2)) :
    RelM o1 o2 R ((Eff.order n Eff.ret : Eff (List Nat)) >>= f1) ((Eff.order n Eff.ret : Eff (List Nat)) >>= f2) :=
  relM_order (k1 := fun l => f1 l) (k2 := fun l => f2 l) h

theorem fold_lane (fm : FloatModel) (n : String) (e : ElemTy) (bits : Nat) (es : List (List Val)) :
    (laneOf [es.foldl (redStep fm n) (scalarTile e bits)][0]?).isPoison =
      es.any fun x => (x[0]!).tileD.lanes[0]!.isPoison := by
  obtain ⟨t, h1, -, -, -, h5⟩ := foldl_redStep fm n es ⟨[], e, #[.v bits]⟩ rfl
  simp only [scalarTile] at *
  rw [h1]
  simp only [List.getElem?_cons_zero, laneOf, h5]
  simp [Lane.isPoison]

theorem reduceRun_rel (fm : FloatModel) (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStep fm n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStep fm n acc [x]])) :
    RelM o1 o2 (VRA [true]) (reduceRun op [v1] comb1) (reduceRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relM_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb1 fm n hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_red comb2 fm n hc2 _ _ (hlen _ _))]
  refine relM_pure ⟨rfl, fun i h1 h2 => ?_⟩
  match i, h1 with
  | 0, _ =>
    simp only [List.getD_cons_zero, VR, if_true, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getElem_cons_zero, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, fold_lane, List.any_map]
    rw [p1.trans p2.symm |>.any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

theorem scanRun_rel (fm : FloatModel) (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStep fm n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStep fm n acc [x]])) :
    RelM o1 o2 (VRA [true]) (scanRun op [v1] comb1) (scanRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold scanRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relM_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb1 fm n hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_red comb2 fm n hc2 _ _ (hlen _ _))]
  refine relM_pure ⟨rfl, fun i h1 h2 => ?_⟩
  match i, h1 with
  | 0, _ =>
    simp only [List.getD_cons_zero, VR, if_true, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getElem_cons_zero, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, fold_lane, List.any_map]
    rw [((p1.trans p2.symm).filter _).any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

/-! #### `reduce` and `scan` with an unflagged integer combiner -/

/-- One combination step of a single-operand integer reduction (`addi`, ... without an overflow flag). -/
def redStepI (n : String) (acc : Val) (e : List Val) : Val :=
  .tile { acc.tileD with lanes := zipLanes acc.tileD (e[0]!).tileD (lift2 (intBin n "none" acc.tileD.elem.width)) }

theorem comb_redI (fm : FloatModel) (cx : Ctx) (s' : Sig) (bh r : Nat) (ha : Check.arithNames.contains s'.toOp.short = true)
    (hf : (enumV s'.toOp "overflow").getD "none" = "none") (hr : ¬(r = bh ∨ r = bh + 1)) (ν : AEnv) (acc x : Val) :
    exec fm cx (.pure s' [bh, bh + 1] r 1 (.done .yld [r])) (bindN ν bh [acc, x]) =
      .ret (.yld, [redStepI s'.toOp.short acc [x]]) := by
  have g0 : (bindN ν bh [acc, x]).get bh = acc := by simp [AEnv.get, bindN, AEnv.set]
  have g1 : (bindN ν bh [acc, x]).get (bh + 1) = x := by simp [AEnv.get, bindN, AEnv.set]
  have hps : pureStep fm s'.toOp [acc, x] = .ok [redStepI s'.toOp.short acc [x]] := by
    simp only [Check.arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ha
    rcases ha with h | h | h | h | h | h <;>
    · simp only [pureStep, h, asTile, hf, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, strict_none,
        Bool.false_eq_true, ite_false, ↓reduceIte, pure, Except.pure, bind, Except.bind, redStepI]
  simp only [exec, List.map_cons, List.map_nil, g0, g1, hps, List.length_cons, List.length_nil]
  simp [bindN, AEnv.set, AEnv.get]
  rfl

/-- With singleton element lists, the fold is a pure computation (any step function). -/
theorem combFold_st (comb : List Val → M (SCtrl × List Val)) (st : Val → List Val → Val)
    (hc : ∀ acc x, comb [acc, x] = .ret (.yld, [st acc [x]])) :
    ∀ (es : List (List Val)) (acc : Val), (∀ e ∈ es, e.length = 1) →
      combFold comb es [acc] = .ret [es.foldl st acc] := by
  intro es
  induction es with
  | nil => intro acc _; rfl
  | cons e es ih =>
    intro acc he
    match e, he e (List.mem_cons_self) with
    | [x], _ =>
      simp only [combFold, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append]
      rw [hc]
      exact ih _ fun e' h' => he e' (List.mem_cons_of_mem _ h')

theorem redStepI_one (n : String) (acc : Tile) (h : acc.lanes.size = 1) (e : List Val)
    (he : (e[0]!).tileD.lanes.size = 1) :
    ∃ t, redStepI n (.tile acc) e = .tile t ∧ t.shape = acc.shape ∧ t.elem = acc.elem ∧ t.lanes.size = 1 ∧
      t.lanes[0]!.isPoison = (acc.lanes[0]!.isPoison || (e[0]!).tileD.lanes[0]!.isPoison) := by
  refine ⟨_, rfl, rfl, rfl, by simp only [zipLanes, tileD_tile, Array.size_map, Array.size_zip, h, he, Nat.min_self], ?_⟩
  simp only [zipLanes, tileD_tile]
  generalize hB : (e[0]!).tileD = B at he ⊢
  rw [getElem!_pos _ 0 (by simp only [Array.size_map, Array.size_zip, h, he, Nat.min_self]; exact Nat.one_pos),
    getElem!_pos acc.lanes 0 (by simp [h]), getElem!_pos B.lanes 0 (by rw [he]; exact Nat.one_pos)]
  simp only [Array.getElem_map, Array.getElem_zip]
  generalize acc.lanes[0] = a
  generalize B.lanes[0] = b
  cases a with
  | poison => cases b <;> rfl
  | v x =>
    cases b with
    | poison => rfl
    | v y =>
      obtain ⟨z, hz, -⟩ := intBin_fit n acc.elem.width x y
      simp [lift2, hz, Lane.isPoison]

theorem foldl_redStepI (n : String) : ∀ (es : List (List Val)) (acc : Tile), acc.lanes.size = 1 →
    (∀ e ∈ es, (e[0]!).tileD.lanes.size = 1) →
    ∃ t, es.foldl (redStepI n) (.tile acc) = .tile t ∧ t.shape = acc.shape ∧ t.elem = acc.elem ∧ t.lanes.size = 1 ∧
      t.lanes[0]!.isPoison = (acc.lanes[0]!.isPoison || es.any fun e => (e[0]!).tileD.lanes[0]!.isPoison) := by
  intro es
  induction es with
  | nil => intro acc h _; exact ⟨acc, rfl, rfl, rfl, h, by simp⟩
  | cons e es ih =>
    intro acc h hes
    simp only [List.foldl_cons]
    obtain ⟨t1, e1, s1, l1, z1, p1⟩ := redStepI_one n acc h e (hes e List.mem_cons_self)
    rw [e1]
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := ih t1 z1 (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
    refine ⟨t, h1, by rw [h2, s1], by rw [h3, l1], h4, ?_⟩
    rw [h5, p1, List.any_cons, Bool.or_assoc]

theorem fold_laneI (n : String) (e : ElemTy) (bits : Nat) (es : List (List Val))
    (hes : ∀ x ∈ es, (x[0]!).tileD.lanes.size = 1) :
    (laneOf [es.foldl (redStepI n) (scalarTile e bits)][0]?).isPoison =
      es.any fun x => (x[0]!).tileD.lanes[0]!.isPoison := by
  obtain ⟨t, h1, -, -, -, h5⟩ := foldl_redStepI n es ⟨[], e, #[.v bits]⟩ rfl hes
  simp only [scalarTile] at *
  rw [h1]
  simp only [List.getElem?_cons_zero, laneOf, h5]
  simp [Lane.isPoison]

theorem one_lane (g : Nat → Lane) (el : ElemTy) (l : List Nat) :
    ∀ x ∈ l.map (fun k => [Val.tile { shape := [], elem := el, lanes := #[g k] }]), (x[0]!).tileD.lanes.size = 1 := by
  intro x hx; simp at hx; obtain ⟨_, _, rfl⟩ := hx; rfl

theorem reduceRun_relI (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStepI n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStepI n acc [x]])) :
    RelM o1 o2 (VRA [true]) (reduceRun op [v1] comb1) (reduceRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relM_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_st comb1 (redStepI n) hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_st comb2 (redStepI n) hc2 _ _ (hlen _ _))]
  refine relM_pure ⟨rfl, fun i h1 h2 => ?_⟩
  match i, h1 with
  | 0, _ =>
    simp only [List.getD_cons_zero, VR, if_true, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getElem_cons_zero, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp (disch := exact one_lane _ _ _) only [Function.comp, fold_laneI, List.any_map]
    rw [p1.trans p2.symm |>.any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

theorem scanRun_relI (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStepI n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStepI n acc [x]])) :
    RelM o1 o2 (VRA [true]) (scanRun op [v1] comb1) (scanRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold scanRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relM_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_st comb1 (redStepI n) hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_st comb2 (redStepI n) hc2 _ _ (hlen _ _))]
  refine relM_pure ⟨rfl, fun i h1 h2 => ?_⟩
  match i, h1 with
  | 0, _ =>
    simp only [List.getD_cons_zero, VR, if_true, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getElem_cons_zero, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp (disch := exact one_lane _ _ _) only [Function.comp, fold_laneI, List.any_map]
    rw [((p1.trans p2.symm).filter _).any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

theorem redRun_relI (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStepI n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStepI n acc [x]])) :
    RelM o1 o2 (VRA [true]) (redRun op [v1] comb1) (redRun op [v2] comb2) := by
  unfold redRun
  split
  · exact scanRun_relI op n hid v1 v2 hv comb1 comb2 hc1 hc2
  · exact reduceRun_relI op n hid v1 v2 hv comb1 comb2 hc1 hc2

/-! #### Memory operations -/

theorem splitSegs_1 {α} (r : List Nat) (a : α) (tl : List α) :
    splitSegs (1 :: r) (a :: tl) = [a] :: splitSegs r tl := by
  unfold splitSegs
  simp only [List.foldl_cons]
  rw [splitSegs_foldl]
  simp

theorem vra_eq {ta : List Bool} {vs1 vs2 : List Val} (h : VRA ta vs1 vs2)
    (hf : ∀ i, i < vs1.length → ta.getD i true = false) : vs1 = vs2 := by
  apply List.ext_getElem h.1
  intro i h1 h2
  have := h.2 i h1 h2
  rw [hf i h1] at this
  exact this

theorem lr_vra_gen {T : Nat → Bool} {bs : List Bool} {xs ys : List Val} (h : LR T xs ys)
    (hb : ∀ i, T i = true → bs.getD i true = true) : VRA bs xs ys := by
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  have := h.2 i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact vr_mono this (hb i)

def memOutT (s : Sig) (n : Nat) : List Bool :=
  if isLoadOp s.toOp.short then true :: List.replicate (n - 1) false else List.replicate n false

theorem memStep_rel_eq (fm : FloatModel) (s : Sig) (hw : memWeak s = true) (vs : List Val) (n : Nat) :
    RelM o1 o2 (VRA (memOutT s n)) (memStep fm s.toOp vs) (memStep fm s.toOp vs) := by
  have hl : ∀ i, (i == 0) = true → (true :: List.replicate (n - 1) false).getD i true = true := by
    intro i hi; simp at hi; subst hi; rfl
  simp only [memWeak, Bool.and_eq_true] at hw
  obtain ⟨hwk, hnm⟩ := hw
  unfold memStep
  dsimp only
  simp only [hwk, if_true]
  split
  · rename_i h
    have : isLoadOp s.toOp.short = true := by simp [isLoadOp, h]
    simp only [memOutT, this, if_true]
    exact relM_mono (loadPtrStep_rel _ _ _ _ _) fun a b hab => lr_vra_gen hab hl
  · exact relM_mono (storeStep_rel _ _ _ _ _ rfl) fun a b hab => by subst hab; exact vra_refl _ _
  · rename_i h
    have : isLoadOp s.toOp.short = true := by simp [isLoadOp, h]
    simp only [memOutT, this, if_true]
    exact relM_mono (loadViewStep_rel _ _ _ _ _) fun a b hab => lr_vra_gen hab hl
  · exact relM_mono (storeViewStep_rel _ _ _ _ _ _ rfl) fun a b hab => by subst hab; exact vra_refl _ _
  · rename_i h; rw [h] at hnm; simp at hnm
  · rename_i h; rw [h] at hnm; simp at hnm
  · rename_i h; rw [h] at hnm; simp at hnm
  · exact relM_unsup

theorem seg11_eq {l : List Nat} (h : Check.seg11 l = true) : ∃ r, l = 1 :: 1 :: r := by
  match l, h with
  | 1 :: 1 :: r, _ => exact ⟨r, rfl⟩

theorem seg1_eq {l : List Nat} (h : seg1 l = true) : ∃ r, l = 1 :: r := by
  match l, h with
  | 1 :: r, _ => exact ⟨r, rfl⟩

theorem vra_drop {ta : List Bool} {xs ys : List Val} (h : VRA ta xs ys) (k : Nat) :
    VRA (ta.drop k) (xs.drop k) (ys.drop k) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have := h.2 (k + i) (by simp at h1; omega) (by simp at h2; omega)
  simp only [List.getElem_drop]
  have e : (ta.drop k).getD i true = ta.getD (k + i) true := by simp [List.getD_eq_getElem?_getD]
  rw [e]; exact this

theorem drop_false {ta : List Bool} {k : Nat} (h : ∀ x ∈ ta.drop k, x = false) (vs : List Val)
    (hlen : ta.length = vs.length) : ∀ i, i < (vs.drop k).length → (ta.drop k).getD i true = false := by
  intro i hi
  have hi' : i < (ta.drop k).length := by simp at hi ⊢; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  exact h _ (List.getElem_mem hi')

theorem memStep_rel (fm : FloatModel) (s : Sig) (ta : List Bool) (vs1 vs2 : List Val) (hv : VRA ta vs1 vs2)
    (hlen : ta.length = vs1.length) (hok : memOK s ta = true) (n : Nat) :
    RelM o1 o2 (VRA (memOutT s n)) (memStep fm s.toOp vs1) (memStep fm s.toOp vs2) := by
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
    subst e; exact memStep_rel_eq fm s hw vs1 n
  · obtain ⟨r, hr⟩ := seg11_eq hsg
    match vs1, vs2, hv, hlen with
    | [], [], hv, _ => exact memStep_rel_eq fm s hw [] n
    | [a1], [a2], hv, _ =>
      have : a1 = a2 := by have := hv.2 0 (by simp) (by simp); rw [h0] at this; exact this
      subst this; exact memStep_rel_eq fm s hw [a1] n
    | a1 :: x1 :: tl1, a2 :: x2 :: tl2, hv, hlen =>
      have ea : a1 = a2 := by have := hv.2 0 (by simp) (by simp); rw [h0] at this; exact this
      have et : tl1 = tl2 := by
        have h2 := vra_drop hv 2
        exact vra_eq h2 (drop_false hrest _ hlen)
      have hx : Sim x1 x2 := vr_sim (hv.2 1 (by simp) (by simp))
      subst ea et
      unfold memStep
      simp only [hsh, hwk, if_true, hr, splitSegs_11, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
      exact relM_mono (storeStep_rel _ _ _ _ _ (sim_ts hx).2.2) fun a b hab => by subst hab; exact vra_refl _ _
    | [], _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _, [], hv, _ => exact absurd hv.1 (by simp)
    | [_], _ :: _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _ :: _, [_], hv, _ => exact absurd hv.1 (by simp)
  · obtain ⟨r, hr⟩ := seg1_eq hsg
    match vs1, vs2, hv, hlen with
    | [], [], hv, _ => exact memStep_rel_eq fm s hw [] n
    | x1 :: tl1, x2 :: tl2, hv, hlen =>
      have et : tl1 = tl2 := by
        have h2 := vra_drop hv 1
        exact vra_eq h2 (drop_false hrest _ hlen)
      have hx : Sim x1 x2 := vr_sim (hv.2 0 (by simp) (by simp))
      subst et
      unfold memStep
      simp only [hsh, hwk, if_true, hr, splitSegs_1, List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
      exact relM_mono (storeViewStep_rel _ _ _ _ _ _ (sim_ts hx).2.2) fun a b hab => by subst hab; exact vra_refl _ _
    | [], _ :: _, hv, _ => exact absurd hv.1 (by simp)
    | _ :: _, [], hv, _ => exact absurd hv.1 (by simp)

/-! #### The relational execution theorem -/

theorem tle_join_l (a b : List Bool) : tle a (tjoin a b) = true := by
  unfold tjoin
  split
  · rename_i h
    simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_zipWith]
    refine ⟨by omega, fun i hi => ?_⟩
    have hi' : i < b.length := by omega
    have e1 : (List.zipWith (· || ·) a b).getD i true = (a[i] || b[i]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : i < a.length),
        List.getElem?_eq_getElem (by omega : i < b.length)]; rfl
    have e2 : a.getD i true = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e1, e2]
    generalize a[i] = x; generalize b[i] = z; cases x <;> cases z <;> rfl
  · simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_nil]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    simp

theorem tle_join_r (a b : List Bool) : tle b (tjoin a b) = true := by
  unfold tjoin
  split
  · rename_i h
    simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_zipWith]
    refine ⟨by omega, fun i hi => ?_⟩
    have hi' : i < a.length := by omega
    have e1 : (List.zipWith (· || ·) a b).getD i true = (a[i] || b[i]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : i < a.length),
        List.getElem?_eq_getElem (by omega : i < b.length)]; rfl
    have e2 : b.getD i true = b[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [e1, e2]
    generalize a[i] = x; generalize b[i] = z; cases x <;> cases z <;> rfl
  · simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_nil]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    simp

theorem vra_cons_false {c : List Bool} {xs ys : List Val} (h : VRA c xs ys) (x : Val) :
    VRA (false :: c) (x :: xs) (x :: ys) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  match i with
  | 0 => rfl
  | i + 1 =>
    have := h.2 i (by simpa using h1) (by simpa using h2)
    simpa using this

theorem er_untainted {T : Nat → Bool} {ν1 ν2 : AEnv} (h : ER T ν1 ν2) {a : Nat} (ha : T a = false) : ν1 a = ν2 a := by
  have := h a; rw [ha] at this; exact this

theorem map_untainted {T : Nat → Bool} {ν1 ν2 : AEnv} (h : ER T ν1 ν2) {args : List Nat}
    (hall : (args.map T).all (!·) = true) : args.map ν1.get = args.map ν2.get := by
  apply List.map_congr_left
  intro a ha
  have : T a = false := by
    have := List.all_eq_true.mp hall (T a) (List.mem_map_of_mem ha)
    simpa using this
  exact er_untainted h this

theorem relM_bool_match {R : α → β → Prop} (b : Bool) {t1 e1 : Eff α} {t2 e2 : Eff β}
    (ht : RelM o1 o2 R t1 t2) (he : RelM o1 o2 R e1 e2) :
    RelM o1 o2 R (match b with | true => t1 | false => e1) (match b with | true => t2 | false => e2) := by
  cases b
  · exact he
  · exact ht

theorem exec_rel (fm : FloatModel) (hm : MmaSize fm) (cx : Ctx) :
    ∀ (t : STree) (T : Nat → Bool) (outs : List Bool), tchk t T = some outs →
      ∀ ν1 ν2, ER T ν1 ν2 → RelM o1 o2 (OR outs) (exec fm cx t ν1) (exec fm cx t ν2) := by
  intro t
  induction t with
  | done c as =>
    intro T outs h ν1 ν2 hν
    simp only [tchk, Option.some.injEq] at h; subst h
    exact relM_pure ⟨rfl, vra_map hν as⟩
  | bid g res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res 3 (by cases g <;> rfl))
  | pure s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    split at h
    · rename_i hall
      have e := map_untainted hν hall
      simp only [exec]
      rw [← e]
      cases hp : pureStep fm s.toOp (args.map ν1.get) with
      | error err => exact relM_fail
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl]; exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res n hl)
        · rw [if_neg hl]; exact relM_fail
    · split at h
      · rename_i _ hsim
        simp only [Bool.and_eq_true, beq_iff_eq] at hsim
        obtain ⟨hop, hn⟩ := hsim
        subst hn
        simp only [exec]
        cases hp : pureStep fm s.toOp (args.map ν1.get) with
        | error err => exact relM_fail
        | ok rs1 =>
          obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm hm s.toOp (args.map T) _ _ (vra_map hν args) (by simp) hop rs1 hp
          rw [e2]
          simp only
          by_cases hl : rs1.length = 1
          · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
            exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
          · rw [if_neg hl]; exact relM_fail
      · cases h
  | mem s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    split at h
    · rename_i hok
      simp only [exec]
      refine relM_bind (memStep_rel fm s (args.map T) _ _ (vra_map hν args) (by simp) hok n) fun rs1 rs2 hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1 ▸ hl)]
        exact ih _ _ h _ _ (er_bind hν hrs res n hl)
      · rw [if_neg hl]; exact relM_ub
    · cases h
  | mov srcs res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_map hν srcs) res srcs.length (by simp))
  | ite c t e iht ihe =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    split at h
    · cases h
    · rename_i hc
      have e : ν1 c = ν2 c := er_untainted hν (by simpa using hc)
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relM_bind_eq relM_liftEq fun ct => relM_bind_eq relM_liftEq fun bb => ?_
        exact relM_bool_match _ (relM_mono (iht _ _ ha _ _ hν) fun _ _ hr => or_mono hr (tle_join_l a b))
          (relM_mono (ihe _ _ hb _ _ hν) fun _ _ hr => or_mono hr (tle_join_r a b))
      · cases h
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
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
        refine relM_bind_eq relM_liftEq fun ⟨el, lo, hi, stp, maxv, bound⟩ => ?_
        refine relM_bind (loopIter_rel _ _ c stp hi maxv ?_ bound lo _ _ (vra_mono (vra_map hν init) hge))
          fun vs1 vs2 hvs => ?_
        · intro i cs1 cs2 hcs
          by_cases hl : cs1.length = init.length
          · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
            exact relM_mono (ihb _ _ hy _ _ (er_bind hν (vra_cons_false hcs _) iv (init.length + 1) (by simp [hl])))
              fun _ _ hr => or_mono hr hle
          · rw [if_neg hl]; exact relM_fail
        · by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relM_fail
      · cases h
  | wloop init bargs body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    split at h
    · rename_i c hc
      obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
      have hge := fixLoop_ge _ _ _ _ hc
      simp only [exec]
      refine relM_bind (loopWhile_rel _ _ c ?_ loopBound _ _ (vra_mono (vra_map hν init) hge)) fun r1 r2 hr => ?_
      · intro cs1 cs2 hcs
        by_cases hl : cs1.length = init.length
        · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
          exact relM_mono (ihb _ _ hy _ _ (er_bind hν hcs bargs init.length hl)) fun _ _ hr => or_mono hr hle
        · rw [if_neg hl]; exact relM_fail
      · match r1, r2, hr with
        | none, none, _ => exact relM_pure ⟨rfl, vra_refl _ _⟩
        | some vs1, some vs2, hvs =>
          simp only
          by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relM_fail
    · cases h
  | red s args bargs body res k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchk] at h
    split at h
    · rename_i hok
      rcases Bool.or_eq_true_iff.mp hok with hok | hok
      rotate_left
      · unfold redIntOK at hok
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        obtain ⟨⟨⟨⟨ho, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
        match body, hbody with
        | .pure s' [b0, b1] r 1 (.done .yld [r']), hbody =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
          obtain ⟨⟨⟨⟨⟨hf, hfl⟩, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
          subst b0 b1 r'
          obtain ⟨a, rfl⟩ := len1 ha
          have hc : ∀ ν : AEnv, ∀ acc x, (fun xs => if xs.length = bargs.length then
              exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
              else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStepI s'.toOp.short acc [x]]) := by
            intro ν acc x
            simp only [List.length_cons, List.length_nil, hb, ite_true]
            rw [comb_redI fm cx s' _ r hf hfl (by simp_all) ν acc x]
          simp only [exec, List.map_cons, List.map_nil]
          refine relM_bind (redRun_relI s.toOp _ hid _ _ (vr_sim (hν a)) _ _ (hc ν1) (hc ν2)) fun vs1 vs2 hvs => ?_
          by_cases hl : vs1.length = s.outs.length
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
            exact ihk _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
          · rw [if_neg hl]; exact relM_fail
      rcases Bool.or_eq_true_iff.mp hok with hok | hok
      · unfold redOK at hok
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
          simp only [exec, hred, List.map_cons, List.map_nil]
          refine relM_bind (reduceRun_rel fm s.toOp (floatKey s'.toOp) hid _ _ (vr_sim (hν a)) _ _ (hc ν1) (hc ν2))
            fun vs1 vs2 hvs => ?_
          by_cases hl : vs1.length = s.outs.length
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
            exact ihk _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
          · rw [if_neg hl]; exact relM_fail

      · unfold scanOK at hok
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
        obtain ⟨⟨⟨⟨⟨hsc, ho⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
        have hred : ∀ v c, redRun s.toOp v c = scanRun s.toOp v c := fun v c => by
          unfold redRun; simp [hsc]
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
          simp only [exec, hred, List.map_cons, List.map_nil]
          refine relM_bind (scanRun_rel fm s.toOp (floatKey s'.toOp) hid _ _ (vr_sim (hν a)) _ _ (hc ν1) (hc ν2))
            fun vs1 vs2 hvs => ?_
          by_cases hl : vs1.length = s.outs.length
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
            exact ihk _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
          · rw [if_neg hl]; exact relM_fail

    · cases h

theorem runBlocks_rel (fm : FloatModel) (hm : MmaSize fm) (K : Kernel) (L : Launch) (outs : List Bool)
    (ht : tchk K.body (fun _ => false) = some outs) :
    ∀ k, RelM o1 o2 (fun _ _ => True) (runBlocks fm K L k) (runBlocks fm K L k) := by
  intro k
  induction k with
  | zero => exact relM_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relM_bind ih fun _ _ _ => relM_bind (relM_setBlk (relM_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    refine relM_bind (exec_rel fm hm _ K.body _ outs ht _ _ fun a => rfl) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    obtain ⟨hc, -⟩ := hr
    simp only at hc
    subst hc
    cases c1 with
    | ret => exact relM_pure trivial
    | next => exact relM_pure trivial
    | _ => exact relM_ub

theorem program_rel (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (K : Kernel)
    (hK : elabKernel P = some K) (outs : List Bool) (ht : tchk K.body (fun _ => false) = some outs) :
    RelM o1 o2 (fun _ _ => True) (program fm P L) (program fm P L) := by
  simp only [program, hK]
  exact runBlocks_rel fm hm K L outs ht _

/-- **Data independence.** If the static taint check accepts the kernel and its canonical execution
completes race-free, then every execution does: the kernel is `Defined`. -/
theorem defined_of_taint (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (K : Kernel)
    (hK : elabKernel P = some K) (outs : List Bool) (ht : tchk K.body (fun _ => false) = some outs)
    (s : HS) (hrun : handle Oracle.canonical (program fm P L) L.initState = (.ok (), s))
    (hrf : RaceFree s.trace.toList) : Defined fm P L := by
  intro o _
  obtain ⟨a2, s2, h2, -, hs⟩ := program_rel (o1 := Oracle.canonical) (o2 := o) fm hm P L K hK outs ht
    L.initState L.initState (hsr_refl _) () s hrun
  show (handle o (program fm P L) L.initState).1 = _ ∧ RaceFree (handle o (program fm P L) L.initState).2.trace.toList
  rw [h2]
  exact ⟨rfl, raceFree_strip hs.tr hrf⟩

/-! #### Launches that differ only in initial memory contents -/

/-- A launch's allocation shapes: element type, length, writability. -/
def allocShapes (L : Launch) : List (ElemTy × Nat × Bool) := L.allocs.map fun (e, v, w) => (e, v.length, w)

theorem layout_shapes : ∀ (as bs : List (ElemTy × List Nat × Bool)),
    as.map (fun (e, v, w) => (e, v.length, w)) = bs.map (fun (e, v, w) => (e, v.length, w)) →
    ∀ (acc1 acc2 : Array Alloc × Nat), acc1.1.toList.map Alloc.shape = acc2.1.toList.map Alloc.shape → acc1.2 = acc2.2 →
      (as.foldl (fun (acc : Array Alloc × Nat) (e, vals, wr) =>
          (acc.1.push { base := acc.2, elem := e, data := vals.toArray, writable := wr },
            (acc.2 + max (e.size * vals.length) 1 + 256 + 255) / 256 * 256)) acc1).1.toList.map Alloc.shape =
      (bs.foldl (fun (acc : Array Alloc × Nat) (e, vals, wr) =>
          (acc.1.push { base := acc.2, elem := e, data := vals.toArray, writable := wr },
            (acc.2 + max (e.size * vals.length) 1 + 256 + 255) / 256 * 256)) acc2).1.toList.map Alloc.shape
  | [], [], _, acc1, acc2, h1, _ => h1
  | (e, v, w) :: as, (e', v', w') :: bs, h, acc1, acc2, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl, rfl⟩, h⟩ := h
    simp only [List.foldl_cons]
    apply layout_shapes as bs h
    · simp [Alloc.shape, h1, h2, hl]
    · simp [h2, hl]
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h

theorem layout_shape_eq {L L' : Launch} (h : allocShapes L = allocShapes L') :
    (layout L.allocs).toList.map Alloc.shape = (layout L'.allocs).toList.map Alloc.shape := by
  unfold layout
  exact layout_shapes _ _ h _ _ rfl rfl

theorem base_eq_of_shapes {a b : Array Alloc} (h : a.toList.map Alloc.shape = b.toList.map Alloc.shape) (i : Nat) :
    a[i]!.base = b[i]!.base := by
  have hs : a.size = b.size := by have := congrArg List.length h; simpa using this
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi, getElem!_pos b i (by omega)]
    have := congrArg (fun l => l[i]?) h
    simp [hi, (by omega : i < b.size), Alloc.shape] at this
    exact this.1
  · rw [getElem!_neg a i hi, getElem!_neg b i (by omega)]

theorem paramVals_contents (K : Kernel) {L L' : Launch} (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args) :
    paramVals K L = paramVals K L' := by
  have hb := base_eq_of_shapes (layout_shape_eq hs)
  simp only [paramVals, ha, hb]

theorem runBlocks_contents (fm : FloatModel) (K : Kernel) {L L' : Launch} (hs : allocShapes L = allocShapes L')
    (ha : L.args = L'.args) (hg : L.grid = L'.grid) : ∀ k, runBlocks fm K L k = runBlocks fm K L' k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [runBlocks, ih, paramVals_contents K hs ha, hg]

/-- **Content independence.** The taint check and one race-free canonical run of `L` show that
every launch with `L`'s grid, arguments and allocation shapes is defined, whatever its initial
memory contents. -/
theorem defined_of_taint_contents (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L L' : Launch) (K : Kernel)
    (hK : elabKernel P = some K) (outs : List Bool) (ht : tchk K.body (fun _ => false) = some outs)
    (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args) (hg : L.grid = L'.grid)
    (s : HS) (hrun : handle Oracle.canonical (program fm P L) L.initState = (.ok (), s))
    (hrf : RaceFree s.trace.toList) : Defined fm P L' := by
  intro o _
  have hp : program fm P L' = program fm P L := by
    simp only [program, hK]
    rw [show L'.grid = L.grid from hg.symm, runBlocks_contents fm K hs ha hg]
  have hinit : HSR L.initState L'.initState :=
    ⟨layout_shape_eq hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a2, s2, h2, -, hs2⟩ := program_rel (o1 := Oracle.canonical) (o2 := o) fm hm P L K hK outs ht
    L.initState L'.initState hinit () s hrun
  show (handle o (program fm P L') L'.initState).1 = _ ∧ RaceFree (handle o (program fm P L') L'.initState).2.trace.toList
  rw [hp, h2]
  exact ⟨rfl, raceFree_strip hs2.tr hrf⟩

/-- Decidable form: taint check, then one canonical execution. -/
def definedTB (fm : FloatModel) (P : Op) (L : Launch) : Bool :=
  match elabKernel P with
  | none => false
  | some K =>
    (tchk K.body (fun _ => false)).isSome &&
      match handle Oracle.canonical (program fm P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList
      | _ => false

theorem defined_of_definedTB (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch)
    (h : definedTB fm P L = true) : Defined fm P L := by
  unfold definedTB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨outs, ht⟩, hr⟩ := h
    split at hr
    · rename_i s hs
      exact defined_of_taint fm hm P L K hK outs ht s hs (raceFreeFast_sound _ hr)
    · cases hr

/-- Non-vacuity under the reference float model by the data-independence theorem. -/
theorem defined_execModel_of_definedTB (P : Op) (L : Launch) (h : definedTB execModel P L = true) :
    Defined execModel P L :=
  defined_of_definedTB execModel execModel_mmaSize P L h

/-- Non-vacuity check used by certificates: choice-free evaluation, else data independence. -/
def definedC (fm : FloatModel) (P : Op) (L : Launch) : Bool := definedB fm P L || definedTB fm P L

theorem defined_of_definedC (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch)
    (h : definedC fm P L = true) : Defined fm P L := by
  unfold definedC at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact defined_of_definedB fm P L h
  · exact defined_of_definedTB fm hm P L h

/-- `TIVVerified` with non-vacuity by `definedC`. -/
theorem verifiedC (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (hd : definedC execModel P L = true) : TIVVerified P Q C :=
  ⟨fun fm => check_refines P Q h fm C, L, hC, defined_of_definedC execModel execModel_mmaSize P L hd⟩

/-- `TIVVerified` for the MD-2 poison semantics: refinement for every float model with
`strictUB = false`, and non-vacuity as before. -/
def TIVVerifiedMD2 (P Q : Op) (C : Launch → Prop) : Prop :=
  (∀ fm : FloatModel, fm.strictUB = false → Refines fm P Q C) ∧ ∃ L, C L ∧ Defined execModel P L

theorem verifiedLax (P Q : Op) (C : Launch → Prop) (h : Check.checkLax P Q = true) (L : Launch) (hC : C L)
    (hd : definedC execModel P L = true) : TIVVerifiedMD2 P Q C :=
  ⟨fun fm hs => check_refines_lax P Q h fm hs C, L, hC, defined_of_definedC execModel execModel_mmaSize P L hd⟩

/-- Why `tchk` rejects (diagnostic only; mirrors `tchk`). -/
def tchkWhy : STree → (Nat → Bool) → Except String (List Bool)
  | .done _ as, T => .ok (as.map T)
  | .bid _ res k, T => tchkWhy k (tbind T res 3 [false, false, false])
  | .pure s args res n k, T =>
    let ta := args.map T
    if ta.all (!·) then tchkWhy k (tbind T res n (List.replicate n false))
    else if (simOp s.toOp.short ta || simArith s.toOp ta) && n == 1 then tchkWhy k (tbind T res 1 [true])
    else .error s!"tainted operand of {s.name} {ta}"
  | .mem s args res n k, T =>
    if memOK s (args.map T) then
      tchkWhy k (tbind T res n (if isLoadOp s.toOp.short then true :: List.replicate (n - 1) false else List.replicate n false))
    else .error s!"tainted operand of {s.name} {args.map T}"
  | .mov srcs res k, T => tchkWhy k (tbind T res srcs.length (srcs.map T))
  | .ite c t e, T =>
    if T c then .error "tainted if condition" else do
    let a ← tchkWhy t T
    let b ← tchkWhy e T
    pure (tjoin a b)
  | .loop _ lb ub st init iv body res n k, T =>
    if T lb || T ub || T st then .error "tainted loop bound" else
    match fixLoop (fun c => (tchkWhy body (tbind T iv (init.length + 1) (false :: c))).toOption) (init.length + 1) (init.map T) with
    | some c => tchkWhy k (tbind T res n c)
    | none => (tchkWhy body (tbind T iv (init.length + 1) (false :: List.replicate init.length true))).map (fun _ => []) |>.mapError ("in for body: " ++ ·)
  | .wloop init bargs body res n k, T =>
    match fixLoop (fun c => (tchkWhy body (tbind T bargs init.length c)).toOption) (init.length + 1) (init.map T) with
    | some c => tchkWhy k (tbind T res n c)
    | none => .error "loop body"
  | .red s args bargs body res k, T =>
    if redOK s args bargs body || scanOK s args bargs body || redIntOK s args bargs body then
      tchkWhy k (tbind T res s.outs.length (List.replicate s.outs.length true))
    else .error s!"reduce shape not covered"

end TIV.Meta
