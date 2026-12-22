/-
The program-level transfer from v1 to the full memory model.

v1 runs the tile blocks one after another in one trace (`runBlocks`); the full model runs each block on
its own from the launch's initial state (MD-24). This file relates the two:
- `swap`, `swap_eq`: a run with canonical reads does not depend on the trace so far, nor on a stale
  current instance (the interpreter allocates an instance before it accesses memory);
- `exec_nosb`, `nosb_blk`: the interpreter never switches tile block, so every event of a block's run
  carries that block;
- `rb_succ`: v1's run decomposes into the runs of its blocks;
- `seq_block`: for a kernel the renaming check accepts, a block of v1's run relates to the block run on
  its own under any choices (the relation does not look at read values or choice counters);
- `defined_full`: v1 `Defined` implies full-model `DefinedF` for such kernels whose canonical v1 run is
  weak, through block-disjoint safety (`Disj.disjoint_defined`).
-/
import TIV.Meta.LockCheck

open TIV TIV.Sem TIV.Meta TIV.Meta.Ren

namespace TIV.Meta.V1


/-- A tree that never switches tile block. -/
inductive NoSB : {α : Type} → Eff α → Prop
  | ret (a : α) : NoSB (.ret a)
  | fail (e : Fail) : NoSB (Eff.fail e : Eff α)
  | fresh {k : Nat → Eff α} : (∀ n, NoSB (k n)) → NoSB (.fresh k)
  | read {a : Nat} {e : ElemTy} {d : List Nat} {k : Nat → Eff α} : (∀ v, NoSB (k v)) → NoSB (.read a e d k)
  | write {a : Nat} {e : ElemTy} {v : Nat} {d : List Nat} {k : Eff α} : NoSB k → NoSB (.write a e v d k)
  | unspec {k : Nat → Eff α} : (∀ v, NoSB (k v)) → NoSB (.unspec k)
  | order {n : Nat} {k : List Nat → Eff α} : (∀ l, NoSB (k l)) → NoSB (.order n k)
  | tick {k : Unit → Eff α} : (∀ u, NoSB (k u)) → NoSB (.tick k)
  | attr {a : MemAttr} {k : Eff α} : NoSB k → NoSB (.attr a k)

theorem nosb_bind {t : Eff α} {f : α → Eff β} (h : NoSB t) (hf : ∀ a, NoSB (f a)) : NoSB (t >>= f) := by
  induction h with
  | ret a => exact hf a
  | fail e => exact .fail e
  | fresh _ ih => exact .fresh fun n => ih n
  | read _ ih => exact .read fun v => ih v
  | write _ ih => exact .write ih
  | unspec _ ih => exact .unspec fun v => ih v
  | order _ ih => exact .order fun l => ih l
  | tick _ ih => exact .tick fun u => ih u
  | attr _ ih => exact .attr ih

theorem nosb_pure (a : α) : NoSB (pure a : Eff α) := .ret a

theorem nosb_liftM (x : PM α) : NoSB (liftM x : Eff α) := by
  cases x
  · exact .fail _
  · exact .ret _

theorem nosb_ite {c : Prop} [Decidable c] {a b : Eff α} (ha : NoSB a) (hb : NoSB b) : NoSB (if c then a else b) := by
  split <;> assumption

theorem newEvs_push (o : Oracle) (t : Eff α) (s : HS) (e : Event) (s1 : HS) (h1 : s1.trace.toList = s.trace.toList ++ [e]) :
    newEvs (handle o t s1) s = e :: newEvs (handle o t s1) s1 := by
  have hn := newEvs_append o t s1
  unfold newEvs at hn ⊢
  generalize (handle o t s1).2.trace.toList = X at hn ⊢
  rw [h1] at hn ⊢
  generalize List.drop (s.trace.toList ++ [e]).length X = D at hn ⊢
  rw [hn]
  simp

/-- **A run of a tree that never switches block tags every event with the starting block.** -/
theorem nosb_blk (o : Oracle) {t : Eff α} (h : NoSB t) : ∀ s, (handle o t s).2.blk = s.blk ∧
    ∀ e ∈ newEvs (handle o t s) s, e.blk = s.blk := by
  induction h with
  | ret a => intro s; simp [handle, newEvs, drop_trace_self]
  | fail e => intro s; simp [handle, newEvs, drop_trace_self]
  | fresh _ ih =>
    intro s; simp only [handle]
    have := ih s.next s.fresh
    exact ⟨this.1, fun e he => this.2 e (by simpa [newEvs, HS.fresh] using he)⟩
  | @read a el d k _ ih =>
    intro s; simp only [handle]
    split
    · simp [newEvs, drop_trace_self]
    · have := ih (o.answer s (s.readEv a d)) (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d)))
      refine ⟨this.1, fun e he => ?_⟩
      rw [newEvs_push o _ s { s.readEv a d with val := o.answer s (s.readEv a d) } _ (by simp [HS.pushRead])] at he
      rcases List.mem_cons.mp he with rfl | he
      · simp [HS.readEv, HS.event]
      · exact this.2 e he
  | @write a el v d k _ ih =>
    intro s; simp only [handle]
    split
    · simp [newEvs, drop_trace_self]
    · have := ih (s.pushWrite a v d)
      refine ⟨this.1, fun e he => ?_⟩
      rw [newEvs_push o _ s (s.event .write a v d) _ (by simp [HS.pushWrite])] at he
      rcases List.mem_cons.mp he with rfl | he
      · simp [HS.event]
      · exact this.2 e he
  | unspec _ ih =>
    intro s; simp only [handle]
    exact ih _ { s with nunspec := s.nunspec + 1 }
  | order _ ih =>
    intro s; simp only [handle]
    exact ih _ { s with nreduce := s.nreduce + 1 }
  | tick _ ih => intro s; simp only [handle]; exact ih () s
  | attr _ ih =>
    intro s; simp only [handle]
    exact ih { s with attr := _ }


set_option hygiene false in
macro "nosb" : tactic => `(tactic| repeat (first
  | exact nosb_pure _ | exact NoSB.ret _ | exact nosb_liftM _ | exact NoSB.fail _ | assumption | exact ih _
  | (refine nosb_bind ?_ (fun _ => ?_)) | (refine nosb_ite ?_ ?_)
  | (refine NoSB.fresh (fun _ => ?_)) | (refine NoSB.read (fun _ => ?_)) | (refine NoSB.write ?_)
  | (refine NoSB.unspec (fun _ => ?_)) | (refine NoSB.order (fun _ => ?_)) | (refine NoSB.tick (fun _ => ?_))
  | (refine NoSB.attr ?_) | split | (simp only [rd, wr, rdA, wrA, freshInst, unspecValue])))

section
variable (fm : FloatModel)

theorem storeLanes_nosb p v m pe deps : ∀ is, NoSB (storeLanes p v m pe deps is) := by
  intro is; induction is with
  | nil => exact nosb_pure _
  | cons i is ih => simp only [storeLanes, storeLane]; nosb
theorem storeLanesA_nosb a p v m pe deps : ∀ is, NoSB (storeLanesA a p v m pe deps is) := by
  intro is; induction is with
  | nil => exact nosb_pure _
  | cons i is ih => simp only [storeLanesA]; nosb
theorem loadPtrLanes_nosb p m pad pe deps : ∀ is acc, NoSB (loadPtrLanes p m pad pe deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [loadPtrLanes]; nosb
theorem loadPtrLanesA_nosb a p m pad pe deps : ∀ is acc, NoSB (loadPtrLanesA a p m pad pe deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [loadPtrLanesA]; nosb
theorem loadViewLanes_nosb e pad deps : ∀ is acc, NoSB (loadViewLanes e pad deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [loadViewLanes]; nosb
theorem loadViewLanesA_nosb a e pad deps : ∀ is acc, NoSB (loadViewLanesA a e pad deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [loadViewLanesA]; nosb
theorem storeViewLanes_nosb v addrs e deps : ∀ is, NoSB (storeViewLanes v addrs e deps is) := by
  intro is; induction is with
  | nil => exact nosb_pure _
  | cons i is ih => simp only [storeViewLanes]; nosb
theorem storeViewLanesA_nosb a v addrs e deps : ∀ is, NoSB (storeViewLanesA a v addrs e deps is) := by
  intro is; induction is with
  | nil => exact nosb_pure _
  | cons i is ih => simp only [storeViewLanesA]; nosb
theorem casLanes_nosb a p cmp val m pe deps : ∀ is acc, NoSB (casLanes a p cmp val m pe deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [casLanes]; nosb
theorem rmwLanes_nosb a mode p arg m pe deps : ∀ is acc, NoSB (rmwLanes fm a mode p arg m pe deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact nosb_pure _
  | cons i is ih => intro acc; simp only [rmwLanes]; nosb

end


section
variable (fm : FloatModel)
theorem loadPtrStep_nosb oty p ms pads ds : NoSB (loadPtrStep oty p ms pads ds) := by
  unfold loadPtrStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (loadPtrLanes_nosb _ _ _ _ _ _ _) fun _ => nosb_pure _
theorem loadPtrStepA_nosb a oty p ms pads ds : NoSB (loadPtrStepA a oty p ms pads ds) := by
  unfold loadPtrStepA; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (loadPtrLanesA_nosb _ _ _ _ _ _ _ _) fun _ => nosb_pure _
theorem storeStep_nosb p v ms ds : NoSB (storeStep p v ms ds) := by
  unfold storeStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (nosb_liftM _) fun _ => nosb_bind (.fresh fun _ => .ret _) fun _ =>
    nosb_bind (storeLanes_nosb _ _ _ _ _ _) fun _ => nosb_pure _
theorem storeStepA_nosb a p v ms ds : NoSB (storeStepA a p v ms ds) := by
  unfold storeStepA; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (nosb_liftM _) fun _ => nosb_bind (.fresh fun _ => .ret _) fun _ =>
    nosb_bind (storeLanesA_nosb _ _ _ _ _ _ _) fun _ => nosb_pure _
theorem loadViewStep_nosb oty inb vs idxs ds : NoSB (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (loadViewLanes_nosb _ _ _ _ _) fun _ => nosb_pure _
theorem loadViewStepA_nosb a oty inb vs idxs ds : NoSB (loadViewStepA a oty inb vs idxs ds) := by
  unfold loadViewStepA; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (loadViewLanesA_nosb _ _ _ _ _ _) fun _ => nosb_pure _
theorem storeViewStep_nosb inb v vs idxs ds : NoSB (storeViewStep inb v vs idxs ds) := by
  unfold storeViewStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (nosb_liftM _) fun _ => nosb_bind (.fresh fun _ => .ret _) fun _ =>
    nosb_bind (storeViewLanes_nosb _ _ _ _ _) fun _ => nosb_pure _
theorem storeViewStepA_nosb a inb v vs idxs ds : NoSB (storeViewStepA a inb v vs idxs ds) := by
  unfold storeViewStepA; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (nosb_liftM _) fun _ => nosb_bind (.fresh fun _ => .ret _) fun _ =>
    nosb_bind (storeViewLanesA_nosb _ _ _ _ _ _) fun _ => nosb_pure _
theorem casStep_nosb a p cmp val ms ds : NoSB (casStep a p cmp val ms ds) := by
  unfold casStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (casLanes_nosb _ _ _ _ _ _ _ _ _) fun _ => nosb_pure _
theorem rmwStep_nosb a mode p arg ms ds : NoSB (rmwStep fm a mode p arg ms ds) := by
  unfold rmwStep; refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (.fresh fun _ => .ret _) fun _ => nosb_bind (rmwLanes_nosb fm _ _ _ _ _ _ _ _ _) fun _ => nosb_pure _

theorem redViewStep_nosb a mode inb v vs idxs ds : NoSB (redViewStep fm a mode inb v vs idxs ds) := by
  unfold redViewStep
  refine nosb_bind (nosb_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact nosb_bind (nosb_liftM _) fun _ => nosb_bind (rmwStep_nosb fm _ _ _ _ _ _) fun _ => nosb_pure _

set_option maxHeartbeats 2000000 in
theorem memStep_nosb (op : Op) (vals : List Val) : NoSB (memStep fm op vals) := by
  unfold memStep
  dsimp only
  split
  · split
    · exact loadPtrStep_nosb _ _ _ _ _
    · exact loadPtrStepA_nosb _ _ _ _ _ _
  · split
    · exact storeStep_nosb _ _ _ _
    · exact storeStepA_nosb _ _ _ _ _
  · split
    · exact loadViewStep_nosb _ _ _ _ _
    · exact loadViewStepA_nosb _ _ _ _ _ _
  · split
    · exact storeViewStep_nosb _ _ _ _ _
    · exact storeViewStepA_nosb _ _ _ _ _ _
  · exact casStep_nosb _ _ _ _ _ _
  · exact rmwStep_nosb fm _ _ _ _ _ _
  · exact redViewStep_nosb fm _ _ _ _ _ _ _
  · exact nosb_liftM _
end

theorem loopIter_nosb (body : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i cs, NoSB (body i cs)) : ∀ N iv cs, NoSB (loopIter body stp hi maxv N iv cs) := by
  intro N
  induction N with
  | zero => intro _ _; exact nosb_pure _
  | succ N ih =>
    intro iv cs
    simp only [loopIter]
    refine nosb_ite (nosb_pure _) (.tick fun _ => nosb_bind (hb iv cs) fun ⟨c, vs⟩ => ?_)
    cases c with
    | cont =>
      simp only
      exact nosb_ite (nosb_bind (nosb_liftM _) fun _ => ih _ _) (ih _ _)
    | _ => exact nosb_liftM _

theorem loopWhile_nosb (body : List Val → M (SCtrl × List Val)) (hb : ∀ cs, NoSB (body cs)) :
    ∀ N cs, NoSB (loopWhile body N cs) := by
  intro N
  induction N with
  | zero => intro _; exact .fail _
  | succ N ih =>
    intro cs
    simp only [loopWhile]
    refine .tick fun _ => nosb_bind (hb cs) fun ⟨c, vs⟩ => ?_
    cases c with
    | cont => exact ih _
    | brk => exact nosb_pure _
    | ret => exact nosb_pure _
    | _ => exact nosb_liftM _

theorem combFold_nosb (comb : List Val → M (SCtrl × List Val)) (hb : ∀ xs, NoSB (comb xs)) :
    ∀ es accs, NoSB (combFold comb es accs) := by
  intro es
  induction es with
  | nil => intro _; exact nosb_pure _
  | cons e es ih =>
    intro accs
    simp only [combFold]
    refine nosb_bind (hb _) fun ⟨c, vs⟩ => ?_
    cases c with
    | yld => exact ih _
    | _ => exact nosb_liftM _

theorem mapE_nosb {α β : Type} (f : α → M β) (hb : ∀ x, NoSB (f x)) : ∀ xs, NoSB (mapE f xs) := by
  intro xs
  induction xs with
  | nil => exact nosb_pure _
  | cons x xs ih =>
    simp only [mapE]
    exact nosb_bind (hb x) fun _ => nosb_bind ih fun _ => nosb_pure _

theorem reduceRun_nosb (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoSB (comb xs)) : NoSB (reduceRun op vals comb) := by
  simp only [reduceRun]
  exact nosb_bind (.order fun _ => .ret _) fun _ => nosb_bind (mapE_nosb _ (fun _ => combFold_nosb comb hb _ _) _)
    fun _ => nosb_pure _

theorem scanRun_nosb (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoSB (comb xs)) : NoSB (scanRun op vals comb) := by
  simp only [scanRun]
  exact nosb_bind (.order fun _ => .ret _) fun _ => nosb_bind (mapE_nosb _ (fun _ => combFold_nosb comb hb _ _) _)
    fun _ => nosb_pure _

theorem redRun_nosb (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoSB (comb xs)) : NoSB (redRun op vals comb) := by
  unfold redRun; split
  · exact scanRun_nosb op vals comb hb
  · exact reduceRun_nosb op vals comb hb

/-- **The interpreter never switches tile block.** -/
theorem exec_nosb (fm : FloatModel) (cx : Ctx) : ∀ (t : STree) (ν : AEnv), NoSB (exec fm cx t ν) := by
  intro t
  induction t with
  | done c vs => intro ν; exact nosb_pure _
  | bid g res k ih => intro ν; exact ih _
  | mov srcs res k ih => intro ν; exact ih _
  | pure s args res n k ih =>
    intro ν
    simp only [exec]
    split
    · exact nosb_ite (ih _) (.fail _)
    · exact .fail _
  | mem s args res n k ih =>
    intro ν
    simp only [exec]
    exact nosb_bind (memStep_nosb fm _ _) fun _ => nosb_ite (ih _) (nosb_liftM _)
  | ite c t e iht ihe =>
    intro ν
    simp only [exec]
    refine nosb_bind (nosb_liftM _) fun _ => nosb_bind (nosb_liftM _) fun b => ?_
    cases b % 2 == 1
    · exact ihe _
    · exact iht _
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro ν
    simp only [exec]
    refine nosb_bind (nosb_liftM _) fun ⟨e, lo, hi, stp, maxv, bound⟩ => ?_
    exact nosb_bind (loopIter_nosb _ stp hi maxv (fun i cs => nosb_ite (ihb _) (.fail _)) _ _ _)
      fun _ => nosb_ite (ihk _) (.fail _)
  | wloop init bargs body res n k ihb ihk =>
    intro ν
    simp only [exec]
    refine nosb_bind (loopWhile_nosb _ (fun cs => nosb_ite (ihb _) (.fail _)) _ _) fun r => ?_
    cases r with
    | none => exact nosb_pure _
    | some vs => exact nosb_ite (ihk _) (.fail _)
  | red s args bargs body res k ihb ihk =>
    intro ν
    simp only [exec]
    exact nosb_bind (redRun_nosb _ _ _ (fun xs => nosb_ite (ihb _) (.fail _)))
      fun _ => nosb_ite (ihk _) (.fail _)



/-- States that agree on everything but the current instance and a trace prefix. -/
structure Agree (p p' : List Event) (s s' : HS) : Prop where
  allocs : s'.allocs = s.allocs
  mem : s'.mem = s.mem
  blk : s'.blk = s.blk
  next : s'.next = s.next
  nunspec : s'.nunspec = s.nunspec
  nreduce : s'.nreduce = s.nreduce
  attr : s'.attr = s.attr
  tr : ∃ q, s.trace.toList = p ++ q ∧ s'.trace.toList = p' ++ q

section
variable {o : Oracle} {p p' : List Event}

theorem answer_canon (h : o.read = none) (s : HS) (e : Event) : o.answer s e = e.val := by
  simp [Oracle.answer, h]

theorem event_eq {s s' : HS} (h : Agree p p' s s') (hc : s'.cur = s.cur) (k : Kind) (a v : Nat) (d : List Nat) :
    s'.event k a v d = s.event k a v d := by
  simp [HS.event, h.blk, hc, h.attr]

theorem readEv_eq {s s' : HS} (h : Agree p p' s s') (hc : s'.cur = s.cur) (a : Nat) (d : List Nat) :
    s'.readEv a d = s.readEv a d := by
  simp only [HS.readEv, HS.init, h.mem, h.allocs]; exact event_eq h hc _ _ _ _

theorem agree_push {s s' : HS} (h : Agree p p' s s') (e : Event) (m : Std.HashMap Nat Nat) :
    Agree p p' { s with mem := m, trace := s.trace.push e, attr := {} } { s' with mem := m, trace := s'.trace.push e, attr := {} } := by
  obtain ⟨q, h1, h2⟩ := h.tr
  exact ⟨h.allocs, rfl, h.blk, h.next, h.nunspec, h.nreduce, rfl, q ++ [e], by simp [h1], by simp [h2]⟩

/-- **Runs with canonical reads do not depend on the trace so far.** -/
theorem swap_eq (ho : o.read = none) : ∀ (t : Eff α) (s s' : HS), Agree p p' s s' → s'.cur = s.cur →
    (handle o t s').1 = (handle o t s).1 ∧ Agree p p' (handle o t s).2 (handle o t s').2 ∧
      (handle o t s').2.cur = (handle o t s).2.cur := by
  intro t
  induction t with
  | ret a => intro s s' h hc; exact ⟨rfl, h, hc⟩
  | fail e => intro s s' h hc; exact ⟨rfl, h, hc⟩
  | fresh k ih =>
    intro s s' h hc; simp only [handle]; rw [h.next]
    exact ih _ _ _ ⟨h.allocs, h.mem, h.blk, by simp [HS.fresh, h.next], h.nunspec, h.nreduce, h.attr, h.tr⟩ (by simp [HS.fresh, h.next])
  | read a el d k ih =>
    intro s s' h hc; simp only [handle]; rw [h.allocs]
    split
    · exact ⟨rfl, h, hc⟩
    · rw [readEv_eq h hc, answer_canon ho, answer_canon ho]
      refine ih _ _ _ ⟨h.allocs, h.mem, h.blk, h.next, h.nunspec, h.nreduce, rfl, ?_⟩ hc
      obtain ⟨q, h1, h2⟩ := h.tr
      exact ⟨q ++ [{ s.readEv a d with val := (s.readEv a d).val }], by simp [HS.pushRead, h1], by simp [HS.pushRead, h2]⟩
  | write a el v d k ih =>
    intro s s' h hc; simp only [handle]; rw [h.allocs]
    split
    · exact ⟨rfl, h, hc⟩
    · have he := event_eq h hc .write a v d
      refine ih _ _ ⟨h.allocs, by simp [HS.pushWrite, h.mem], h.blk, h.next, h.nunspec, h.nreduce, rfl, ?_⟩ hc
      obtain ⟨q, h1, h2⟩ := h.tr
      exact ⟨q ++ [s.event .write a v d], by simp [HS.pushWrite, h1], by simp [HS.pushWrite, h2, he]⟩
  | unspec k ih =>
    intro s s' h hc; simp only [handle]; rw [h.nunspec]
    exact ih _ _ _ ⟨h.allocs, h.mem, h.blk, h.next, by simp [h.nunspec], h.nreduce, h.attr, h.tr⟩ hc
  | order n k ih =>
    intro s s' h hc; simp only [handle]; rw [h.nreduce]
    exact ih _ _ _ ⟨h.allocs, h.mem, h.blk, h.next, h.nunspec, by simp [h.nreduce], h.attr, h.tr⟩ hc
  | setBlk b k ih =>
    intro s s' h hc; simp only [handle]
    exact ih _ _ ⟨h.allocs, h.mem, rfl, h.next, h.nunspec, h.nreduce, h.attr, h.tr⟩ hc
  | tick k ih => intro s s' h hc; simp only [handle]; exact ih () s s' h hc
  | attr b k ih =>
    intro s s' h hc; simp only [handle]
    exact ih _ _ ⟨h.allocs, h.mem, h.blk, h.next, h.nunspec, h.nreduce, rfl, h.tr⟩ hc


/-- Guardedness at one state: every event the run adds belongs to an instance allocated after it. -/
def G (o : Oracle) (t : Eff α) (s : HS) : Prop := ∀ e ∈ newEvs (handle o t s) s, s.next ≤ e.inst

theorem mem_new_of_push (o : Oracle) (t : Eff α) (s : HS) (e : Event) (s1 : HS) (h1 : s1.trace.toList = s.trace.toList ++ [e]) :
    e ∈ newEvs (handle o t s1) s := by
  have := newEvs_append o t s1
  unfold newEvs
  rw [this, h1, List.append_assoc, List.drop_left]
  simp

/-- **Runs with canonical reads do not depend on a stale current instance** (one no instance has been
allocated after) **or on the trace so far**: the interpreter allocates before it accesses memory. -/
theorem swap (ho : o.read = none) : ∀ (t : Eff α) (s s' : HS), Agree p p' s s' →
    (s'.cur = s.cur ∨ (s.cur < s.next ∧ G o t s)) →
    (handle o t s').1 = (handle o t s).1 ∧ Agree p p' (handle o t s).2 (handle o t s').2 := by
  intro t
  induction t with
  | ret a => intro s s' h _; exact ⟨rfl, h⟩
  | fail e => intro s s' h _; exact ⟨rfl, h⟩
  | fresh k ih =>
    intro s s' h _; simp only [handle]; rw [h.next]
    have := swap_eq ho (k s.next) s.fresh s'.fresh ⟨h.allocs, h.mem, h.blk, by simp [HS.fresh, h.next], h.nunspec, h.nreduce, h.attr, h.tr⟩
      (by simp [HS.fresh, h.next])
    exact ⟨this.1, this.2.1⟩
  | read a el d k ih =>
    intro s s' h hc
    rcases hc with hc | ⟨hlt, hg⟩
    · have := swap_eq ho (.read a el d k) s s' h hc; exact ⟨this.1, this.2.1⟩
    · simp only [handle]; rw [h.allocs]
      split
      · exact ⟨rfl, h⟩
      · rename_i hacc
        exfalso
        have hg' := hg
        unfold G at hg'
        simp only [handle, hacc] at hg'
        have := hg' _ (mem_new_of_push o _ s { s.readEv a d with val := o.answer s (s.readEv a d) } _ (by simp [HS.pushRead]))
        simp [HS.readEv, HS.event] at this
        omega
  | write a el v d k ih =>
    intro s s' h hc
    rcases hc with hc | ⟨hlt, hg⟩
    · have := swap_eq ho (.write a el v d k) s s' h hc; exact ⟨this.1, this.2.1⟩
    · simp only [handle]; rw [h.allocs]
      split
      · exact ⟨rfl, h⟩
      · rename_i hacc
        exfalso
        have hg' := hg
        unfold G at hg'
        simp only [handle, hacc] at hg'
        have := hg' _ (mem_new_of_push o _ s (s.event .write a v d) _ (by simp [HS.pushWrite]))
        simp [HS.event] at this
        omega
  | unspec k ih =>
    intro s s' h hc; simp only [handle]; rw [h.nunspec]
    refine ih _ _ _ ⟨h.allocs, h.mem, h.blk, h.next, by simp [h.nunspec], h.nreduce, h.attr, h.tr⟩ ?_
    rcases hc with hc | ⟨hlt, hg⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hlt, fun e he => hg e ?_⟩
      unfold newEvs at he ⊢; simp only [handle]; exact he
  | order n k ih =>
    intro s s' h hc; simp only [handle]; rw [h.nreduce]
    refine ih _ _ _ ⟨h.allocs, h.mem, h.blk, h.next, h.nunspec, by simp [h.nreduce], h.attr, h.tr⟩ ?_
    rcases hc with hc | ⟨hlt, hg⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hlt, fun e he => hg e ?_⟩
      unfold newEvs at he ⊢; simp only [handle]; exact he
  | setBlk b k ih =>
    intro s s' h hc; simp only [handle]
    refine ih _ _ ⟨h.allocs, h.mem, rfl, h.next, h.nunspec, h.nreduce, h.attr, h.tr⟩ ?_
    rcases hc with hc | ⟨hlt, hg⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hlt, fun e he => hg e ?_⟩
      unfold newEvs at he ⊢; simp only [handle]; exact he
  | tick k ih =>
    intro s s' h hc; simp only [handle]
    refine ih () s s' h ?_
    rcases hc with hc | ⟨hlt, hg⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hlt, fun e he => hg e ?_⟩
      unfold newEvs at he ⊢; simp only [handle]; exact he
  | attr b k ih =>
    intro s s' h hc; simp only [handle]
    refine ih _ _ ⟨h.allocs, h.mem, h.blk, h.next, h.nunspec, h.nreduce, rfl, h.tr⟩ ?_
    rcases hc with hc | ⟨hlt, hg⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hlt, fun e he => hg e ?_⟩
      unfold newEvs at he ⊢; simp only [handle]; exact he

end


section
variable {o : Oracle} (fm : FloatModel) (K : Kernel) (L : Launch)

def bodyT (k : Nat) : M (SCtrl × List Val) :=
  exec fm { blk := k, grid := L.grid } K.body (bindN (fun _ => default) 0 (paramVals K L))

/-- One more block of v1's sequential run. -/
theorem rb_succ (k : Nat) (s : HS) (h : (handle o (runBlocks fm K L (k + 1)) s).1 = .ok ()) :
    (handle o (runBlocks fm K L k) s).1 = .ok () ∧
    ∃ c vs, (handle o (bodyT fm K L k) { (handle o (runBlocks fm K L k) s).2 with blk := k }).1 = .ok (c, vs) ∧
      (c = .ret ∨ c = .next) ∧
      (handle o (runBlocks fm K L (k + 1)) s).2 = (handle o (bodyT fm K L k) { (handle o (runBlocks fm K L k) s).2 with blk := k }).2 := by
  simp only [runBlocks] at h ⊢
  rw [handle_bind] at h ⊢
  rcases h1 : handle o (runBlocks fm K L k) s with ⟨_ | u, s1⟩
  · rw [h1] at h; simp at h
  · rw [h1] at h
    simp only at h ⊢
    refine ⟨trivial, ?_⟩
    rw [handle_bind] at h ⊢
    simp only [handle] at h ⊢
    rw [handle_bind] at h ⊢
    unfold bodyT
    rcases h2 : handle o (exec fm { blk := k, grid := L.grid } K.body (bindN (fun _ => default) 0 (paramVals K L))) { s1 with blk := k } with ⟨_ | ⟨c, vs⟩, s2⟩
    · rw [h2] at h; simp at h
    · rw [h2] at h
      simp only at h ⊢
      cases c <;> simp_all [handle, liftM, ub, handle_lift, pure]

end


theorem handle_cur_le (o : Oracle) (t : Eff α) (s : HS) (h : s.cur ≤ s.next) :
    (handle o t s).2.cur ≤ (handle o t s).2.next := by
  induction t generalizing s with
  | ret | fail => simpa [handle] using h
  | fresh k ih => simp only [handle]; exact ih _ _ (by simp [HS.fresh])
  | read a e d k ih =>
    simp only [handle]; split
    · exact h
    · exact ih _ (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d))) h
  | write a e v d k ih =>
    simp only [handle]; split
    · exact h
    · exact ih (s.pushWrite a v d) h
  | unspec k ih => simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 } h
  | order n k ih => simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 } h
  | setBlk b k ih => simp only [handle]; exact ih { s with blk := b } h
  | attr b_a k ih => simp only [handle]; exact ih { s with attr := b_a } h
  | tick k ih => simp only [handle]; exact ih _ _ h

section
variable (fm : FloatModel) (K : Kernel) (L : Launch)

theorem canon_eq (k : Nat) (b : BlockOracle) :
    Disj.canonRun fm K L k b = handle b.toOracle.canon (bodyT fm K L k) { L.initState with blk := k } := by
  unfold Disj.canonRun blockTree bodyT; rw [handle_bind]; rfl

/-- The renaming at the start of a block: the ids allocated before it are extras of run 1. -/
def r0 (n : Nat) : Ren := ⟨fun a => a - n, fun a => a < n, fun _ => False, n, 0⟩

/-- **A block of v1's sequential run and the same block run on its own** (any choices, canonical
reads) are related, for a weak kernel the renaming check accepts. -/
theorem seq_block (hm : MmaSize fm) (outs : List Bool × List Bool)
    (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs) {o : Oracle} (ho : o.read = none) (k : Nat) (sk : HS) (hal : sk.allocs = L.initState.allocs)
    (hcur : sk.cur ≤ sk.next) (hattr : sk.attr = {}) (b : BlockOracle) {c : SCtrl} {vs : List Val}
    (hA : (handle o (bodyT fm K L k) { sk with blk := k }).1 = .ok (c, vs))
    (hw : ∀ e ∈ newEvs (handle o (bodyT fm K L k) { sk with blk := k }) { sk with blk := k }, e.ord = .weak) :
    ∃ r' vs2, (Disj.canonRun fm K L k b).1 = .ok (c, vs2) ∧
      TrR r' (newEvs (handle o (bodyT fm K L k) { sk with blk := k }) { sk with blk := k })
        (Disj.canonRun fm K L k b).2.trace.toList ∧
      SRR r' (handle o (bodyT fm K L k) { sk with blk := k, cur := sk.next, trace := #[] }).2 (Disj.canonRun fm K L k b).2 ∧
      (handle o (bodyT fm K L k) { sk with blk := k }).2.attr = {} := by
  let s1 : HS := { sk with blk := k }
  let s1' : HS := { sk with blk := k, cur := sk.next, trace := #[] }
  have hag : Agree sk.trace.toList [] s1 s1' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], by simp [s1], by simp [s1']⟩
  have hsw := swap ho (bodyT fm K L k) s1 s1' hag (by
    rcases Nat.lt_or_ge sk.cur sk.next with h | h
    · exact Or.inr ⟨h, fun e he => exec_guarded o fm _ K.body _ s1 e he⟩
    · exact Or.inl (by simp [s1, s1']; omega))
  obtain ⟨hres, hag'⟩ := hsw
  obtain ⟨q, hq1, hq2⟩ := hag'.tr
  have hnew : newEvs (handle o (bodyT fm K L k) s1) s1 = q := newEvs_of hq1
  have hsrr : SRR (r0 sk.next) s1' { L.initState with blk := k } := by
    refine ⟨rfl, rfl, ?_, rfl, hattr, rfl, by simp [r0, s1', Launch.initState], ⟨by simp [r0, s1'], fun h => h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s1']; rw [hal]
    · intro a b' _ hb _ hfb; simp only [r0, s1'] at hb hfb; omega
    · intro a ha hf; simp only [r0, s1'] at ha hf; omega
    · intro i hi; simpa [r0, s1'] using hi
    · intro i hi; exact hi.elim
    · intro e he; simp [s1'] at he
    · intro e he; simp [Launch.initState] at he
    · simpa [s1', Launch.initState] using (TrR.nil : TrR (r0 sk.next) [] [])
  have hrel : RelR o b.toOracle.canon (r0 sk.next) (ORR outs.1 outs.2) (bodyT fm K L k) (bodyT fm K L k) :=
    exec_relR fm hm _ K.body _ _ _ outs ht (r0 sk.next) _ _ (LD.er_init K L (r0 sk.next))
  have h1 : handle o (bodyT fm K L k) s1' = (.ok (c, vs), (handle o (bodyT fm K L k) s1').2) := by
    rw [← hA, ← hres]
  rw [canon_eq fm K L k b]
  rcases hrel _ _ hsrr _ _ h1 with ⟨r', s2', hd, _, hdv⟩ | ⟨r', ⟨c2, vs2⟩, s2', h2, _, hr, hs'⟩
  · exfalso
    obtain ⟨l1, ex1, e1, rest, l2, ex, ht1, _, _, hx, hne, _⟩ := hdv
    obtain ⟨ps, hps, _, _, hk⟩ := hx
    have hacq := (hk (by intro h0; subst h0; exact hne (by simp [hps]))).2
    have : e1 ∈ q := by rw [← List.nil_append q, ← hq2, ht1]; simp
    rw [← hnew] at this
    rw [hw e1 this] at hacq; cases hacq
  · have hc : c = c2 := hr.1
    subst hc
    refine ⟨r', vs2, by rw [h2], ?_, by rw [h2]; exact hs', ?_⟩
    · rw [hnew, h2]; have := hs'.tr; rw [hq2] at this; simpa using this
    · rw [← hag'.attr]; exact hs'.attr1
end

/-! ### The transfer -/


/-- In a weak run 1 every run-2 position is matched (extras copy an acquire). -/
theorem all_matched {r : Ren} {T1 T2 : List Event} (h : TrR r T1 T2) (hw : ∀ e ∈ T1, e.ord = .weak) :
    ∃ f, LD.AlignF r T1 T2 f ∧ ∀ i < T2.length, ∃ i1, f i = some i1 := by
  obtain ⟨f, al, _⟩ := LD.trR_align h
  refine ⟨f, al, fun i hi => ?_⟩
  cases hf : f i with
  | some i1 => exact ⟨i1, rfl⟩
  | none =>
    exfalso
    obtain ⟨j1, hj1, hx⟩ := al.2.2.1 i hi hf
    have := hx.2.2.2.2.2.2.2.2.1
    rw [hw _ (by rw [getElem!_pos T1 j1 hj1]; exact List.getElem_mem hj1)] at this
    cases this

theorem hb_transfer {r : Ren} {e1 e1' e2 e2' : Event} (h : EvR r e1 e2) (h' : EvR r e1' e2') (hh : hb e1 e1' = true) :
    hb e2 e2' = true := by
  simp only [hb, rpo, waitsFor, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hh ⊢
  refine ⟨by rw [← h.1, ← h'.1]; exact hh.1, ?_⟩
  rw [← h.2.1]; exact h'.2.2.2.2.1.2.1 _ hh.2 h.2.2.2.2.2.2.2.2.1

theorem conflict_eq {r : Ren} {e1 e1' e2 e2' : Event} (h : EvR r e1 e2) (h' : EvR r e1' e2') :
    conflict e2 e2' = conflict e1 e1' := by
  unfold conflict; rw [← h.2.2.2.1, ← h'.2.2.2.1, ← h.2.2.1, ← h'.2.2.1]

theorem conflict_comm (a b : Event) : conflict a b = conflict b a := by
  unfold conflict
  have e : (a.addr == b.addr) = (b.addr == a.addr) := by
    cases h : a.addr == b.addr <;> cases h2 : b.addr == a.addr <;> simp_all [beq_iff_eq]
  cases ha : a.kind <;> cases hb : b.kind <;> simp [e]

/-- v1 race freedom of a weak run 1 gives race freedom of run 2. -/
theorem rf_transfer {r : Ren} {T1 T2 : List Event} (h : TrR r T1 T2) (hw : ∀ e ∈ T1, e.ord = .weak)
    (hr : RaceFree T1) : RaceFreeA T2 := by
  obtain ⟨f, al, hm⟩ := all_matched h hw
  unfold RaceFreeA
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hc
  obtain ⟨i1, hfi⟩ := hm i hi
  obtain ⟨j1, hfj⟩ := hm j hj
  obtain ⟨_, ev1, _⟩ := al.1 i i1 hi hfi
  obtain ⟨hj1, ev2, _⟩ := al.1 j j1 hj hfj
  have hlt := al.2.1 i j i1 j1 hij hj hfi hfj
  rw [← getElem!_pos T2 i hi, ← getElem!_pos T2 j hj] at hc ⊢
  have hc1 : conflict T1[i1]! T1[j1]! = true := by rw [← conflict_eq ev1 ev2]; exact hc
  rcases LD.pw_get hr hlt hj1 hc1 with h1 | h1
  · exact Or.inl (hb_transfer ev1 ev2 h1)
  · exact Or.inr (Or.inl (hb_transfer ev2 ev1 h1))


/-- **The program-level transfer from v1 to the full memory model.** A kernel the renaming check
accepts whose canonical v1 run is weak and which is defined in v1 is defined in the full model. -/
theorem disjointOK_of_v1 (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (outs : List Bool × List Bool) (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs)
    (hw : Weak.AllWeak (run fm Oracle.canonical P L).2.trace.toList) (hD : Defined fm P L) : Disj.DisjointOK fm K L := by
  have hc := (defined_iff_canonical fm P L).mp hD Oracle.canonical rfl
  have hrun : run fm Oracle.canonical P L = handle Oracle.canonical (runBlocks fm K L L.grid) L.initState := by
    unfold run program; rw [hK]
  rw [hrun] at hc hw
  obtain ⟨hok, hrf⟩ := hc
  let o := Oracle.canonical
  let S := fun k => (handle o (runBlocks fm K L k) L.initState).2
  have okk : ∀ d k, k + d = L.grid → (handle o (runBlocks fm K L k) L.initState).1 = .ok () := by
    intro d; induction d with
    | zero => intro k hk; simp at hk; subst hk; exact hok
    | succ d ih => intro k hk; exact (rb_succ fm K L k _ (ih (k + 1) (by omega))).1
  have hstep : ∀ k < L.grid, ∃ c vs, (handle o (bodyT fm K L k) { S k with blk := k }).1 = .ok (c, vs) ∧
      (c = .ret ∨ c = .next) ∧ S (k + 1) = (handle o (bodyT fm K L k) { S k with blk := k }).2 :=
    fun k hk => (rb_succ fm K L k _ (okk (L.grid - (k + 1)) (k + 1) (by omega))).2
  have hpre : ∀ d k, k + d = L.grid → (S k).trace.toList <+: (S L.grid).trace.toList := by
    intro d; induction d with
    | zero => intro k hk; simp at hk; subst hk; exact List.prefix_refl _
    | succ d ih =>
      intro k hk
      obtain ⟨c, vs, _, _, he⟩ := hstep k (by omega)
      have h1 : (S k).trace.toList <+: (S (k + 1)).trace.toList := by
        rw [he]; exact trace_prefix o _ { S k with blk := k }
      exact h1.trans (ih (k + 1) (by omega))
  let q := fun k => newEvs (handle o (bodyT fm K L k) { S k with blk := k }) { S k with blk := k }
  have hq : ∀ k < L.grid, (S (k + 1)).trace.toList = (S k).trace.toList ++ q k := by
    intro k hk; obtain ⟨c, vs, _, _, he⟩ := hstep k hk; rw [he]; exact newEvs_append o _ _
  have hinfix : ∀ k < L.grid, q k <:+: (S L.grid).trace.toList := by
    intro k hk
    obtain ⟨u, hu⟩ := hpre (L.grid - (k + 1)) (k + 1) (by omega)
    exact ⟨(S k).trace.toList, u, by rw [← hu, hq k hk]⟩
  have hqT : ∀ k < L.grid, ∀ e ∈ q k, e ∈ (S L.grid).trace.toList := fun k hk e he => (hinfix k hk).subset he
  have hweak : ∀ k < L.grid, ∀ e ∈ q k, e.ord = .weak := fun k hk e he => (hw e (hqT k hk e he)).1
  have hal : ∀ k, (S k).allocs = L.initState.allocs := fun k => handle_allocs _ _ _
  have hcur : ∀ k, (S k).cur ≤ (S k).next := fun k => handle_cur_le _ _ _ (by simp [Launch.initState])
  have hattr : ∀ k ≤ L.grid, (S k).attr = {} := by
    intro k; induction k with
    | zero => intro _; simp [S, runBlocks, handle, Launch.initState, pure]
    | succ k ih =>
      intro hk
      obtain ⟨c, vs, hA, _, he⟩ := hstep k (by omega)
      obtain ⟨_, _, _, _, _, hat⟩ := seq_block fm K L hm outs ht rfl k (S k) (hal k) (hcur k) (ih (by omega)) LockSafe.b0 hA
        (hweak k (by omega))
      show (S (k + 1)).attr = {}
      rw [he]; exact hat
  have blk : ∀ k < L.grid, ∀ b, ∃ r' c vs2, (Disj.canonRun fm K L k b).1 = .ok (c, vs2) ∧ (c = .ret ∨ c = .next) ∧
      TrR r' (q k) (Disj.canonRun fm K L k b).2.trace.toList := by
    intro k hk b
    obtain ⟨c, vs, hA, hcc, _⟩ := hstep k hk
    obtain ⟨r', vs2, h1, h2, _, _⟩ := seq_block fm K L hm outs ht rfl k (S k) (hal k) (hcur k) (hattr k (by omega)) b hA (hweak k hk)
    exact ⟨r', c, vs2, h1, hcc, h2⟩
  have qblk : ∀ k, ∀ e ∈ q k, e.blk = k := fun k e he => (nosb_blk o (exec_nosb fm _ K.body _) { S k with blk := k }).2 e he
  refine ⟨fun k hk b => ?_, fun k hk b => ?_, fun j hj k hk hjk bj bk a ha b hbm hab => ?_⟩
  · obtain ⟨_, c, vs2, h1, hcc, _⟩ := blk k hk b; exact ⟨c, vs2, h1, hcc⟩
  · obtain ⟨r', _, _, _, _, htr⟩ := blk k hk b
    exact rf_transfer htr (hweak k hk) (hrf.sublist (hinfix k hk).sublist)
  · obtain ⟨rj, _, _, _, _, htj⟩ := blk j hj bj
    obtain ⟨rk, _, _, _, _, htk⟩ := blk k hk bk
    obtain ⟨fj, alj, hmj⟩ := all_matched htj (hweak j hj)
    obtain ⟨fk, alk, hmk⟩ := all_matched htk (hweak k hk)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hbm
    obtain ⟨i1, hfi⟩ := hmj i hi
    obtain ⟨j1, hfj⟩ := hmk i' hi'
    obtain ⟨hi1, ev1, _⟩ := alj.1 i i1 hi hfi
    obtain ⟨hj1, ev2, _⟩ := alk.1 i' j1 hi' hfj
    rw [← getElem!_pos _ i hi, ← getElem!_pos _ i' hi'] at hab ⊢
    have hx : (q j)[i1]! ∈ q j := by rw [getElem!_pos _ i1 hi1]; exact List.getElem_mem hi1
    have hy : (q k)[j1]! ∈ q k := by rw [getElem!_pos _ j1 hj1]; exact List.getElem_mem hj1
    apply Classical.byContradiction
    intro hnot
    have hcf : conflict (q j)[i1]! (q k)[j1]! = true := by
      unfold conflict
      rw [ev1.2.2.2.1, ev2.2.2.2.1, ev1.2.2.1, ev2.2.2.1, hab]
      cases h1 : ((Disj.canonRun fm K L j bj).2.trace.toList)[i]!.kind <;>
        cases h2 : ((Disj.canonRun fm K L k bk).2.trace.toList)[i']!.kind <;> simp_all
    have hne : (q j)[i1]! ≠ (q k)[j1]! := fun h => hjk (by rw [← qblk j _ hx, ← qblk k _ hy, h])
    have hrel := LockSafe.pairwise_of_mem (R := fun a b => conflict a b = true → hb a b = true ∨ hb b a = true)
      (fun {x y} h hc => by rw [conflict_comm] at hc; exact (h hc).symm) hrf (hqT j hj _ hx) (hqT k hk _ hy) hne
    rcases hrel hcf with h | h <;>
      simp only [Sem.hb, rpo, Bool.and_eq_true, beq_iff_eq] at h
    · exact hjk (by rw [← qblk j _ hx, ← qblk k _ hy]; exact h.1)
    · exact hjk (by rw [← qblk j _ hx, ← qblk k _ hy]; exact h.1.symm)

theorem defined_full (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (outs : List Bool × List Bool) (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs)
    (hw : Weak.AllWeak (run fm Oracle.canonical P L).2.trace.toList) (hD : Defined fm P L) : DefinedF fm P L :=
  Disj.disjoint_defined fm K L P hK (disjointOK_of_v1 fm hm P L K hK outs ht hw hD)

/-! ### Weak kernels make weak runs -/


/-- A tree that never sets access attributes: every access it makes is weak. -/
inductive NoAT : {α : Type} → Eff α → Prop
  | ret (a : α) : NoAT (.ret a)
  | fail (e : Fail) : NoAT (Eff.fail e : Eff α)
  | fresh {k : Nat → Eff α} : (∀ n, NoAT (k n)) → NoAT (.fresh k)
  | read {a : Nat} {e : ElemTy} {d : List Nat} {k : Nat → Eff α} : (∀ v, NoAT (k v)) → NoAT (.read a e d k)
  | write {a : Nat} {e : ElemTy} {v : Nat} {d : List Nat} {k : Eff α} : NoAT k → NoAT (.write a e v d k)
  | unspec {k : Nat → Eff α} : (∀ v, NoAT (k v)) → NoAT (.unspec k)
  | order {n : Nat} {k : List Nat → Eff α} : (∀ l, NoAT (k l)) → NoAT (.order n k)
  | tick {k : Unit → Eff α} : (∀ u, NoAT (k u)) → NoAT (.tick k)
  | setBlk {b : Nat} {k : Eff α} : NoAT k → NoAT (.setBlk b k)

theorem noat_bind {t : Eff α} {f : α → Eff β} (h : NoAT t) (hf : ∀ a, NoAT (f a)) : NoAT (t >>= f) := by
  induction h with
  | ret a => exact hf a
  | fail e => exact .fail e
  | fresh _ ih => exact .fresh fun n => ih n
  | read _ ih => exact .read fun v => ih v
  | write _ ih => exact .write ih
  | unspec _ ih => exact .unspec fun v => ih v
  | order _ ih => exact .order fun l => ih l
  | tick _ ih => exact .tick fun u => ih u
  | setBlk _ ih => exact .setBlk ih

theorem noat_pure (a : α) : NoAT (pure a : Eff α) := .ret a

theorem noat_liftM (x : PM α) : NoAT (liftM x : Eff α) := by
  cases x
  · exact .fail _
  · exact .ret _

theorem noat_ite {c : Prop} [Decidable c] {a b : Eff α} (ha : NoAT a) (hb : NoAT b) : NoAT (if c then a else b) := by
  split <;> assumption

/-- **A run of an attribute-free tree from a state with no pending attributes makes only weak accesses.** -/
theorem noat_weak (o : Oracle) {t : Eff α} (h : NoAT t) : ∀ s, s.attr = {} → (handle o t s).2.attr = {} ∧
    Weak.AllWeak (newEvs (handle o t s) s) := by
  induction h with
  | ret a => intro s hs; exact ⟨hs, by simp [handle, newEvs, drop_trace_self, Weak.AllWeak]⟩
  | fail e => intro s hs; exact ⟨hs, by simp [handle, newEvs, drop_trace_self, Weak.AllWeak]⟩
  | fresh _ ih =>
    intro s hs; simp only [handle]
    have := ih s.next s.fresh hs
    exact ⟨this.1, fun e he => this.2 e (by simpa [newEvs, HS.fresh] using he)⟩
  | @read a el d k _ ih =>
    intro s hs; simp only [handle]
    split
    · exact ⟨hs, by simp [newEvs, drop_trace_self, Weak.AllWeak]⟩
    · have := ih (o.answer s (s.readEv a d)) (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d))) rfl
      refine ⟨this.1, fun e he => ?_⟩
      rw [newEvs_push o _ s { s.readEv a d with val := o.answer s (s.readEv a d) } _ (by simp [HS.pushRead])] at he
      rcases List.mem_cons.mp he with rfl | he
      · simp [HS.readEv, HS.event, hs]
      · exact this.2 e he
  | @write a el v d k _ ih =>
    intro s hs; simp only [handle]
    split
    · exact ⟨hs, by simp [newEvs, drop_trace_self, Weak.AllWeak]⟩
    · have := ih (s.pushWrite a v d) rfl
      refine ⟨this.1, fun e he => ?_⟩
      rw [newEvs_push o _ s (s.event .write a v d) _ (by simp [HS.pushWrite])] at he
      rcases List.mem_cons.mp he with rfl | he
      · simp [HS.event, hs]
      · exact this.2 e he
  | unspec _ ih =>
    intro s hs; simp only [handle]
    exact ih _ { s with nunspec := s.nunspec + 1 } hs
  | order _ ih =>
    intro s hs; simp only [handle]
    exact ih _ { s with nreduce := s.nreduce + 1 } hs
  | tick _ ih => intro s hs; simp only [handle]; exact ih () s hs
  | setBlk _ ih =>
    intro s hs; simp only [handle]
    exact ih { s with blk := _ } hs


set_option hygiene false in
macro "noat" : tactic => `(tactic| repeat (first
  | exact noat_pure _ | exact NoAT.ret _ | exact noat_liftM _ | exact NoAT.fail _ | assumption | exact ih _
  | (refine noat_bind ?_ (fun _ => ?_)) | (refine noat_ite ?_ ?_)
  | (refine NoAT.fresh (fun _ => ?_)) | (refine NoAT.read (fun _ => ?_)) | (refine NoAT.write ?_)
  | (refine NoAT.unspec (fun _ => ?_)) | (refine NoAT.order (fun _ => ?_)) | (refine NoAT.tick (fun _ => ?_))
  | split | (simp only [rd, wr, freshInst, unspecValue])))

theorem storeLanes_noat p v m pe deps : ∀ is, NoAT (storeLanes p v m pe deps is) := by
  intro is; induction is with
  | nil => exact noat_pure _
  | cons i is ih => simp only [storeLanes, storeLane]; noat
theorem loadPtrLanes_noat p m pad pe deps : ∀ is acc, NoAT (loadPtrLanes p m pad pe deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact noat_pure _
  | cons i is ih => intro acc; simp only [loadPtrLanes]; noat
theorem loadViewLanes_noat e pad deps : ∀ is acc, NoAT (loadViewLanes e pad deps is acc) := by
  intro is; induction is with
  | nil => intro acc; exact noat_pure _
  | cons i is ih => intro acc; simp only [loadViewLanes]; noat
theorem storeViewLanes_noat v addrs e deps : ∀ is, NoAT (storeViewLanes v addrs e deps is) := by
  intro is; induction is with
  | nil => exact noat_pure _
  | cons i is ih => simp only [storeViewLanes]; noat

theorem loadPtrStep_noat oty p ms pads ds : NoAT (loadPtrStep oty p ms pads ds) := by
  unfold loadPtrStep; refine noat_bind (noat_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _, _⟩
  exact noat_bind (.fresh fun _ => .ret _) fun _ => noat_bind (loadPtrLanes_noat _ _ _ _ _ _ _) fun _ => noat_pure _
theorem storeStep_noat p v ms ds : NoAT (storeStep p v ms ds) := by
  unfold storeStep; refine noat_bind (noat_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact noat_bind (noat_liftM _) fun _ => noat_bind (.fresh fun _ => .ret _) fun _ =>
    noat_bind (storeLanes_noat _ _ _ _ _ _) fun _ => noat_pure _
theorem loadViewStep_noat oty inb vs idxs ds : NoAT (loadViewStep oty inb vs idxs ds) := by
  unfold loadViewStep; refine noat_bind (noat_liftM _) fun r => ?_; rcases r with ⟨_, _, _, _, _⟩
  exact noat_bind (.fresh fun _ => .ret _) fun _ => noat_bind (loadViewLanes_noat _ _ _ _ _) fun _ => noat_pure _
theorem storeViewStep_noat inb v vs idxs ds : NoAT (storeViewStep inb v vs idxs ds) := by
  unfold storeViewStep; refine noat_bind (noat_liftM _) fun r => ?_; rcases r with ⟨_, _, _⟩
  exact noat_bind (noat_liftM _) fun _ => noat_bind (.fresh fun _ => .ret _) fun _ =>
    noat_bind (storeViewLanes_noat _ _ _ _ _) fun _ => noat_pure _

/-- A weak memory operation: a load or store with no ordering attributes. -/
def memW (op : Op) : Bool :=
  op.short != "atomic_cas_tko" && op.short != "atomic_rmw_tko" && op.short != "atomic_red_view_tko" && isWeakOp op

set_option maxHeartbeats 2000000 in
theorem memStep_noat (fm : FloatModel) (op : Op) (vals : List Val) (h : memW op = true) : NoAT (memStep fm op vals) := by
  simp only [memW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hw⟩ := h
  unfold memStep
  dsimp only
  split
  · rw [if_pos hw]; exact loadPtrStep_noat _ _ _ _ _
  · rw [if_pos hw]; exact storeStep_noat _ _ _ _
  · rw [if_pos hw]; exact loadViewStep_noat _ _ _ _ _
  · rw [if_pos hw]; exact storeViewStep_noat _ _ _ _ _
  · rename_i heq; exact absurd heq h1
  · rename_i heq; exact absurd heq h2
  · rename_i heq; exact absurd heq h3
  · exact noat_liftM _

/-- Every memory operation of the tree is a weak load or store. -/
def weakT : STree → Bool
  | .done _ _ => true
  | .pure _ _ _ _ k => weakT k
  | .mem s _ _ _ k => memW s.toOp && weakT k
  | .bid _ _ k => weakT k
  | .mov _ _ k => weakT k
  | .ite _ t e => weakT t && weakT e
  | .loop _ _ _ _ _ _ body _ _ k => weakT body && weakT k
  | .wloop _ _ body _ _ k => weakT body && weakT k
  | .red _ _ _ body _ k => weakT body && weakT k

theorem loopIter_noat (body : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hb : ∀ i cs, NoAT (body i cs)) : ∀ N iv cs, NoAT (loopIter body stp hi maxv N iv cs) := by
  intro N
  induction N with
  | zero => intro _ _; exact noat_pure _
  | succ N ih =>
    intro iv cs
    simp only [loopIter]
    refine noat_ite (noat_pure _) (.tick fun _ => noat_bind (hb iv cs) fun ⟨c, vs⟩ => ?_)
    cases c with
    | cont =>
      simp only
      exact noat_ite (noat_bind (noat_liftM _) fun _ => ih _ _) (ih _ _)
    | _ => exact noat_liftM _

theorem loopWhile_noat (body : List Val → M (SCtrl × List Val)) (hb : ∀ cs, NoAT (body cs)) :
    ∀ N cs, NoAT (loopWhile body N cs) := by
  intro N
  induction N with
  | zero => intro _; exact .fail _
  | succ N ih =>
    intro cs
    simp only [loopWhile]
    refine .tick fun _ => noat_bind (hb cs) fun ⟨c, vs⟩ => ?_
    cases c with
    | cont => exact ih _
    | brk => exact noat_pure _
    | ret => exact noat_pure _
    | _ => exact noat_liftM _

theorem combFold_noat (comb : List Val → M (SCtrl × List Val)) (hb : ∀ xs, NoAT (comb xs)) :
    ∀ es accs, NoAT (combFold comb es accs) := by
  intro es
  induction es with
  | nil => intro _; exact noat_pure _
  | cons e es ih =>
    intro accs
    simp only [combFold]
    refine noat_bind (hb _) fun ⟨c, vs⟩ => ?_
    cases c with
    | yld => exact ih _
    | _ => exact noat_liftM _

theorem mapE_noat {α β : Type} (f : α → M β) (hb : ∀ x, NoAT (f x)) : ∀ xs, NoAT (mapE f xs) := by
  intro xs
  induction xs with
  | nil => exact noat_pure _
  | cons x xs ih =>
    simp only [mapE]
    exact noat_bind (hb x) fun _ => noat_bind ih fun _ => noat_pure _

theorem reduceRun_noat (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoAT (comb xs)) : NoAT (reduceRun op vals comb) := by
  simp only [reduceRun]
  exact noat_bind (.order fun _ => .ret _) fun _ => noat_bind (mapE_noat _ (fun _ => combFold_noat comb hb _ _) _)
    fun _ => noat_pure _

theorem scanRun_noat (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoAT (comb xs)) : NoAT (scanRun op vals comb) := by
  simp only [scanRun]
  exact noat_bind (.order fun _ => .ret _) fun _ => noat_bind (mapE_noat _ (fun _ => combFold_noat comb hb _ _) _)
    fun _ => noat_pure _

theorem redRun_noat (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val))
    (hb : ∀ xs, NoAT (comb xs)) : NoAT (redRun op vals comb) := by
  unfold redRun; split
  · exact scanRun_noat op vals comb hb
  · exact reduceRun_noat op vals comb hb

/-- **A tree of weak loads and stores executes without access attributes.** -/
theorem exec_noat (fm : FloatModel) (cx : Ctx) : ∀ (t : STree), weakT t = true → ∀ (ν : AEnv), NoAT (exec fm cx t ν) := by
  intro t
  induction t with
  | done c vs => intro _ ν; exact noat_pure _
  | bid g res k ih => intro h ν; exact ih h _
  | mov srcs res k ih => intro h ν; exact ih h _
  | pure s args res n k ih =>
    intro h ν
    simp only [exec]
    split
    · exact noat_ite (ih h _) (.fail _)
    · exact .fail _
  | mem s args res n k ih =>
    intro h ν
    simp only [weakT, Bool.and_eq_true] at h
    simp only [exec]
    exact noat_bind (memStep_noat fm _ _ h.1) fun _ => noat_ite (ih h.2 _) (noat_liftM _)
  | ite c t e iht ihe =>
    intro h ν
    simp only [weakT, Bool.and_eq_true] at h
    simp only [exec]
    refine noat_bind (noat_liftM _) fun _ => noat_bind (noat_liftM _) fun b => ?_
    cases b % 2 == 1
    · exact ihe h.2 _
    · exact iht h.1 _
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro h ν
    simp only [weakT, Bool.and_eq_true] at h
    simp only [exec]
    refine noat_bind (noat_liftM _) fun ⟨e, lo, hi, stp, maxv, bound⟩ => ?_
    exact noat_bind (loopIter_noat _ stp hi maxv (fun i cs => noat_ite (ihb h.1 _) (.fail _)) _ _ _)
      fun _ => noat_ite (ihk h.2 _) (.fail _)
  | wloop init bargs body res n k ihb ihk =>
    intro h ν
    simp only [weakT, Bool.and_eq_true] at h
    simp only [exec]
    refine noat_bind (loopWhile_noat _ (fun cs => noat_ite (ihb h.1 _) (.fail _)) _ _) fun r => ?_
    cases r with
    | none => exact noat_pure _
    | some vs => exact noat_ite (ihk h.2 _) (.fail _)
  | red s args bargs body res k ihb ihk =>
    intro h ν
    simp only [weakT, Bool.and_eq_true] at h
    simp only [exec]
    exact noat_bind (redRun_noat _ _ _ (fun xs => noat_ite (ihb h.1 _) (.fail _)))
      fun _ => noat_ite (ihk h.2 _) (.fail _)

theorem runBlocks_noat (fm : FloatModel) (K : Kernel) (L : Launch) (h : weakT K.body = true) :
    ∀ n, NoAT (runBlocks fm K L n) := by
  intro n
  induction n with
  | zero => exact noat_pure _
  | succ n ih =>
    simp only [runBlocks]
    refine noat_bind ih fun _ => noat_bind (.setBlk (.ret _)) fun _ => noat_bind (exec_noat fm _ _ h _) fun ⟨c, _⟩ => ?_
    cases c <;> first | exact noat_pure _ | exact noat_liftM _

/-- **v1 runs of a weak kernel are weak.** -/
theorem run_weak (fm : FloatModel) (o : Oracle) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (h : weakT K.body = true) : Weak.AllWeak (run fm o P L).2.trace.toList := by
  unfold run program; rw [hK]
  have := (noat_weak o (runBlocks_noat fm K L h L.grid) L.initState rfl).2
  simpa [newEvs, Launch.initState] using this


/-- The decidable side conditions of the transfer: the renaming check and weak memory operations. -/
def transferB (P : Op) : Bool :=
  match elabKernel P with
  | none => false
  | some K => (tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none)).isSome && weakT K.body

/-- **v1 definedness carries over to the full memory model** for every kernel that passes
`transferB`: a v1 certificate of `Defined` is a full-model certificate of `DefinedF`. -/
theorem defined_full_of (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (h : transferB P = true)
    (hD : Defined fm P L) : DefinedF fm P L := by
  unfold transferB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨outs, ht⟩, hw⟩ := h
    exact defined_full fm hm P L K hK outs ht (run_weak fm _ P L K hK hw) hD

/-- A full-model certificate: refinement in the full model for every float model, and a launch the
contract admits on which the source is defined in the full model. -/
def TIVVerifiedF (P Q : Op) (C : Launch → Prop) : Prop :=
  (∀ fm, RefinesF fm P Q C) ∧ ∃ L, C L ∧ DefinedF execModel P L

/-- **Every v1 certificate is a full-model certificate** for a source that passes `transferB`. -/
theorem verified_full (P Q : Op) (C : Launch → Prop) (hv : TIVVerified P Q C) (hc : Check.check P Q = true)
    (h : transferB P = true) : TIVVerifiedF P Q C := by
  obtain ⟨_, L, hL, hD⟩ := hv
  exact ⟨fun fm => check_refinesF fm P Q hc C, L, hL, defined_full_of execModel execModel_mmaSize P L h hD⟩

end TIV.Meta.V1
