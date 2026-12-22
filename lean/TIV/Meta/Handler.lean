/-
Handler-level meta-theory: invariants of `handle`, determinism (§4.4), and legality of the
happens-before oracle. Every statement quantifies over an arbitrary effect tree, so it holds for
every program.
-/
import Std.Data.HashMap.Lemmas
import TIV.Sem.Eff
import TIV.Meta.Trace

namespace TIV.Meta

open TIV.Sem

/-- Handler invariant: the memory map is the sequential value of the trace, every event's
dependencies are earlier instances, and instance ids are monotone along the trace. -/
def Good (s : HS) : Prop :=
  (∀ x, s.mem.getD x (s.init x) = seqValue s.trace.toList s.init x) ∧
  (∀ e ∈ s.trace.toList, e.inst ≤ s.cur ∧ ∀ d ∈ e.deps, d < e.inst) ∧
  s.cur ≤ s.next ∧
  s.trace.toList.Pairwise (fun a b => a.inst ≤ b.inst)

theorem good_initial (A : Array Alloc) : Good { allocs := A } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; simp [seqValue, HS.init]
  · simp
  · simp
  · simp

theorem event_deps (s : HS) (k : Kind) (a v : Nat) (deps : List Nat) :
    ∀ d ∈ (s.event k a v deps).deps, d < (s.event k a v deps).inst := by
  intro d hd; simp [HS.event, List.mem_filter] at hd ⊢; exact hd.2

/-- Pushing an event of the current instance preserves `Good`, given the memory equation. -/
theorem good_push (s : HS) (e : Event) (mem : Std.HashMap Nat Nat) (hg : Good s)
    (hi : e.inst = s.cur) (hd : ∀ d ∈ e.deps, d < e.inst)
    (hm : ∀ x, mem.getD x (s.init x) = seqValue (s.trace.toList ++ [e]) s.init x) :
    Good { s with mem := mem, trace := s.trace.push e } := by
  obtain ⟨_, h2, h3, h4⟩ := hg
  refine ⟨?_, ?_, h3, ?_⟩
  · intro x; simpa [HS.init] using hm x
  · intro e' he'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | he'
    · exact h2 e' he'
    · subst he'; exact ⟨by simp [hi], hd⟩
  · simp only [Array.toList_push]
    rw [List.pairwise_append]
    refine ⟨h4, by simp, ?_⟩
    intro a ha b hb
    simp at hb; subst hb
    rw [hi]; exact (h2 a ha).1

theorem handle_allocs (o : Oracle) (t : Eff α) (s : HS) : (handle o t s).2.allocs = s.allocs := by
  induction t generalizing s with
  | ret | fail => simp [handle]
  | fresh k ih => simp only [handle]; rw [ih]; rfl
  | read a e d k ih =>
    simp only [handle]; split
    · rfl
    · rw [ih]; rfl
  | write a e v d k ih =>
    simp only [handle]; split
    · rfl
    · rw [ih]; rfl
  | unspec k ih => simp only [handle]; rw [ih]
  | order n k ih => simp only [handle]; rw [ih]
  | setBlk b k ih => simp only [handle]; rw [ih]
  | attr b_a k ih => simp only [handle]; rw [ih]
  | tick k ih => simp only [handle]; rw [ih]

theorem handle_init (o : Oracle) (t : Eff α) (s : HS) : (handle o t s).2.init = s.init := by
  simp [HS.init, handle_allocs]

theorem handle_ext (o : Oracle) (t : Eff α) (s : HS) :
    ∃ q, (handle o t s).2.trace.toList = s.trace.toList ++ q := by
  induction t generalizing s with
  | ret | fail => exact ⟨[], by simp [handle]⟩
  | fresh k ih => simp only [handle]; exact ih _ _
  | read a e d k ih =>
    simp only [handle]; split
    · exact ⟨[], by simp⟩
    · obtain ⟨q, hq⟩ := ih _ _
      exact ⟨{ s.readEv a d with val := o.answer s (s.readEv a d) } :: q, by rw [hq]; simp [HS.pushRead]⟩
  | write a e v d k ih =>
    simp only [handle]; split
    · exact ⟨[], by simp⟩
    · obtain ⟨q, hq⟩ := ih _
      exact ⟨s.event .write a v d :: q, by rw [hq]; simp [HS.pushWrite]⟩
  | unspec k ih => simp only [handle]; exact ih _ _
  | order n k ih => simp only [handle]; exact ih _ _
  | setBlk b k ih => simp only [handle]; exact ih _
  | attr b_a k ih => simp only [handle]; exact ih _
  | tick k ih => simp only [handle]; exact ih _ _

theorem good_fresh (s : HS) (hg : Good s) : Good s.fresh := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨h1, ?_, by simp [HS.fresh], h4⟩
  intro e he; exact ⟨Nat.le_trans (h2 e he).1 h3, (h2 e he).2⟩

theorem good_read (s : HS) (hg : Good s) (a v : Nat) (deps : List Nat) :
    Good (s.pushRead (s.readEv a deps) v) := by
  have := good_push s { s.readEv a deps with val := v } s.mem hg (by simp [HS.readEv, HS.event])
    (event_deps s .read a _ deps) (by
      intro x; rw [seqValue_append_read _ _ _ _ (by simp [HS.readEv, HS.event])]; exact hg.1 x)
  exact this

theorem good_write (s : HS) (hg : Good s) (a v : Nat) (deps : List Nat) :
    Good (s.pushWrite a v deps) := by
  refine good_push s (s.event .write a v deps) (s.mem.insert a v) hg (by simp [HS.event]) (event_deps s .write a v deps) ?_
  intro x
  rw [seqValue_append_write _ _ _ _ (by simp [HS.event]), Std.HashMap.getD_insert]
  simp only [HS.event, beq_iff_eq]
  split <;> simp_all [hg.1 x]

theorem good_final (o : Oracle) (t : Eff α) (s : HS) (hg : Good s) : Good (handle o t s).2 := by
  induction t generalizing s with
  | ret | fail => simpa [handle]
  | fresh k ih => simp only [handle]; exact ih _ _ (good_fresh s hg)
  | read a e d k ih =>
    simp only [handle]; split
    · exact hg
    · exact ih _ _ (good_read s hg _ _ _)
  | write a e v d k ih =>
    simp only [handle]; split
    · exact hg
    · exact ih _ (good_write s hg _ _ _)
  | unspec k ih => simp only [handle]; exact ih _ _ hg
  | order n k ih => simp only [handle]; exact ih _ _ hg
  | setBlk b k ih => simp only [handle]; exact ih _ hg
  | attr b_a k ih => simp only [handle]; exact ih _ hg
  | tick k ih => simp only [handle]; exact ih _ _ hg

/-- Handler traces never order an event before one it waits for. -/
theorem hbOrder_of_good (s : HS) (hg : Good s) : HbOrder s.trace.toList := by
  obtain ⟨_, h2, _, h4⟩ := hg
  refine h4.imp_of_mem ?_
  intro a b ha _ hab
  simp only [hb, rpo, waitsFor, Bool.and_eq_false_iff, List.elem_eq_mem, decide_eq_false_iff_not]
  right; intro hm
  have := (h2 a ha).2 _ hm
  omega

/-- Restricted program order implies program order in handler traces: an event that another waits
for has an earlier instance id. -/
theorem hb_inst_lt (s : HS) (hg : Good s) (a b : Event) (hb' : b ∈ s.trace.toList) (h : hb a b = true) :
    a.inst < b.inst := by
  simp only [hb, rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  exact (hg.2.1 b hb').2 _ h.2

/-! ### Determinism (spec §4.4) -/

theorem pushRead_trace (s : HS) (e : Event) (v : Nat) :
    (s.pushRead e v).trace.toList = s.trace.toList ++ [{ e with val := v }] := by
  simp [HS.pushRead]

/-- A read whose oracle answer differs from the canonical value cannot occur in a legal execution
whose trace, or whose canonical counterpart's trace, is race-free. -/
theorem read_forced (o : Oracle) (k : Nat → Eff α) (s : HS) (hg : Good s) (a v : Nat) (deps : List Nat)
    (hl : ConsistentRF (handle o (k v) (s.pushRead (s.readEv a deps) v)).2.trace.toList s.init)
    (hr : RaceFree (handle o (k v) (s.pushRead (s.readEv a deps) v)).2.trace.toList ∨
          RaceFree (handle o.canon (k (s.readEv a deps).val)
            (s.pushRead (s.readEv a deps) (s.readEv a deps).val)).2.trace.toList) :
    v = (s.readEv a deps).val := by
  have hg1 := good_read s hg a v deps
  obtain ⟨q, hq⟩ := handle_ext o (k v) (s.pushRead (s.readEv a deps) v)
  have hgf := good_final o (k v) _ hg1
  rw [pushRead_trace, List.append_assoc, List.singleton_append] at hq
  have hdeps : ∀ e ∈ s.trace.toList ++ { s.readEv a deps with val := v } :: q, ∀ d ∈ e.deps, d < e.inst := by
    intro e he; rw [← hq] at he; exact (hgf.2.1 e he).2
  have hmono : (s.trace.toList ++ { s.readEv a deps with val := v } :: q).Pairwise (fun a b => a.inst ≤ b.inst) := by
    rw [← hq]; exact hgf.2.2.2
  have hval : v = expectedRead (s.trace.toList ++ { s.readEv a deps with val := v } :: q) s.init
      { s.readEv a deps with val := v } := by
    have := hl { s.readEv a deps with val := v } (by rw [hq]; simp)
    rw [hq] at this; exact this (by simp [HS.readEv, HS.event])
  have hkey : expectedRead (s.trace.toList ++ { s.readEv a deps with val := v } :: q) s.init
      { s.readEv a deps with val := v } = seqValue s.trace.toList s.init a := by
    rcases hr with hr | hr
    · rw [hq] at hr
      have := expectedRead_eq_seqValue s.trace.toList q q _ _ s.init (by simp [HS.readEv, HS.event])
        rfl rfl rfl rfl hdeps hmono hr
      simpa [HS.readEv, HS.event] using this
    · obtain ⟨q', hq'⟩ := handle_ext o.canon (k (s.readEv a deps).val)
        (s.pushRead (s.readEv a deps) (s.readEv a deps).val)
      rw [pushRead_trace, List.append_assoc, List.singleton_append] at hq'
      rw [hq'] at hr
      have := expectedRead_eq_seqValue s.trace.toList q q' { s.readEv a deps with val := v }
        { s.readEv a deps with val := (s.readEv a deps).val } s.init
        (by simp [HS.readEv, HS.event]) rfl rfl rfl rfl hdeps hmono hr
      simpa [HS.readEv, HS.event] using this
  rw [hval, hkey, ← hg.1 a]; rfl

theorem canon_answer (o : Oracle) (s : HS) (e : Event) : o.canon.answer s e = e.val := rfl

/-- **Determinism lemma.** For a legal execution whose trace, or whose canonical counterpart's
trace, is race-free, the oracle's read answers are forced: the execution equals the canonical one
with the same unspecified values and reduction orders. -/
theorem determinism (o : Oracle) (t : Eff α) (s : HS) (hg : Good s)
    (hl : ConsistentRF (handle o t s).2.trace.toList s.init)
    (hr : RaceFree (handle o t s).2.trace.toList ∨ RaceFree (handle o.canon t s).2.trace.toList) :
    handle o t s = handle o.canon t s := by
  induction t generalizing s with
  | ret | fail => simp [handle]
  | fresh k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ _ (good_fresh s hg) hl hr
  | read a e d k ih =>
    simp only [handle] at hl hr ⊢
    split
    · rfl
    · rename_i hacc
      simp only [hacc, canon_answer] at hl hr ⊢
      generalize o.answer s (s.readEv a d) = v at hl hr ⊢
      have hvv := read_forced o k s hg a v d hl hr
      subst hvv
      exact ih _ _ (good_read s hg a _ d) hl hr
  | write a e v d k ih =>
    simp only [handle] at hl hr ⊢
    split
    · rfl
    · rename_i hacc
      simp only [hacc] at hl hr
      exact ih _ (good_write s hg a v d) hl hr
  | unspec k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ _ hg hl hr
  | order n k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ _ hg hl hr
  | setBlk b k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ hg hl hr
  | attr b_a k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ hg hl hr
  | tick k ih =>
    simp only [handle] at hl hr ⊢
    exact ih _ _ hg hl hr

/-! ### The happens-before oracle yields legal executions -/

/-- Answer each read with the value MD-17 requires given the trace so far. -/
def hbOracle (init : Nat → Nat) (o : Oracle) : Oracle :=
  { o with read := some fun p r => expectedRead p init r }

theorem canon_hbOracle (init : Nat → Nat) (o : Oracle) (h : o.read = none) : (hbOracle init o).canon = o := by
  cases o; simp_all [Oracle.canon, hbOracle]

theorem expectedRead_append_of_not (p : List Event) (x e : Event) (init : Nat → Nat)
    (h : (isWriteTo e.addr x && hb x e) = false) :
    expectedRead (p ++ [x]) init e = expectedRead p init e := by
  simp [expectedRead, List.filter_append, h]

theorem consistent_push_read (p : List Event) (x : Event) (init : Nat → Nat) (hc : ConsistentRF p init)
    (hk : x.kind = .read) (hv : x.val = expectedRead p init x) : ConsistentRF (p ++ [x]) init := by
  intro e he hek
  have hne : (isWriteTo e.addr x && hb x e) = false := by simp [isWriteTo_read hk]
  rw [expectedRead_append_of_not p x e init hne]
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · exact hc e he hek
  · subst he; exact hv

theorem consistent_push_write (p : List Event) (x : Event) (init : Nat → Nat) (hc : ConsistentRF p init)
    (hk : x.kind = .write) (hno : ∀ e ∈ p, hb x e = false) : ConsistentRF (p ++ [x]) init := by
  intro e he hek
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · have hne : (isWriteTo e.addr x && hb x e) = false := by simp [hno e he]
    rw [expectedRead_append_of_not p x e init hne]; exact hc e he hek
  · subst he; rw [hk] at hek; contradiction

theorem hbOracle_legal (o : Oracle) (t : Eff α) (s : HS) (hg : Good s) (hc : ConsistentRF s.trace.toList s.init) :
    ConsistentRF (handle (hbOracle s.init o) t s).2.trace.toList s.init := by
  induction t generalizing s with
  | ret | fail => simpa [handle]
  | fresh k ih => simp only [handle]; exact ih _ _ (good_fresh s hg) hc
  | read a e d k ih =>
    simp only [handle]; split
    · exact hc
    · apply ih _ _ (good_read s hg _ _ _)
      show ConsistentRF (s.pushRead _ _).trace.toList s.init
      rw [pushRead_trace]
      apply consistent_push_read _ _ _ hc (by simp [HS.readEv, HS.event])
      simp only [Oracle.answer, hbOracle, HS.readEv, HS.event]; rfl
  | write a e v d k ih =>
    simp only [handle]; split
    · exact hc
    · apply ih _ (good_write s hg _ _ _)
      show ConsistentRF (s.pushWrite a v d).trace.toList s.init
      simp only [HS.pushWrite, Array.toList_push]
      apply consistent_push_write _ _ _ hc (by simp [HS.event])
      intro e he
      simp only [hb, rpo, waitsFor, Bool.and_eq_false_iff, List.elem_eq_mem, decide_eq_false_iff_not, HS.event]
      right; intro hm
      have h1 := (hg.2.1 e he).2 _ hm
      have h2 := (hg.2.1 e he).1
      omega
  | unspec k ih => simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 } hg hc
  | order n k ih => simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 } hg hc
  | setBlk b k ih => simp only [handle]; exact ih { s with blk := b } hg hc
  | attr b_a k ih => simp only [handle]; exact ih { s with attr := b_a } hg hc
  | tick k ih => simp only [handle]; exact ih _ _ hg hc

end TIV.Meta
