/-
Deviation from the canonical run.

Two runs of one effect tree from one state, one with any oracle and one canonical (each read returns
the current memory value), are equal, or their traces share a prefix up to a read that differs only
in its value. This needs the canonical run to make no unspecified-value or reduction-order choice:
those are the only other oracle answers, and the runs would split there without a deviating read.
-/
import TIV.Meta.TokClosed

namespace TIV.Meta.Dev

open TIV TIV.Sem TIV.Meta

variable (o : Oracle)

theorem nunspec_mono (t : Eff α) : ∀ (s : HS), s.nunspec ≤ (handle o t s).2.nunspec := by
  induction t with
  | ret a => intro s; simp [handle]
  | fail e => intro s; simp [handle]
  | fresh k ih => intro s; simp only [handle]; exact ih _ s.fresh
  | read addr e deps k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih _ (s.pushRead (s.readEv addr deps) (o.answer s (s.readEv addr deps)))
  | write addr e v deps k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih (s.pushWrite addr v deps)
  | unspec k ih => intro s; simp only [handle]; have := ih (o.unspec s.nunspec) { s with nunspec := s.nunspec + 1 }; simp at this; omega
  | order n k ih => intro s; simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 }
  | setBlk b k ih => intro s; simp only [handle]; exact ih { s with blk := b }
  | attr a k ih => intro s; simp only [handle]; exact ih { s with attr := a }
  | tick k ih => intro s; simp only [handle]; exact ih () s

theorem nreduce_mono (t : Eff α) : ∀ (s : HS), s.nreduce ≤ (handle o t s).2.nreduce := by
  induction t with
  | ret a => intro s; simp [handle]
  | fail e => intro s; simp [handle]
  | fresh k ih => intro s; simp only [handle]; exact ih _ s.fresh
  | read addr e deps k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih _ (s.pushRead (s.readEv addr deps) (o.answer s (s.readEv addr deps)))
  | write addr e v deps k ih =>
    intro s; simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih (s.pushWrite addr v deps)
  | unspec k ih => intro s; simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 }
  | order n k ih => intro s; simp only [handle]; have := ih (o.orderOf s.nreduce n) { s with nreduce := s.nreduce + 1 }; simp at this; omega
  | setBlk b k ih => intro s; simp only [handle]; exact ih { s with blk := b }
  | attr a k ih => intro s; simp only [handle]; exact ih { s with attr := a }
  | tick k ih => intro s; simp only [handle]; exact ih () s

/-- The canonical run makes no unspecified-value or order choice. -/
def NoChoice (t : Eff α) (s : HS) : Prop :=
  (handle Oracle.canonical t s).2.nunspec = s.nunspec ∧ (handle Oracle.canonical t s).2.nreduce = s.nreduce

/-- A deviation: both traces extend `s`'s by a common `p`, then a read `e` in `o`'s run whose value
differs from the canonical run's read at the same position (same event otherwise). -/
def Deviates (s : HS) (rR rC : Except Fail α × HS) : Prop :=
  ∃ (p : List Event) (e : Event) (c : Nat), e.kind = .read ∧ e.val ≠ c ∧
    c = seqValue (s.trace.toList ++ p) s.init e.addr ∧
    (∃ qR, rR.2.trace.toList = s.trace.toList ++ p ++ e :: qR) ∧
    (∃ qC, rC.2.trace.toList = s.trace.toList ++ p ++ { e with val := c } :: qC)

theorem deviates_app {s s1 : HS} {xs : List Event} {rR rC : Except Fail α × HS} (h : Deviates s1 rR rC)
    (h1 : s1.trace.toList = s.trace.toList ++ xs) (hi : s1.init = s.init) : Deviates s rR rC := by
  obtain ⟨p, e, c, hk, hv, hc, ⟨qR, hR⟩, ⟨qC, hC⟩⟩ := h
  refine ⟨xs ++ p, e, c, hk, hv, by rw [hc, h1, hi]; simp, ⟨qR, by rw [hR, h1]; simp⟩, ⟨qC, by rw [hC, h1]; simp⟩⟩

theorem deviates_cons {s s1 : HS} {x : Event} {rR rC : Except Fail α × HS} (h : Deviates s1 rR rC)
    (h1 : s1.trace.toList = s.trace.toList ++ [x]) (hi : s1.init = s.init) : Deviates s rR rC :=
  deviates_app h h1 hi

theorem deviates_same {s s1 : HS} {rR rC : Except Fail α × HS} (h : Deviates s1 rR rC) (h1 : s1.trace = s.trace)
    (hi : s1.init = s.init) : Deviates s rR rC := deviates_app (xs := []) h (by rw [h1]; simp) hi

theorem trace_push_toList (s : HS) (x : Event) : (s.trace.push x).toList = s.trace.toList ++ [x] := by simp

/-- **The deviation lemma.** A run equals its canonical-read counterpart (`o.canon`: the same
unspecified values and reduction orders, reads from memory), or the two share their traces up to a
read whose value differs. -/
theorem deviation (t : Eff α) : ∀ (s : HS), Good s →
    handle o t s = handle o.canon t s ∨ Deviates s (handle o t s) (handle o.canon t s) := by
  induction t with
  | ret a => intro s _; exact Or.inl rfl
  | fail e => intro s _; exact Or.inl rfl
  | fresh k ih =>
    intro s hg
    simp only [handle]
    rcases ih _ _ (good_fresh s hg) with h | h
    · exact Or.inl h
    · exact Or.inr (deviates_same (h := h) rfl rfl)
  | read addr el deps k ih =>
    intro s hg
    simp only [handle]
    cases hacc : access s.allocs addr el false with
    | some _ => simp [hacc]
    | none =>
      simp only [hacc]
      by_cases ha : o.answer s (s.readEv addr deps) = o.canon.answer s (s.readEv addr deps)
      · rw [ha]
        rcases ih _ _ (good_read s hg _ _ _) with h | h
        · exact Or.inl h
        · exact Or.inr (deviates_cons (x := { s.readEv addr deps with val := o.canon.answer s (s.readEv addr deps) })
            (h := h) (h1 := by simp [HS.pushRead]) (hi := rfl))
      · refine Or.inr ⟨[], { s.readEv addr deps with val := o.answer s (s.readEv addr deps) },
          o.canon.answer s (s.readEv addr deps), by simp [HS.readEv, HS.event], ha, ?_, ?_, ?_⟩
        · simp only [List.append_nil, HS.readEv, HS.event, Oracle.answer, Oracle.canon]
          exact hg.1 addr
        · obtain ⟨q, hq⟩ := handle_ext o (k (o.answer s (s.readEv addr deps)))
            (s.pushRead (s.readEv addr deps) (o.answer s (s.readEv addr deps)))
          exact ⟨q, by rw [hq]; simp [HS.pushRead]⟩
        · obtain ⟨q, hq⟩ := handle_ext o.canon (k (o.canon.answer s (s.readEv addr deps)))
            (s.pushRead (s.readEv addr deps) (o.canon.answer s (s.readEv addr deps)))
          exact ⟨q, by rw [hq]; simp [HS.pushRead]⟩
  | write addr el v deps k ih =>
    intro s hg
    simp only [handle]
    cases hacc : access s.allocs addr el true with
    | some _ => simp [hacc]
    | none =>
      simp only [hacc]
      rcases ih _ (good_write s hg _ _ _) with h | h
      · exact Or.inl h
      · exact Or.inr (deviates_cons (x := s.event .write addr v deps) (h := h) (h1 := by simp [HS.pushWrite]) (hi := rfl))
  | unspec k ih =>
    intro s hg
    simp only [handle]
    rcases ih (o.unspec s.nunspec) { s with nunspec := s.nunspec + 1 } hg with h | h
    · exact Or.inl h
    · exact Or.inr (deviates_same (h := h) rfl rfl)
  | order n k ih =>
    intro s hg
    simp only [handle]
    have e : o.canon.orderOf s.nreduce n = o.orderOf s.nreduce n := rfl
    rw [e]
    rcases ih (o.orderOf s.nreduce n) { s with nreduce := s.nreduce + 1 } hg with h | h
    · exact Or.inl h
    · exact Or.inr (deviates_same (h := h) rfl rfl)
  | setBlk b k ih =>
    intro s hg
    simp only [handle]
    rcases ih { s with blk := b } hg with h | h
    · exact Or.inl h
    · exact Or.inr (deviates_same (h := h) rfl rfl)
  | attr a k ih =>
    intro s hg
    simp only [handle]
    rcases ih { s with attr := a } hg with h | h
    · exact Or.inl h
    · exact Or.inr (deviates_same (h := h) rfl rfl)
  | tick k ih =>
    intro s hg
    simp only [handle]
    exact ih () s hg

end TIV.Meta.Dev
