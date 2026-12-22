/-
Full-model definedness is not vacuous.

`DefinedF` quantifies over legal executions, so it would hold trivially for a program with none. For
block-disjoint kernels (`Disj.DisjointOK`) whose atomic lanes are adjacent read-write pairs,
`nonvacuous` builds one: every block runs canonically (`replay`: an oracle answering each read with
its canonical value), each read reads the latest earlier write of its own block or the initial
value (`canon_seq`), and coherence follows each block's trace. Every happens-before edge then stays in
one block and moves forward in its trace (`hb_fw`), which gives every axiom (`consistent`).

With contended locks the canonical runs are not a legal execution (two blocks would both acquire).
`nonvacuous_seq` then runs the blocks one after another on the memory the earlier ones left (`sRun`):
each read reads the latest earlier write in block order, coherence follows block order, and replay
oracles make these the block runs of the full model (`sO_run`, `memfree`). `seqB` decides its
hypotheses (every chained block completes and pairs its atomic lanes).
-/
import TIV.Meta.V1Transfer

open TIV TIV.Sem TIV.Meta

namespace TIV.Meta.NV

/-- Every read of the trace reads the latest earlier write to its address, or the initial value. -/
def SeqOK (tr : List Event) (init : Nat → Nat) : Prop :=
  ∀ i < tr.length, tr[i]!.kind = .read → tr[i]!.val = seqValue (tr.take i) init tr[i]!.addr

theorem seqOK_push {tr : List Event} {init : Nat → Nat} (h : SeqOK tr init) (e : Event)
    (he : e.kind = .read → e.val = seqValue tr init e.addr) : SeqOK (tr ++ [e]) init := by
  intro i hi hk
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < tr.length
  · have g : (tr ++ [e])[i]! = tr[i]! := by
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hlt, List.getElem_append_left hlt]
    rw [g] at hk ⊢
    rw [List.take_append_of_le_length (by omega)]
    exact h i hlt hk
  · have hi' : i = tr.length := by omega
    subst hi'
    have g : (tr ++ [e])[tr.length]! = e := by rw [getElem!_pos _ _ (by simp)]; simp
    rw [g] at hk ⊢
    rw [List.take_left]
    exact he hk

/-- **Canonical runs read the latest earlier write.** -/
theorem canon_seq {o : Oracle} (ho : o.read = none) : ∀ (t : Eff α) (s : HS), Good s → SeqOK s.trace.toList s.init →
    SeqOK (handle o t s).2.trace.toList s.init := by
  intro t
  induction t with
  | ret | fail => intro s _ h; simpa [handle] using h
  | fresh k ih => intro s hg h; simp only [handle]; exact ih _ _ (good_fresh s hg) h
  | read a e d k ih =>
    intro s hg h; simp only [handle]; split
    · exact h
    · have hv : o.answer s (s.readEv a d) = (s.readEv a d).val := V1.answer_canon ho _ _
      refine ih _ _ (good_read s hg a _ d) ?_
      show SeqOK (s.trace.push { s.readEv a d with val := o.answer s (s.readEv a d) }).toList s.init
      rw [Array.toList_push]
      refine seqOK_push h _ fun _ => ?_
      rw [V1.answer_canon ho]
      simp only [HS.readEv, HS.event]
      exact hg.1 a
  | write a e v d k ih =>
    intro s hg h; simp only [handle]; split
    · exact h
    · refine ih _ (good_write s hg a v d) ?_
      show SeqOK (s.trace.push (s.event .write a v d)).toList s.init
      rw [Array.toList_push]
      exact seqOK_push h _ fun hk => by simp [HS.event] at hk
  | unspec k ih => intro s hg h; simp only [handle]; exact ih _ _ hg h
  | order n k ih => intro s hg h; simp only [handle]; exact ih _ _ hg h
  | setBlk b k ih => intro s hg h; simp only [handle]; exact ih _ hg h
  | attr b k ih => intro s hg h; simp only [handle]; exact ih _ hg h
  | tick k ih => intro s hg h; simp only [handle]; exact ih _ _ hg h

/-- **An oracle that answers every read of the canonical run with its canonical value runs canonically.** -/
theorem replay {o : Oracle} {f : List Event → Event → Nat} (hf : o.read = some f) : ∀ (t : Eff α) (s : HS),
    (∀ i, s.trace.toList.length ≤ i → i < (handle o.canon t s).2.trace.toList.length →
      (handle o.canon t s).2.trace.toList[i]!.kind = .read →
      f ((handle o.canon t s).2.trace.toList.take i) (handle o.canon t s).2.trace.toList[i]! =
        (handle o.canon t s).2.trace.toList[i]!.val) →
    handle o t s = handle o.canon t s := by
  intro t
  induction t with
  | ret | fail => intro s _; rfl
  | fresh k ih => intro s h; simp only [handle] at h ⊢; exact ih _ _ (by simpa [HS.fresh] using h)
  | read a e d k ih =>
    intro s h
    simp only [handle] at h ⊢
    split
    · rfl
    · rename_i hacc
      simp only [hacc] at h
      have hc : o.canon.answer s (s.readEv a d) = (s.readEv a d).val := rfl
      rw [hc] at h ⊢
      have hpre := newEvs_append o.canon (k (s.readEv a d).val) (s.pushRead (s.readEv a d) (s.readEv a d).val)
      have htr : (s.pushRead (s.readEv a d) (s.readEv a d).val).trace.toList = s.trace.toList ++ [s.readEv a d] := by
        simp [HS.pushRead]
      have hi := h s.trace.toList.length (Nat.le_refl _) (by rw [hpre, htr]; simp) (by
        rw [hpre, htr, getElem!_pos _ _ (by simp)]; simp [HS.readEv, HS.event])
      rw [hpre, htr, getElem!_pos _ _ (by simp)] at hi
      simp only [List.append_assoc, List.singleton_append, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero, List.take_left] at hi
      have ha : o.answer s (s.readEv a d) = (s.readEv a d).val := by
        simp only [Oracle.answer, hf]; exact hi
      rw [ha]
      refine ih _ _ fun j hj hj2 hk => h j (by rw [htr] at hj; simp at hj ⊢; omega) hj2 hk
  | write a e v d k ih =>
    intro s h
    simp only [handle] at h ⊢
    split
    · rfl
    · rename_i hacc
      simp only [hacc] at h
      exact ih _ fun j hj hj2 hk => h j (by simp [HS.pushWrite] at hj ⊢; omega) hj2 hk
  | unspec k ih => intro s h; simp only [handle] at h ⊢; exact ih _ _ h
  | order n k ih =>
    intro s h; simp only [handle] at h ⊢
    have : o.orderOf s.nreduce n = o.canon.orderOf s.nreduce n := rfl
    rw [this]; exact ih _ _ h
  | setBlk b k ih => intro s h; simp only [handle] at h ⊢; exact ih _ h
  | attr b k ih => intro s h; simp only [handle] at h ⊢; exact ih _ h
  | tick k ih => intro s h; simp only [handle] at h ⊢; exact ih _ _ h


/-! ### A legal execution of the canonical runs -/

section
variable (grid : Nat) (T : Nat → List Event) (init : Nat → Nat)

/-- The facts of canonical runs that make their execution legal. -/
structure Facts : Prop where
  mono : ∀ k < grid, (T k).Pairwise (fun a b => a.inst ≤ b.inst)
  deps : ∀ k < grid, ∀ e ∈ T k, ∀ d ∈ e.deps, d < e.inst
  seq : ∀ k < grid, SeqOK (T k) init
  cross : ∀ j < grid, ∀ k < grid, j ≠ k → ∀ a ∈ T j, ∀ b ∈ T k, a.addr = b.addr → a.kind = .read ∧ b.kind = .read
  adj : ∀ k < grid, ∀ i j, i < (T k).length → j < (T k).length → (T k)[i]!.kind = .read → (T k)[j]!.kind = .write →
    (T k)[i]!.inst = (T k)[j]!.inst → (T k)[i]!.rmw.isSome = true → (T k)[i]!.rmw = (T k)[j]!.rmw →
    j = i + 1 ∧ (T k)[j]!.addr = (T k)[i]!.addr

/-- Reads read the latest earlier write of their own block, or the initial value. -/
def wRf : Nat × Nat → Option (Nat × Nat) := fun ki =>
  if ki.1 < grid ∧ ki.2 < (T ki.1).length ∧ (T ki.1)[ki.2]!.kind = .read then
    (Disj.lastW ((T ki.1).take ki.2) (T ki.1)[ki.2]!.addr).map (ki.1, ·)
  else none

/-- Coherence follows each block's trace. -/
def wCo (a b : Nat × Nat) : Prop :=
  a.1 = b.1 ∧ a.2 < b.2 ∧ MM.IsW (LD.ExeOf grid T) a ∧ MM.IsW (LD.ExeOf grid T) b ∧ MM.SameLoc (LD.ExeOf grid T) a b

def wX : MM.Witness (Nat × Nat) := ⟨wRf grid T, wCo grid T⟩

def Fw (a b : Nat × Nat) : Prop := a.1 = b.1 ∧ a.2 < b.2

theorem fw_trans {a b c : Nat × Nat} (h1 : Fw a b) (h2 : Fw b c) : Fw a c := ⟨h1.1.trans h2.1, Nat.lt_trans h1.2 h2.2⟩

theorem fw_irrefl {a : Nat × Nat} (h : Fw a a) : False := Nat.lt_irrefl _ h.2

theorem tc_fw {R : Nat × Nat → Nat × Nat → Prop} (h : ∀ a b, R a b → Fw a b) {a b : Nat × Nat} (hr : Relation.TransGen R a b) :
    Fw a b := by
  induction hr with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact fw_trans ih (h _ _ h2)

theorem ev_e {k i : Nat} (hk : k < grid) : (LD.ExeOf grid T).ev (k, i) = { (T k)[i]! with blk := k } := LD.ev_eq hk

theorem getD_eq (l : List Event) (i : Nat) : MM.ev l i = l[i]! := by
  simp [MM.ev, getElem!_def, List.getD_eq_getElem?_getD]; cases l[i]? <;> rfl

theorem kw_iff (e : Event) : (e.kind == .write) = true ↔ e.kind = .write := by cases h : e.kind <;> simp [h]

variable {grid T init}

theorem pos_of_inst (hf : Facts grid T init) {k i j : Nat} (hk : k < grid) (hi : i < (T k).length) (hj : j < (T k).length)
    (h : (T k)[i]!.inst < (T k)[j]!.inst) : i < j := by
  apply Classical.byContradiction
  intro hn
  rcases Nat.lt_or_ge j i with hji | hji
  · have := LD.pw_get (hf.mono k hk) hji hi; omega
  · have : i = j := by omega
    subst this; omega

theorem rpo_fw (hf : Facts grid T init) {a b : Nat × Nat} (h : MM.Rpo (LD.ExeOf grid T) a b) : Fw a b := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hblk, hd⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1, ev_e grid T hb1] at hblk hd
  simp only at hblk hd
  subst hblk
  refine ⟨rfl, pos_of_inst hf ha1 ha2 hb2 (hf.deps _ ha1 _ ?_ _ hd)⟩
  rw [getElem!_pos (T ka) ib hb2]; exact List.getElem_mem hb2

theorem rf_fw {a b : Nat × Nat} (h : wRf grid T b = some a) : Fw a b ∧ a.1 < grid ∧ a.2 < (T a.1).length := by
  unfold wRf at h
  split at h
  · rename_i hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have := (Disj.lastW_spec hm).1
    simp only [List.length_take] at this
    obtain ⟨hc1, hc2, _⟩ := hc
    exact ⟨⟨rfl, by simp only; omega⟩, hc1, by simp only; omega⟩
  · cases h

theorem rmw_fw (hf : Facts grid T init) {a b : Nat × Nat} (h : MM.Rmw (LD.ExeOf grid T) a b) :
    Fw a b ∧ b.2 = a.2 + 1 ∧ (T b.1)[b.2]!.addr = (T a.1)[a.2]!.addr := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨⟨ha1, ha2⟩, hka⟩, ⟨⟨hb1, hb2⟩, hkb⟩, hblk, hinst, p, hp1, hp2⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1] at hka hblk hinst hp1
  rw [ev_e grid T hb1] at hkb hblk hinst hp2
  simp only at hka hkb hblk hinst hp1 hp2
  subst hblk
  obtain ⟨h1, h2⟩ := hf.adj _ ha1 _ _ ha2 hb2 hka hkb hinst (by rw [hp1]; rfl) (by rw [hp1, hp2])
  exact ⟨⟨rfl, by omega⟩, h1, h2⟩

theorem rpoStar_fw (hf : Facts grid T init) {a b : Nat × Nat} (h : MM.RpoStar (LD.ExeOf grid T) a b) : a = b ∨ Fw a b := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (tc_fw (fun _ _ h => rpo_fw hf h) h)

theorem hb_fw (hf : Facts grid T init) {a b : Nat × Nat} (h : MM.Hb (LD.ExeOf grid T) (wX grid T) a b) : Fw a b := by
  refine tc_fw (fun x y hxy => ?_) h
  rcases hxy with h1 | ⟨_, _, c, d, hc, hcd, hd⟩
  · exact rpo_fw hf h1
  · have hcd' : Fw c d := tc_fw (fun u v huv => by
      rcases huv.2 with h2 | h2
      · exact (rf_fw h2).1
      · exact (rmw_fw hf h2).1) hcd
    rcases rpoStar_fw hf hc with rfl | h3 <;> rcases rpoStar_fw hf hd with rfl | h4
    · exact hcd'
    · exact fw_trans hcd' h4
    · exact fw_trans h3 hcd'
    · exact fw_trans (fw_trans h3 hcd') h4

end


section
variable {grid : Nat} {T : Nat → List Event} {init : Nat → Nat}

theorem wt_iff {x : Nat} {e : Event} : isWriteTo x e = true ↔ e.kind = .write ∧ e.addr = x := by
  simp only [isWriteTo, Bool.and_eq_true, beq_iff_eq, kw_iff]

theorem take_get {l : List Event} {i m : Nat} (hm : m < i) (hi : i ≤ l.length) : MM.ev (l.take i) m = l[m]! := by
  rw [getD_eq, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]; simp

/-- The read's source: the latest earlier write of its block to its address. -/
theorem rf_some {k i : Nat} {w : Nat × Nat} (h : wRf grid T (k, i) = some w) :
    k < grid ∧ i < (T k).length ∧ (T k)[i]!.kind = .read ∧ w.1 = k ∧ w.2 < i ∧ (T k)[w.2]!.kind = .write ∧
      (T k)[w.2]!.addr = (T k)[i]!.addr ∧
      (∀ j < i, (T k)[j]!.kind = .write → (T k)[j]!.addr = (T k)[i]!.addr → j ≤ w.2) ∧
      Disj.lastW ((T k).take i) (T k)[i]!.addr = some w.2 := by
  unfold wRf at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨hk, hi, hr⟩ := hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hml, hmw, hmax⟩ := Disj.lastW_spec hm
    rw [List.length_take] at hml
    have hmi : m < i := by omega
    rw [take_get hmi (by omega), wt_iff] at hmw
    refine ⟨hk, hi, hr, rfl, hmi, hmw.1, hmw.2, fun j hj hjw hja => ?_, hm⟩
    exact hmax j (by rw [List.length_take]; omega) (by rw [take_get hj (by omega), wt_iff]; exact ⟨hjw, hja⟩)
  · cases h

theorem rf_val (hf : Facts grid T init) {k i : Nat} {w : Nat × Nat} (h : wRf grid T (k, i) = some w) :
    (T k)[i]!.val = (T k)[w.2]!.val := by
  obtain ⟨hk, hi, hr, _, hmi, _, _, _, hl⟩ := rf_some h
  rw [hf.seq k hk i hi hr, Disj.seqValue_lastW, hl]
  simp only
  rw [take_get hmi (by omega)]

theorem rf_none {k i : Nat} (hk : k < grid) (hi : i < (T k).length) (hr : (T k)[i]!.kind = .read)
    (h : wRf grid T (k, i) = none) : Disj.lastW ((T k).take i) (T k)[i]!.addr = none := by
  unfold wRf at h
  simp only [hk, hi, hr, and_self, if_true, Option.map_eq_none_iff] at h
  exact h

theorem rf_none_nw {k i : Nat} (hk : k < grid) (hi : i < (T k).length) (hr : (T k)[i]!.kind = .read)
    (h : wRf grid T (k, i) = none) : ∀ j < i, (T k)[j]!.kind = .write → (T k)[j]!.addr = (T k)[i]!.addr → False := by
  intro j hj hw ha
  have := Disj.lastW_none (rf_none hk hi hr h) j (by rw [List.length_take]; omega)
  rw [take_get hj (by omega)] at this
  have h2 : isWriteTo (T k)[i]!.addr (T k)[j]! = true := wt_iff.mpr ⟨hw, ha⟩
  rw [this] at h2; cases h2


theorem po_fw (hf : Facts grid T init) {a b : Nat × Nat} (h : MM.Po (LD.ExeOf grid T) a b) : Fw a b := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hblk, hlt⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1, ev_e grid T hb1] at hblk hlt
  simp only at hblk hlt
  subst hblk
  exact ⟨rfl, pos_of_inst hf ha1 ha2 hb2 hlt⟩

theorem isW_iff {k i : Nat} : MM.IsW (LD.ExeOf grid T) (k, i) ↔ k < grid ∧ i < (T k).length ∧ (T k)[i]!.kind = .write := by
  constructor
  · rintro ⟨⟨hk, hi⟩, hw⟩; simp only at hk hi; rw [ev_e grid T hk] at hw; exact ⟨hk, hi, hw⟩
  · rintro ⟨hk, hi, hw⟩; exact ⟨⟨hk, hi⟩, by rw [ev_e grid T hk]; exact hw⟩

theorem isR_iff {k i : Nat} : MM.IsR (LD.ExeOf grid T) (k, i) ↔ k < grid ∧ i < (T k).length ∧ (T k)[i]!.kind = .read := by
  constructor
  · rintro ⟨⟨hk, hi⟩, hw⟩; simp only at hk hi; rw [ev_e grid T hk] at hw; exact ⟨hk, hi, hw⟩
  · rintro ⟨hk, hi, hw⟩; exact ⟨⟨hk, hi⟩, by rw [ev_e grid T hk]; exact hw⟩

theorem sl_iff {k i k' j : Nat} (hk : k < grid) (hk' : k' < grid) :
    MM.SameLoc (LD.ExeOf grid T) (k, i) (k', j) ↔ (T k)[i]!.addr = (T k')[j]!.addr := by
  simp only [MM.SameLoc]; rw [ev_e grid T hk, ev_e grid T hk']

theorem rfwf (hf : Facts grid T init) : MM.RfWf (LD.ExeOf grid T) (wX grid T) init := by
  rintro ⟨k, i⟩ hr
  obtain ⟨hk, hi, hrk⟩ := isR_iff.mp hr
  cases h : (wX grid T).rf (k, i) with
  | some w =>
    obtain ⟨_, _, _, hw1, hwi, hwk, hwa, _, _⟩ := rf_some (h : wRf grid T (k, i) = some w)
    obtain ⟨k', m⟩ := w
    simp only at hw1 hwi hwk hwa
    subst k'
    refine ⟨isW_iff.mpr ⟨hk, by omega, hwk⟩, (sl_iff hk hk).mpr hwa, ?_⟩
    rw [ev_e grid T hk, ev_e grid T hk]
    exact (rf_val hf (h : wRf grid T (k, i) = some (k, m))).symm
  | none =>
    show ((LD.ExeOf grid T).ev (k, i)).val = init ((LD.ExeOf grid T).ev (k, i)).addr
    rw [ev_e grid T hk]; simp only
    rw [hf.seq k hk i hi hrk, Disj.seqValue_lastW, rf_none hk hi hrk h]

theorem cowf : MM.CoWf (LD.ExeOf grid T) (wX grid T) := by
  refine ⟨fun a b h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun a h => Nat.lt_irrefl _ h.2.1, fun a b c h1 h2 =>
    ⟨h1.1.trans h2.1, Nat.lt_trans h1.2.1 h2.2.1, h1.2.2.1, h2.2.2.2.1, ?_⟩⟩
  have e1 := h1.2.2.2.2; have e2 := h2.2.2.2.2
  unfold MM.SameLoc at e1 e2 ⊢; rw [e1, e2]

theorem cotot (hf : Facts grid T init) : MM.CoTotalStrong (LD.ExeOf grid T) (wX grid T) := by
  rintro ⟨ka, ia⟩ ⟨kb, ib⟩ ha hb hs hne _
  obtain ⟨hka, hia, hwa⟩ := isW_iff.mp ha
  obtain ⟨hkb, hib, hwb⟩ := isW_iff.mp hb
  by_cases hk : ka = kb
  · subst hk
    have hii : ia ≠ ib := fun h => hne (by rw [h])
    have hs' : MM.SameLoc (LD.ExeOf grid T) (ka, ib) (ka, ia) := by unfold MM.SameLoc at hs ⊢; exact hs.symm
    rcases Nat.lt_or_gt_of_ne hii with h | h
    · exact Or.inl ⟨rfl, h, ha, hb, hs⟩
    · exact Or.inr ⟨rfl, h, hb, ha, hs'⟩
  · exfalso
    have := hf.cross ka hka kb hkb hk (T ka)[ia]! (by rw [getElem!_pos (T ka) ia hia]; exact List.getElem_mem _)
      (T kb)[ib]! (by rw [getElem!_pos (T kb) ib hib]; exact List.getElem_mem _) ((sl_iff hka hkb).mp hs)
    rw [hwa] at this; cases this.1

theorem coh (hf : Facts grid T init) : MM.Coherence (LD.ExeOf grid T) (wX grid T) := by
  intro a b ha hb hs hh
  have := hb_fw hf hh
  exact ⟨this.1, this.2, ha, hb, hs⟩

/-- A write coherence-before `(k, i + 1)` that is not the read at `i` lies before `i`. -/
theorem co_before {kW iW k i : Nat} (hr : (T k)[i]!.kind = .read) (hc : wCo grid T (kW, iW) (k, i + 1)) :
    kW = k ∧ iW < i ∧ (T k)[iW]!.kind = .write ∧ (T k)[iW]!.addr = (T k)[i + 1]!.addr := by
  obtain ⟨h1, h2, hWw, hww, hsl⟩ := hc
  simp only at h1 h2
  subst h1
  obtain ⟨hk, _, hWk⟩ := isW_iff.mp hWw
  have hne : iW ≠ i := by intro h; subst h; rw [hr] at hWk; cases hWk
  exact ⟨rfl, by omega, hWk, (sl_iff hk hk).mp hsl⟩

theorem atom (hf : Facts grid T init) : MM.Atomicity (LD.ExeOf grid T) (wX grid T) := by
  rintro ⟨kr, ir⟩ ⟨kw, iw⟩ hrw
  obtain ⟨⟨hk, _⟩, hiw, haddr⟩ := rmw_fw hf hrw
  simp only at hk hiw haddr
  subst hk; subst hiw
  obtain ⟨hkr, hir, hrk⟩ := isR_iff.mp hrw.1
  have hwW := hrw.2.1
  refine ⟨fun w' hw' => ?_, fun W hW hne _ => ?_⟩
  · obtain ⟨_, _, _, hw1, hwi, hwk, hwa, _, _⟩ := rf_some (hw' : wRf grid T (kr, ir) = some w')
    obtain ⟨k', m⟩ := w'
    simp only at hw1 hwi hwk hwa
    subst hw1
    exact ⟨rfl, by simp only; omega, isW_iff.mpr ⟨hkr, by omega, hwk⟩, hwW, (sl_iff hkr hkr).mpr (by rw [hwa, haddr])⟩
  · obtain ⟨kW, iW⟩ := W
    cases h : (wX grid T).rf (kr, ir) with
    | some w' =>
      simp only
      rintro ⟨c1, c2⟩
      obtain ⟨hkW, hiW, hWk, hWa⟩ := co_before hrk c2
      subst hkW
      obtain ⟨_, _, _, hw1, _, _, _, hmax, _⟩ := rf_some (h : wRf grid T (kW, ir) = some w')
      have := hmax iW hiW hWk (by rw [hWa, haddr])
      have := c1.2.1
      omega
    | none =>
      simp only
      intro c2
      obtain ⟨hkW, hiW, hWk, hWa⟩ := co_before hrk c2
      subst hkW
      exact rf_none_nw hkr hir hrk h iW hiW hWk (by rw [hWa, haddr])

theorem caus (hf : Facts grid T init) : MM.Causality (LD.ExeOf grid T) (wX grid T) := by
  intro a b hc hh
  have hba := hb_fw hf hh
  rcases hc with h | h | ⟨har, hbw, hsl, _, hm⟩
  · exact fw_irrefl (fw_trans (rf_fw h).1 hba)
  · exact fw_irrefl (fw_trans ⟨h.1, h.2.1⟩ hba)
  · obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
    obtain ⟨hk, hlt⟩ := hba
    simp only at hk hlt
    subst hk
    obtain ⟨hka, hia, hrk⟩ := isR_iff.mp har
    obtain ⟨_, _, hbk⟩ := isW_iff.mp hbw
    have hadd := (sl_iff hka hka).mp hsl
    cases h : (wX grid T).rf (kb, ia) with
    | some w' =>
      rw [h] at hm
      obtain ⟨_, _, _, _, _, _, _, hmax, _⟩ := rf_some (h : wRf grid T (kb, ia) = some w')
      have := hmax ib hlt hbk hadd.symm
      have := hm.2.1
      omega
    | none => exact rf_none_nw hka hia hrk h ib hlt hbk hadd.symm

theorem nta (hf : Facts grid T init) : MM.NoThinAir (LD.ExeOf grid T) (wX grid T) := by
  intro i hc
  refine fw_irrefl (tc_fw (fun a b h => ?_) hc)
  rcases h with h | h | h
  · exact po_fw hf h
  · exact (rf_fw h).1
  · exact (rmw_fw hf h).1

/-- **The execution of the canonical runs is consistent.** -/
theorem consistent (hf : Facts grid T init) : MM.Consistent (LD.ExeOf grid T) (wX grid T) init :=
  ⟨rfwf hf, cowf, cotot hf, coh hf, atom hf, caus hf, nta hf⟩

end


/-! ### Non-vacuity of full-model definedness -/

/-- An atomic lane's read is immediately followed by its write, at its address. -/
def RmwAdj (T : List Event) : Prop :=
  ∀ i j, i < T.length → j < T.length → T[i]!.kind = .read → T[j]!.kind = .write →
    T[i]!.inst = T[j]!.inst → T[i]!.rmw.isSome = true → T[i]!.rmw = T[j]!.rmw → j = i + 1 ∧ T[j]!.addr = T[i]!.addr

theorem rmwAdj_of_weak {T : List Event} (h : Weak.AllWeak T) : RmwAdj T := by
  intro i _ hi _ _ _ _ hs _
  have := (h T[i]! (by rw [getElem!_pos T i hi]; exact List.getElem_mem hi)).2.2
  rw [this] at hs; cases hs

theorem filter_count : ∀ (T : List Event) (i : Nat), i < T.length → T[i]!.kind = .read →
    (T.filter (fun e => e.kind == .read))[(T.take i).countP (fun e => e.kind == .read)]? = some T[i]!
  | [], _, h, _ => by simp at h
  | e :: T, 0, _, hr => by
    simp at hr; simp [List.filter_cons, hr]
  | e :: T, i + 1, hi, hr => by
    have ih := filter_count T i (by simp at hi; omega) (by simpa using hr)
    simp only [List.take_succ_cons, List.countP_cons, List.filter_cons]
    cases h : e.kind == .read
    · simpa using ih
    · simpa using ih

section
variable (fm : FloatModel) (K : Kernel) (L : Launch)

/-- The oracle of block `k` that answers each read with its canonical value. -/
def replayO (k : Nat) : BlockOracle :=
  { ans := fun j => ((((Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.filter (fun e => e.kind == .read))[j]?).map
      Event.val).getD 0 }

theorem replay_run (k : Nat) : blockRun fm K L k (replayO fm K L k) = Disj.canonRun fm K L k LockSafe.b0 := by
  have hc : (replayO fm K L k).toOracle.canon = LockSafe.b0.toOracle.canon := rfl
  unfold blockRun
  rw [replay (o := (replayO fm K L k).toOracle) rfl, hc]
  · rfl
  · intro i _ hi hr
    rw [hc] at hi hr ⊢
    show ((((Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.filter (fun e => e.kind == .read))[_]?).map Event.val).getD 0 = _
    have := filter_count _ i hi hr
    simp only [Disj.canonRun] at this ⊢
    rw [this]; rfl

/-- **Full-model definedness is not vacuous**: for block-disjoint kernels whose canonical atomic lanes
are read-write pairs, some choice of block oracles, with no havoc, gives a legal execution in which
every block completes. -/
theorem nonvacuous (h : Disj.DisjointOK fm K L)
    (hadj : ∀ k < L.grid, RmwAdj (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList) :
    ∃ os : Nat → BlockOracle, ∃ H : Nat → List Event, HavocOk (fun k => blockRun fm K L k (os k)) H ∧
      MM.Legal (execOf L (fun k => blockRun fm K L k (os k)) H) L.init ∧ ∀ k < L.grid, BlockOk (blockRun fm K L k (os k)) := by
  refine ⟨replayO fm K L, fun _ => [], fun _ => ⟨fun _ => rfl, fun _ he => by simp at he⟩, ?_, fun k hk => ?_⟩
  · rw [LD.execOf_nil L _ _ (fun _ _ => rfl)]
    let T := fun k => (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList
    have hT : (fun k => (blockRun fm K L k (replayO fm K L k)).2.trace.toList) = T := by
      funext k; rw [replay_run]
    rw [hT]
    have hf : Facts L.grid T L.init := by
      refine ⟨fun k _ => (Disj.canon_good fm K L k _).2.2.2, fun k _ e he => ((Disj.canon_good fm K L k _).2.1 e he).2,
        fun k _ => ?_, fun j hj k hk hjk a ha b hb hab => h.dis j hj k hk hjk _ _ a ha b hb hab, fun k hk => hadj k hk⟩
      have := canon_seq (o := LockSafe.b0.toOracle.canon) rfl (blockTree fm K L k) L.initState (Disj.good_init L)
        (by intro i hi; simp [Launch.initState] at hi)
      exact this
    exact ⟨wX L.grid T, consistent hf⟩
  · rw [replay_run]; exact h.ok k hk _
end


/-! ### A sequential legal execution (blocks one after another) -/

section
variable (grid : Nat) (T : Nat → List Event) (init : Nat → Nat)

/-- The traces of the blocks before `k`. -/
def PP : Nat → List Event
  | 0 => []
  | k + 1 => PP k ++ T k

/-- The latest write to `x` in the blocks before `k`. -/
def lastB : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | k + 1, x => match Disj.lastW (T k) x with
    | some m => some (k, m)
    | none => lastB k x

def Lt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lt_trans {a b c : Nat × Nat} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  unfold Lt at *; omega

theorem lt_irrefl {a : Nat × Nat} (h : Lt a a) : False := by unfold Lt at h; omega

/-- Reads read the latest earlier write in block order, or the initial value. -/
def sRf : Nat × Nat → Option (Nat × Nat) := fun ki =>
  if ki.1 < grid ∧ ki.2 < (T ki.1).length ∧ (T ki.1)[ki.2]!.kind = .read then
    match Disj.lastW ((T ki.1).take ki.2) (T ki.1)[ki.2]!.addr with
    | some m => some (ki.1, m)
    | none => lastB T ki.1 (T ki.1)[ki.2]!.addr
  else none

def sCo (a b : Nat × Nat) : Prop :=
  Lt a b ∧ MM.IsW (LD.ExeOf grid T) a ∧ MM.IsW (LD.ExeOf grid T) b ∧ MM.SameLoc (LD.ExeOf grid T) a b

def sX : MM.Witness (Nat × Nat) := ⟨sRf grid T, sCo grid T⟩

/-- The facts of sequentially chained block runs that make their execution legal. -/
structure SFacts : Prop where
  mono : ∀ k < grid, (T k).Pairwise (fun a b => a.inst ≤ b.inst)
  deps : ∀ k < grid, ∀ e ∈ T k, ∀ d ∈ e.deps, d < e.inst
  seq : ∀ k < grid, ∀ i < (T k).length, (T k)[i]!.kind = .read →
    (T k)[i]!.val = seqValue (PP T k ++ (T k).take i) init (T k)[i]!.addr
  adj : ∀ k < grid, RmwAdj (T k)

variable {grid T init}

/-- A write to `x` at a valid position. -/
def WAt (w : Nat × Nat) (x : Nat) : Prop := w.2 < (T w.1).length ∧ (T w.1)[w.2]!.kind = .write ∧ (T w.1)[w.2]!.addr = x

theorem lastB_spec : ∀ {k x : Nat} {w : Nat × Nat}, lastB T k x = some w →
    w.1 < k ∧ WAt (T := T) w x ∧ ∀ w2, w2.1 < k → WAt (T := T) w2 x → Lt w2 w ∨ w2 = w
  | 0, _, _, h => by simp [lastB] at h
  | k + 1, x, w, h => by
    simp only [lastB] at h
    cases hl : Disj.lastW (T k) x with
    | some m =>
      rw [hl] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hm, hw, hmax⟩ := Disj.lastW_spec hl
      rw [getD_eq, wt_iff] at hw
      refine ⟨by simp, ⟨hm, hw.1, hw.2⟩, fun w2 hw2 hW => ?_⟩
      obtain ⟨j, m2⟩ := w2
      obtain ⟨h1, h2, h3⟩ := hW
      simp only at hw2 h1 h2 h3
      by_cases hj : j = k
      · subst hj
        have := hmax m2 h1 (by rw [getD_eq, wt_iff]; exact ⟨h2, h3⟩)
        rcases Nat.lt_or_ge m2 m with h | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · right; show (j, m2) = (j, m); congr 1; omega
      · exact Or.inl (Or.inl (by simp only; omega))
    | none =>
      rw [hl] at h
      obtain ⟨h1, h2, h3⟩ := lastB_spec h
      refine ⟨by omega, h2, fun w2 hw2 hW => ?_⟩
      by_cases hj : w2.1 = k
      · exfalso
        have := Disj.lastW_none hl w2.2 (by rw [← hj]; exact hW.1)
        rw [getD_eq, ← hj, wt_iff.mpr ⟨hW.2.1, hW.2.2⟩] at this; cases this
      · exact h3 w2 (by omega) hW

theorem lastB_none : ∀ {k x : Nat}, lastB T k x = none → ∀ w2, w2.1 < k → WAt (T := T) w2 x → False
  | 0, _, h, w2, hw, _ => by simp at hw
  | k + 1, x, h, w2, hw2, hW => by
    simp only [lastB] at h
    cases hl : Disj.lastW (T k) x with
    | some m => rw [hl] at h; cases h
    | none =>
      rw [hl] at h
      by_cases hj : w2.1 = k
      · have := Disj.lastW_none hl w2.2 (by rw [← hj]; exact hW.1)
        rw [getD_eq, ← hj, wt_iff.mpr ⟨hW.2.1, hW.2.2⟩] at this; cases this
      · exact lastB_none h w2 (by omega) hW

theorem seqValue_app (l1 l2 : List Event) (init : Nat → Nat) (x : Nat) :
    seqValue (l1 ++ l2) init x = match Disj.lastW l2 x with
      | some m => (MM.ev l2 m).val
      | none => seqValue l1 init x := by
  have : seqValue (l1 ++ l2) init x = seqValue l2 (fun y => seqValue l1 init y) x := by
    unfold seqValue
    rw [List.filter_append, List.getLast?_append]
    cases (l2.filter (isWriteTo x)).getLast? <;> simp
  rw [this, Disj.seqValue_lastW]
  cases Disj.lastW l2 x <;> rfl

theorem seqValue_PP : ∀ (k x : Nat), seqValue (PP T k) init x = match lastB T k x with
    | some w => (T w.1)[w.2]!.val
    | none => init x
  | 0, x => by simp [PP, lastB, seqValue]
  | k + 1, x => by
    simp only [PP, lastB]
    rw [seqValue_app]
    cases Disj.lastW (T k) x with
    | some m => simp [getD_eq]
    | none => exact seqValue_PP k x

end


section
variable {grid : Nat} {T : Nat → List Event} {init : Nat → Nat}

theorem srf_some {k i : Nat} {w : Nat × Nat} (h : sRf grid T (k, i) = some w) :
    k < grid ∧ i < (T k).length ∧ (T k)[i]!.kind = .read ∧ Lt w (k, i) ∧ WAt (T := T) w (T k)[i]!.addr ∧
      (∀ w2, Lt w2 (k, i) → WAt (T := T) w2 (T k)[i]!.addr → Lt w2 w ∨ w2 = w) := by
  unfold sRf at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨hk, hi, hr⟩ := hc
    refine ⟨hk, hi, hr, ?_⟩
    cases hl : Disj.lastW ((T k).take i) (T k)[i]!.addr with
    | some m =>
      rw [hl] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hml, hmw, hmax⟩ := Disj.lastW_spec hl
      rw [List.length_take] at hml
      have hmi : m < i := by omega
      rw [take_get hmi (by omega), wt_iff] at hmw
      refine ⟨Or.inr ⟨rfl, hmi⟩, ⟨by simp only; omega, hmw.1, hmw.2⟩, fun w2 hw2 hW => ?_⟩
      obtain ⟨j, m2⟩ := w2
      obtain ⟨h1, h2, h3⟩ := hW
      simp only at h1 h2 h3
      rcases hw2 with hw2 | ⟨hj, hm2⟩
      · exact Or.inl (Or.inl hw2)
      · simp only at hj hm2; subst hj
        have := hmax m2 (by rw [List.length_take]; omega) (by rw [take_get hm2 (by omega), wt_iff]; exact ⟨h2, h3⟩)
        rcases Nat.lt_or_ge m2 m with h | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · right; show (j, m2) = (j, m); congr 1; omega
    | none =>
      rw [hl] at h
      obtain ⟨h1, h2, h3⟩ := lastB_spec h
      refine ⟨Or.inl h1, h2, fun w2 hw2 hW => ?_⟩
      rcases hw2 with hw2 | ⟨hj, hm2⟩
      · exact h3 w2 hw2 hW
      · exfalso
        have := Disj.lastW_none hl w2.2 (by rw [List.length_take]; simp only at hm2; omega)
        rw [take_get (by simpa using hm2) (by omega)] at this
        have hk2 : (T k)[w2.2]!.kind = .write := by have hj' : w2.1 = k := (by simpa using hj); rw [← hj']; exact hW.2.1
        have ha2 : (T k)[w2.2]!.addr = (T k)[i]!.addr := by have hj' : w2.1 = k := (by simpa using hj); have := hW.2.2; rw [hj'] at this; exact this
        rw [wt_iff.mpr ⟨hk2, ha2⟩] at this; cases this
  · cases h

theorem srf_val (hf : SFacts grid T init) {k i : Nat} {w : Nat × Nat} (h : sRf grid T (k, i) = some w) :
    (T k)[i]!.val = (T w.1)[w.2]!.val := by
  obtain ⟨hk, hi, hr, _⟩ := srf_some h
  rw [hf.seq k hk i hi hr, seqValue_app]
  unfold sRf at h
  simp only [hk, hi, hr, and_self, if_true] at h
  cases hl : Disj.lastW ((T k).take i) (T k)[i]!.addr with
  | some m =>
    rw [hl] at h; simp only [Option.some.injEq] at h; subst h
    simp only
    have := (Disj.lastW_spec hl).1
    rw [List.length_take] at this
    rw [take_get (by omega) (by omega)]
  | none =>
    rw [hl] at h
    simp only at h ⊢
    rw [seqValue_PP, h]

theorem srf_none {k i : Nat} (hk : k < grid) (hi : i < (T k).length) (hr : (T k)[i]!.kind = .read)
    (h : sRf grid T (k, i) = none) : ∀ w2, Lt w2 (k, i) → WAt (T := T) w2 (T k)[i]!.addr → False := by
  unfold sRf at h
  simp only [hk, hi, hr, and_self, if_true] at h
  intro w2 hw2 hW
  cases hl : Disj.lastW ((T k).take i) (T k)[i]!.addr with
  | some m => rw [hl] at h; cases h
  | none =>
    rw [hl] at h
    rcases hw2 with hw2 | ⟨hj, hm2⟩
    · exact lastB_none h w2 hw2 hW
    · have := Disj.lastW_none hl w2.2 (by rw [List.length_take]; simp only at hm2; omega)
      rw [take_get (by simpa using hm2) (by omega)] at this
      have hk2 : (T k)[w2.2]!.kind = .write := by have hj' : w2.1 = k := (by simpa using hj); rw [← hj']; exact hW.2.1
      have ha2 : (T k)[w2.2]!.addr = (T k)[i]!.addr := by have hj' : w2.1 = k := (by simpa using hj); have := hW.2.2; rw [hj'] at this; exact this
      rw [wt_iff.mpr ⟨hk2, ha2⟩] at this; cases this

theorem pos_inst (mono : ∀ k < grid, (T k).Pairwise (fun a b => a.inst ≤ b.inst)) {k i j : Nat} (hk : k < grid)
    (hi : i < (T k).length) (hj : j < (T k).length) (h : (T k)[i]!.inst < (T k)[j]!.inst) : i < j := by
  apply Classical.byContradiction
  intro hn
  rcases Nat.lt_or_ge j i with hji | hji
  · have := LD.pw_get (mono k hk) hji hi; omega
  · have : i = j := by omega
    subst this; omega

theorem srpo (hf : SFacts grid T init) {a b : Nat × Nat} (h : MM.Rpo (LD.ExeOf grid T) a b) : Lt a b := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hblk, hd⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1, ev_e grid T hb1] at hblk hd
  simp only at hblk hd
  subst hblk
  refine Or.inr ⟨rfl, pos_inst hf.mono ha1 ha2 hb2 (hf.deps _ ha1 _ ?_ _ hd)⟩
  rw [getElem!_pos (T ka) ib hb2]; exact List.getElem_mem hb2

theorem spo (hf : SFacts grid T init) {a b : Nat × Nat} (h : MM.Po (LD.ExeOf grid T) a b) : Lt a b := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hblk, hlt⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1, ev_e grid T hb1] at hblk hlt
  simp only at hblk hlt
  subst hblk
  exact Or.inr ⟨rfl, pos_inst hf.mono ha1 ha2 hb2 hlt⟩

theorem srf_lt {a b : Nat × Nat} (h : sRf grid T b = some a) : Lt a b := by
  obtain ⟨kb, ib⟩ := b; exact (srf_some h).2.2.2.1

theorem srmw (hf : SFacts grid T init) {a b : Nat × Nat} (h : MM.Rmw (LD.ExeOf grid T) a b) :
    b.1 = a.1 ∧ b.2 = a.2 + 1 ∧ (T b.1)[b.2]!.addr = (T a.1)[a.2]!.addr := by
  obtain ⟨ka, ia⟩ := a; obtain ⟨kb, ib⟩ := b
  obtain ⟨⟨⟨ha1, ha2⟩, hka⟩, ⟨⟨hb1, hb2⟩, hkb⟩, hblk, hinst, p, hp1, hp2⟩ := h
  simp only at ha1 ha2 hb1 hb2
  rw [ev_e grid T ha1] at hka hblk hinst hp1
  rw [ev_e grid T hb1] at hkb hblk hinst hp2
  simp only at hka hkb hblk hinst hp1 hp2
  subst hblk
  obtain ⟨h1, h2⟩ := hf.adj _ ha1 _ _ ha2 hb2 hka hkb hinst (by rw [hp1]; rfl) (by rw [hp1, hp2])
  exact ⟨rfl, h1, h2⟩

theorem srmw_lt (hf : SFacts grid T init) {a b : Nat × Nat} (h : MM.Rmw (LD.ExeOf grid T) a b) : Lt a b := by
  obtain ⟨h1, h2, _⟩ := srmw hf h
  exact Or.inr ⟨h1.symm, by omega⟩

theorem tc_lt {R : Nat × Nat → Nat × Nat → Prop} (h : ∀ a b, R a b → Lt a b) {a b : Nat × Nat}
    (hr : Relation.TransGen R a b) : Lt a b := by
  induction hr with
  | single h1 => exact h _ _ h1
  | tail _ h2 ih => exact lt_trans ih (h _ _ h2)

theorem shb (hf : SFacts grid T init) {a b : Nat × Nat} (h : MM.Hb (LD.ExeOf grid T) (sX grid T) a b) : Lt a b := by
  refine tc_lt (fun x y hxy => ?_) h
  rcases hxy with h1 | ⟨_, _, c, d, hc, hcd, hd⟩
  · exact srpo hf h1
  · have hcd' : Lt c d := tc_lt (fun u v huv => by
      rcases huv.2 with h2 | h2
      · exact srf_lt h2
      · exact srmw_lt hf h2) hcd
    have rs : ∀ {u v}, MM.RpoStar (LD.ExeOf grid T) u v → u = v ∨ Lt u v := fun {u v} h' => by
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (tc_lt (fun _ _ h => srpo hf h) h')
    rcases rs hc with rfl | h3 <;> rcases rs hd with rfl | h4
    · exact hcd'
    · exact lt_trans hcd' h4
    · exact lt_trans h3 hcd'
    · exact lt_trans (lt_trans h3 hcd') h4

theorem wat_of {w : Nat × Nat} (hw : MM.IsW (LD.ExeOf grid T) w) : w.1 < grid ∧ WAt (T := T) w (T w.1)[w.2]!.addr := by
  obtain ⟨k, i⟩ := w
  obtain ⟨hk, hi, hk'⟩ := isW_iff.mp hw
  exact ⟨hk, hi, hk', rfl⟩

/-- **The sequential execution is consistent.** -/
theorem sconsistent (hf : SFacts grid T init) : MM.Consistent (LD.ExeOf grid T) (sX grid T) init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads-from is well formed
    rintro ⟨k, i⟩ hr
    obtain ⟨hk, hi, hrk⟩ := isR_iff.mp hr
    cases h : (sX grid T).rf (k, i) with
    | some w =>
      obtain ⟨_, _, _, hlt, ⟨hw1, hw2, hw3⟩, _⟩ := srf_some (h : sRf grid T (k, i) = some w)
      obtain ⟨j, m⟩ := w
      have hj : j < grid := by unfold Lt at hlt; simp only at hlt; omega
      refine ⟨isW_iff.mpr ⟨hj, hw1, hw2⟩, (sl_iff hj hk).mpr hw3, ?_⟩
      rw [ev_e grid T hj, ev_e grid T hk]
      exact (srf_val hf (h : sRf grid T (k, i) = some (j, m))).symm
    | none =>
      show ((LD.ExeOf grid T).ev (k, i)).val = init ((LD.ExeOf grid T).ev (k, i)).addr
      rw [ev_e grid T hk]; simp only
      rw [hf.seq k hk i hi hrk, seqValue_app]
      unfold sX sRf at h
      simp only [hk, hi, hrk, and_self, if_true] at h
      cases hl : Disj.lastW ((T k).take i) (T k)[i]!.addr with
      | some m => rw [hl] at h; cases h
      | none => rw [hl] at h; simp only at h ⊢; rw [seqValue_PP, h]
  · -- coherence is a strict order on writes
    refine ⟨fun a b h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩, fun a h => lt_irrefl h.1, fun a b c h1 h2 =>
      ⟨lt_trans h1.1 h2.1, h1.2.1, h2.2.2.1, ?_⟩⟩
    have e1 := h1.2.2.2; have e2 := h2.2.2.2
    unfold MM.SameLoc at e1 e2 ⊢; rw [e1, e2]
  · -- every two overlapping writes are ordered
    rintro ⟨ka, ia⟩ ⟨kb, ib⟩ ha hb hs hne _
    have hs' : MM.SameLoc (LD.ExeOf grid T) (kb, ib) (ka, ia) := by unfold MM.SameLoc at hs ⊢; exact hs.symm
    rcases Nat.lt_trichotomy ka kb with h | h | h
    · exact Or.inl ⟨Or.inl h, ha, hb, hs⟩
    · subst h
      have hii : ia ≠ ib := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hii with h | h
      · exact Or.inl ⟨Or.inr ⟨rfl, h⟩, ha, hb, hs⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, h⟩, hb, ha, hs'⟩
    · exact Or.inr ⟨Or.inl h, hb, ha, hs'⟩
  · -- coherence contains happens-before
    intro a b ha hb hs hh
    exact ⟨shb hf hh, ha, hb, hs⟩
  · -- atomicity
    rintro ⟨kr, ir⟩ w hrw
    obtain ⟨hw1, hw2, haddr⟩ := srmw hf hrw
    obtain ⟨kw, iw⟩ := w
    simp only at hw1 hw2 haddr
    subst kw; subst iw
    obtain ⟨hkr, hir, hrk⟩ := isR_iff.mp hrw.1
    have hwW := hrw.2.1
    refine ⟨fun w' hw' => ?_, fun W hW hne _ => ?_⟩
    · obtain ⟨_, _, _, hlt, ⟨hx1, hx2, hx3⟩, _⟩ := srf_some (hw' : sRf grid T (kr, ir) = some w')
      obtain ⟨j, m⟩ := w'
      have hj : j < grid := by unfold Lt at hlt; simp only at hlt; omega
      refine ⟨lt_trans hlt (Or.inr ⟨rfl, by simp⟩), isW_iff.mpr ⟨hj, hx1, hx2⟩, hwW, (sl_iff hj hkr).mpr (by rw [hx3, haddr])⟩
    · obtain ⟨kW, iW⟩ := W
      obtain ⟨hkW, hiW, hWk⟩ := isW_iff.mp hW
      have before : ∀ (hc : sCo grid T (kW, iW) (kr, ir + 1)), Lt (kW, iW) (kr, ir) ∧ WAt (T := T) (kW, iW) (T kr)[ir]!.addr := by
        intro hc
        obtain ⟨hl, _, _, hsl⟩ := hc
        have ha := (sl_iff hkW hkr).mp hsl
        refine ⟨?_, hiW, hWk, by rw [ha, haddr]⟩
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact Or.inl hl
        · simp only at hl1 hl2; subst hl1
          have : iW ≠ ir := by intro h; subst h; rw [hrk] at hWk; cases hWk
          exact Or.inr ⟨rfl, by simp only; omega⟩
      cases h : (sX grid T).rf (kr, ir) with
      | some w' =>
        simp only
        rintro ⟨c1, c2⟩
        obtain ⟨hb1, hb2⟩ := before c2
        obtain ⟨_, _, _, _, _, hmax⟩ := srf_some (h : sRf grid T (kr, ir) = some w')
        rcases hmax _ hb1 hb2 with h3 | h3
        · exact lt_irrefl (lt_trans c1.1 h3)
        · subst h3; exact lt_irrefl c1.1
      | none =>
        simp only
        intro c2
        obtain ⟨hb1, hb2⟩ := before c2
        exact srf_none hkr hir hrk h _ hb1 hb2
  · -- causality
    intro a b hc hh
    have hba := shb hf hh
    rcases hc with h | h | ⟨har, hbw, hsl, _, hm⟩
    · exact lt_irrefl (lt_trans (srf_lt h) hba)
    · exact lt_irrefl (lt_trans h.1 hba)
    · obtain ⟨ka, ia⟩ := a
      obtain ⟨hka, hia, hrk⟩ := isR_iff.mp har
      obtain ⟨hkb, hb⟩ := wat_of hbw
      have hadd := (sl_iff hka hkb).mp hsl
      have hb' : WAt (T := T) b (T ka)[ia]!.addr := ⟨hb.1, hb.2.1, by rw [hb.2.2, hadd]⟩
      cases h : (sX grid T).rf (ka, ia) with
      | some w' =>
        rw [h] at hm
        obtain ⟨_, _, _, _, _, hmax⟩ := srf_some (h : sRf grid T (ka, ia) = some w')
        rcases hmax b hba hb' with h3 | h3
        · exact lt_irrefl (lt_trans hm.1 h3)
        · subst h3; exact lt_irrefl hm.1
      | none => exact srf_none hka hia hrk h b hba hb'
  · -- no thin air
    intro i hc
    refine lt_irrefl (tc_lt (fun a b h => ?_) hc)
    rcases h with h | h | h
    · exact spo hf h
    · exact srf_lt h
    · exact srmw_lt hf h

end


/-! ### Chained block runs -/

/-- Memory agrees with the writes of a trace after the prefix `P`. -/
def MI (P : List Event) (s : HS) : Prop := ∀ x, s.mem.getD x (s.init x) = seqValue (P ++ s.trace.toList) s.init x

def SeqP (P tr : List Event) (init : Nat → Nat) : Prop :=
  ∀ i < tr.length, tr[i]!.kind = .read → tr[i]!.val = seqValue (P ++ tr.take i) init tr[i]!.addr

theorem seqP_push {P tr : List Event} {init : Nat → Nat} (h : SeqP P tr init) (e : Event)
    (he : e.kind = .read → e.val = seqValue (P ++ tr) init e.addr) : SeqP P (tr ++ [e]) init := by
  intro i hi hk
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < tr.length
  · have g : (tr ++ [e])[i]! = tr[i]! := by
      rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hlt, List.getElem_append_left hlt]
    rw [g] at hk ⊢
    rw [List.take_append_of_le_length (by omega)]
    exact h i hlt hk
  · have hi' : i = tr.length := by omega
    subst hi'
    have g : (tr ++ [e])[tr.length]! = e := by rw [getElem!_pos _ _ (by simp)]; simp
    rw [g] at hk ⊢
    rw [List.take_left]
    exact he hk

/-- **Canonical runs from memory left by a prefix read the latest write of prefix and run.** -/
theorem canon_seqP {o : Oracle} (ho : o.read = none) (P : List Event) : ∀ (t : Eff α) (s : HS), MI P s →
    SeqP P s.trace.toList s.init → MI P (handle o t s).2 ∧ SeqP P (handle o t s).2.trace.toList s.init := by
  intro t
  induction t with
  | ret | fail => intro s hm h; simpa [handle] using ⟨hm, h⟩
  | fresh k ih => intro s hm h; simp only [handle]; exact ih _ _ hm h
  | read a e d k ih =>
    intro s hm h; simp only [handle]; split
    · exact ⟨hm, h⟩
    · have hv : o.answer s (s.readEv a d) = (s.readEv a d).val := V1.answer_canon ho _ _
      refine ih _ _ (fun x => ?_) ?_
      · show s.mem.getD x (s.init x) = seqValue (P ++ (s.trace.push _).toList) s.init x
        rw [Array.toList_push, ← List.append_assoc, seqValue_append_read _ _ _ _ (by simp [HS.readEv, HS.event])]
        exact hm x
      · show SeqP P (s.trace.push { s.readEv a d with val := o.answer s (s.readEv a d) }).toList s.init
        rw [Array.toList_push]
        refine seqP_push h _ fun _ => ?_
        rw [hv]; simp only [HS.readEv, HS.event]
        exact hm a
  | write a e v d k ih =>
    intro s hm h; simp only [handle]; split
    · exact ⟨hm, h⟩
    · refine ih _ (fun x => ?_) ?_
      · show (s.mem.insert a v).getD x (s.init x) = seqValue (P ++ (s.trace.push (s.event .write a v d)).toList) s.init x
        rw [Array.toList_push, ← List.append_assoc, seqValue_append_write _ _ _ _ (by simp [HS.event]), Std.HashMap.getD_insert]
        simp only [HS.event, beq_iff_eq]
        split <;> simp_all [hm x]
      · show SeqP P (s.trace.push (s.event .write a v d)).toList s.init
        rw [Array.toList_push]
        exact seqP_push h _ fun hk => by simp [HS.event] at hk
  | unspec k ih => intro s hm h; simp only [handle]; exact ih _ _ hm h
  | order n k ih => intro s hm h; simp only [handle]; exact ih _ _ hm h
  | setBlk b k ih => intro s hm h; simp only [handle]; exact ih _ hm h
  | attr b k ih => intro s hm h; simp only [handle]; exact ih _ hm h
  | tick k ih => intro s hm h; simp only [handle]; exact ih _ _ hm h

/-- States equal but for memory. -/
def EqM (s s' : HS) : Prop :=
  s'.allocs = s.allocs ∧ s'.trace = s.trace ∧ s'.blk = s.blk ∧ s'.cur = s.cur ∧ s'.next = s.next ∧
    s'.nunspec = s.nunspec ∧ s'.nreduce = s.nreduce ∧ s'.attr = s.attr

/-- **Runs whose reads come from the oracle alone do not depend on memory.** -/
theorem memfree {o : Oracle} {f : List Event → Event → Nat} (hf : o.read = some f) (hfe : ∀ tr e e', f tr e = f tr e') :
    ∀ (t : Eff α) (s s' : HS), EqM s s' → (handle o t s').1 = (handle o t s).1 ∧ EqM (handle o t s).2 (handle o t s').2 := by
  intro t
  induction t with
  | ret | fail => intro s s' h; exact ⟨rfl, h⟩
  | fresh k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; rw [h5]
    exact ih _ _ _ ⟨h1, h2, h3, by simp [HS.fresh, h5], by simp [HS.fresh, h5], h6, h7, h8⟩
  | read a e d k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; rw [h1]
    split
    · exact ⟨rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    · have ha : o.answer s' (s'.readEv a d) = o.answer s (s.readEv a d) := by
        simp only [Oracle.answer, hf, h2]; exact hfe _ _ _
      rw [ha]
      refine ih _ _ _ ⟨h1, ?_, h3, h4, h5, h6, h7, rfl⟩
      simp only [HS.pushRead, HS.readEv, HS.event, h2, h3, h4, h8]
  | write a e v d k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; rw [h1]
    split
    · exact ⟨rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    · refine ih _ _ ⟨h1, ?_, h3, h4, h5, h6, h7, rfl⟩
      simp only [HS.pushWrite, HS.event, h2, h3, h4, h8]
  | unspec k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; rw [h6]
    exact ih _ _ _ ⟨h1, h2, h3, h4, h5, by simp [h6], h7, h8⟩
  | order n k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; rw [h7]
    exact ih _ _ _ ⟨h1, h2, h3, h4, h5, h6, by simp [h7], h8⟩
  | setBlk b k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; exact ih _ _ ⟨h1, h2, rfl, h4, h5, h6, h7, h8⟩
  | tick k ih => intro s s' h; simp only [handle]; exact ih () s s' h
  | attr b k ih =>
    intro s s' h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [handle]; exact ih _ _ ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩


section
variable (fm : FloatModel) (K : Kernel) (L : Launch)

def bc : Oracle := LockSafe.b0.toOracle.canon

/-- The memory before block `k` when the blocks run one after another. -/
def sMem : Nat → Std.HashMap Nat Nat
  | 0 => {}
  | k + 1 => (handle bc (blockTree fm K L k) { L.initState with mem := sMem k }).2.mem

/-- Block `k` run canonically on the memory the blocks before it left. -/
def sRun (k : Nat) : Except Fail (SCtrl × List Val) × HS := handle bc (blockTree fm K L k) { L.initState with mem := sMem fm K L k }

def sT (k : Nat) : List Event := (sRun fm K L k).2.trace.toList

theorem sMem_mi : ∀ k, MI (PP (sT fm K L) k) { L.initState with mem := sMem fm K L k } := by
  intro k
  induction k with
  | zero => intro x; simp [sMem, PP, seqValue, Launch.initState, HS.init]
  | succ k ih =>
    intro x
    have := (canon_seqP (o := bc) rfl (PP (sT fm K L) k) (blockTree fm K L k) _ ih
      (by intro i hi; simp [Launch.initState] at hi)).1 x
    rw [handle_init] at this
    simp only [sMem, PP]
    simpa [sT, sRun, Launch.initState, HS.init] using this

theorem sT_seq (k : Nat) : SeqP (PP (sT fm K L) k) (sT fm K L k) L.init := by
  have := (canon_seqP (o := bc) rfl (PP (sT fm K L) k) (blockTree fm K L k) _ (sMem_mi fm K L k)
    (by intro i hi; simp [Launch.initState] at hi)).2
  exact this

/-- The replay oracle of the chained run of block `k`. -/
def sO (k : Nat) : BlockOracle :=
  { ans := fun j => ((((sT fm K L k).filter (fun e => e.kind == .read))[j]?).map Event.val).getD 0 }

theorem sO_run (k : Nat) : (blockRun fm K L k (sO fm K L k)).1 = (sRun fm K L k).1 ∧
    (blockRun fm K L k (sO fm K L k)).2.trace.toList = sT fm K L k := by
  have hc : (sO fm K L k).toOracle.canon = bc := rfl
  -- replay on the chained start state
  have hr : handle (sO fm K L k).toOracle (blockTree fm K L k) { L.initState with mem := sMem fm K L k } = sRun fm K L k := by
    rw [replay (o := (sO fm K L k).toOracle) rfl, hc]
    · rfl
    · intro i _ hi hrk
      rw [hc] at hi hrk ⊢
      show ((((sT fm K L k).filter (fun e => e.kind == .read))[_]?).map Event.val).getD 0 = _
      have := filter_count _ i hi hrk
      simp only [sT, sRun] at this ⊢
      rw [this]; rfl
  -- memory does not matter for an oracle that answers every read
  have hm := memfree (o := (sO fm K L k).toOracle) rfl (fun _ _ _ => rfl) (blockTree fm K L k)
    { L.initState with mem := sMem fm K L k } L.initState ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold blockRun
  rw [hm.1, hr]
  refine ⟨rfl, ?_⟩
  rw [hm.2.2.1, hr]; rfl

/-- **Full-model definedness is not vacuous for kernels whose blocks complete one after another**
(contended locks included): the chained block runs, each read reading the latest earlier write in
block order, form a legal execution in which every block completes. -/
theorem nonvacuous_seq (hok : ∀ k < L.grid, BlockOk (sRun fm K L k)) (hadj : ∀ k < L.grid, RmwAdj (sT fm K L k)) :
    ∃ os : Nat → BlockOracle, ∃ H : Nat → List Event, HavocOk (fun k => blockRun fm K L k (os k)) H ∧
      MM.Legal (execOf L (fun k => blockRun fm K L k (os k)) H) L.init ∧ ∀ k < L.grid, BlockOk (blockRun fm K L k (os k)) := by
  refine ⟨sO fm K L, fun _ => [], fun _ => ⟨fun _ => rfl, fun _ he => by simp at he⟩, ?_, fun k hk => ?_⟩
  · rw [LD.execOf_nil L _ _ (fun _ _ => rfl)]
    have hT : (fun k => (blockRun fm K L k (sO fm K L k)).2.trace.toList) = sT fm K L := by
      funext k; exact (sO_run fm K L k).2
    rw [hT]
    have hf : SFacts L.grid (sT fm K L) L.init := by
      refine ⟨fun k _ => ?_, fun k _ e he => ?_, fun k _ i hi hr => sT_seq fm K L k i hi hr, hadj⟩
      · have := (Disj.run_good fm K L k (sO fm K L k)).2.2.2
        rwa [(sO_run fm K L k).2] at this
      · have := (Disj.run_good fm K L k (sO fm K L k)).2.1
        rw [(sO_run fm K L k).2] at this
        exact (this e he).2
    exact ⟨sX L.grid (sT fm K L), sconsistent hf⟩
  · obtain ⟨c, vs, h1, h2⟩ := hok k hk
    exact ⟨c, vs, by rw [(sO_run fm K L k).1]; exact h1, h2⟩

/-! #### The executable check -/

def rmwAdjB (T : List Event) : Bool :=
  let A := T.toArray
  let R := (List.range A.size).filter fun i => A[i]!.rmw.isSome
  R.all fun i => R.all fun j => !(decide (A[i]!.kind = .read) && decide (A[j]!.kind = .write) && A[i]!.inst == A[j]!.inst &&
    A[i]!.rmw == A[j]!.rmw) || (j == i + 1 && A[j]!.addr == A[i]!.addr)

theorem rmwAdjB_sound {T : List Event} (h : rmwAdjB T = true) : RmwAdj T := by
  intro i j hi hj hr hw hin hs hrm
  simp only [rmwAdjB, List.all_eq_true, List.mem_filter, List.mem_range, List.size_toArray, LD.arr_get] at h
  have hsj : T[j]!.rmw.isSome = true := by rw [← hrm]; exact hs
  have := h i ⟨hi, hs⟩ j ⟨hj, hsj⟩
  simp only [hr, hw, hin, hrm, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- Run the blocks one after another, checking each completes and pairs its atomic lanes. -/
def seqChk : Nat → Nat → Std.HashMap Nat Nat → Bool
  | 0, _, _ => true
  | n + 1, k, M =>
    let r := handle bc (blockTree fm K L k) { L.initState with mem := M }
    LockSafe.blockOkB r && rmwAdjB r.2.trace.toList && seqChk n (k + 1) r.2.mem

theorem seqChk_sound : ∀ n k, seqChk fm K L n k (sMem fm K L k) = true →
    ∀ j, k ≤ j → j < k + n → BlockOk (sRun fm K L j) ∧ RmwAdj (sT fm K L j)
  | 0, _, _, j, h1, h2 => by omega
  | n + 1, k, h, j, h1, h2 => by
    simp only [seqChk, Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, hr⟩ := h
    by_cases hj : j = k
    · subst hj; exact ⟨LockSafe.blockOk_of_blockOkB hb, rmwAdjB_sound ha⟩
    · exact seqChk_sound n (k + 1) hr j (by omega) (by omega)

def seqB : Bool := seqChk fm K L L.grid 0 {}

theorem seqB_sound (h : seqB fm K L = true) :
    ∃ os : Nat → BlockOracle, ∃ H : Nat → List Event, HavocOk (fun k => blockRun fm K L k (os k)) H ∧
      MM.Legal (execOf L (fun k => blockRun fm K L k (os k)) H) L.init ∧ ∀ k < L.grid, BlockOk (blockRun fm K L k (os k)) :=
  nonvacuous_seq fm K L (fun k hk => (seqChk_sound fm K L _ 0 h k (by omega) (by omega)).1)
    (fun k hk => (seqChk_sound fm K L _ 0 h k (by omega) (by omega)).2)

end

end TIV.Meta.NV

namespace TIV.Meta.NV

/-! ### Non-vacuous certificates -/

/-- Some choice of block oracles and no havoc gives a legal execution in which every block completes. -/
def NonVac (fm : FloatModel) (P : Op) (L : Launch) : Prop :=
  ∃ K, elabKernel P = some K ∧ ∃ os : Nat → BlockOracle, ∃ H : Nat → List Event,
    HavocOk (fun k => blockRun fm K L k (os k)) H ∧ MM.Legal (execOf L (fun k => blockRun fm K L k (os k)) H) L.init ∧
    ∀ k < L.grid, BlockOk (blockRun fm K L k (os k))

theorem canon_weak (fm : FloatModel) (K : Kernel) (L : Launch) (h : V1.weakT K.body = true) (k : Nat) (b : BlockOracle) :
    Weak.AllWeak (Disj.canonRun fm K L k b).2.trace.toList := by
  have hn : V1.NoAT (blockTree fm K L k) := V1.noat_bind (.setBlk (.ret _)) fun _ => V1.exec_noat fm _ _ h _
  have := (V1.noat_weak b.toOracle.canon hn L.initState rfl).2
  simp only [newEvs, Launch.initState] at this
  simpa [Disj.canonRun, Launch.initState] using this

/-- **v1-defined kernels that pass the transfer check are non-vacuously defined in the full model.** -/
theorem nonvac_of_v1 (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (h : V1.transferB P = true)
    (hD : Defined fm P L) : NonVac fm P L := by
  unfold V1.transferB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨outs, ht⟩, hw⟩ := h
    have hd := V1.disjointOK_of_v1 fm hm P L K hK outs ht (V1.run_weak fm _ P L K hK hw) hD
    exact ⟨K, hK, nonvacuous fm K L hd fun k _ => rmwAdj_of_weak (canon_weak fm K L hw k _)⟩

/-- A full-model certificate with a witness that its definedness is not vacuous. -/
def TIVVerifiedFN (P Q : Op) (C : Launch → Prop) : Prop :=
  (∀ fm, RefinesF fm P Q C) ∧ ∃ L, C L ∧ DefinedF execModel P L ∧ NonVac execModel P L

/-- **Every v1 certificate is a non-vacuous full-model certificate** for a source passing `transferB`. -/
theorem verified_full_nv (P Q : Op) (C : Launch → Prop) (hv : TIVVerified P Q C) (hc : Check.check P Q = true)
    (h : V1.transferB P = true) : TIVVerifiedFN P Q C := by
  obtain ⟨_, L, hL, hD⟩ := hv
  exact ⟨fun fm => check_refinesF fm P Q hc C, L, hL, V1.defined_full_of execModel execModel_mmaSize P L h hD,
    nonvac_of_v1 execModel execModel_mmaSize P L h hD⟩

/-- Some admitted argument list's zero launch runs its blocks to completion one after another. -/
def nonvacB (c : Contract.Contract) (P : Op) : Bool :=
  match elabKernel P with
  | none => false
  | some K => (argCands c).any fun args => c.admitsLaunch (zeroLaunch c args) && seqB execModel K (zeroLaunch c args)

/-- **A launch the contract admits has a legal execution in which every block completes.** -/
theorem nonvacB_sound (c : Contract.Contract) (P : Op) (h : nonvacB c P = true) :
    ∃ L, c.admitsLaunch L = true ∧ NonVac execModel P L := by
  unfold nonvacB at h
  split at h
  · cases h
  · rename_i K hK
    obtain ⟨args, _, ha⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at ha
    exact ⟨zeroLaunch c args, ha.1, K, hK, seqB_sound execModel K _ ha.2⟩

end TIV.Meta.NV
