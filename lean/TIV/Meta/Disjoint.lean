/-
Block-disjoint safety.

If every tile block's canonical run (reads return the block's own sequential memory) completes, is
v1-race-free and makes no unspecified or order choice, and no two blocks' canonical traces access
one location with a write, then the program is defined in the full memory model (`DefinedF`).

Proof: in a legal execution, suppose some block's run deviates from its canonical run. Take a
deviating read `d` minimal in program order, reads-from and RMW order (acyclic, MD-23). Each
possible source of `d` contradicts something: an own earlier write (coherence and causality, with the
canonical trace race-free), the initial value (causality), an own later event (MD-23, through program
order or RMW order with the instance structure of `TokClosed`), another block's canonical part
(disjointness), another block's events after its own deviation or its havoc (minimality). So every
run is canonical, no block is undefined, and the execution is race-free.
-/
import TIV.Meta.Deviation
import TIV.Meta.RaceFastA

namespace TIV.Meta.Disj

open TIV TIV.Sem TIV.Meta TIV.Meta.Tok TIV.Meta.Dev

/-! ### A minimal element of an acyclic relation on a finite list -/

theorem exists_minimal {α : Type} (R : α → α → Prop) (hac : ∀ x, ¬ Relation.TransGen R x x) :
    ∀ (l : List α), l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, ¬ Relation.TransGen R y m
  | [], h => absurd rfl h
  | a :: t, _ => by
    by_cases ht : t = []
    · subst ht
      exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact hac _⟩
    · obtain ⟨m, hm, hmin⟩ := exists_minimal R hac t ht
      by_cases ham : Relation.TransGen R a m
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; exact hac _
        · intro hya; exact hmin y hy (hya.trans ham)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; exact ham
        · exact hmin y hy

/-! ### Lists -/

theorem getD_append_left {l1 l2 : List Event} {i : Nat} (h : i < l1.length) : (l1 ++ l2).getD i default = l1[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]; rfl

theorem getD_mid (p q : List Event) (e : Event) : (p ++ e :: q).getD p.length default = e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp

/-- The position of the last write to `x`. -/
def lastW (l : List Event) (x : Nat) : Option Nat :=
  ((List.range l.length).filter fun i => isWriteTo x (MM.ev l i)).getLast?

theorem seqValue_lastW (l : List Event) (init : Nat → Nat) (x : Nat) :
    seqValue l init x = match lastW l x with
      | some m => (MM.ev l m).val
      | none => init x := by
  have hf : l.filter (isWriteTo x) = ((List.range l.length).filter fun i => isWriteTo x (MM.ev l i)).map (MM.ev l) := by
    conv => lhs; arg 2; rw [Weak.trace_eq_map l]
    rw [List.filter_map]; rfl
  unfold seqValue lastW
  rw [hf, List.getLast?_map]
  cases ((List.range l.length).filter fun i => isWriteTo x (MM.ev l i)).getLast? <;> rfl

theorem lastW_spec {l : List Event} {x m : Nat} (h : lastW l x = some m) :
    m < l.length ∧ isWriteTo x (MM.ev l m) = true ∧ ∀ i < l.length, isWriteTo x (MM.ev l i) = true → i ≤ m := by
  have hm := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range] at hm
  refine ⟨hm.1, hm.2, fun i hi hw => ?_⟩
  exact Weak.le_of_getLast? _ ((List.pairwise_lt_range).filter _) m h i (by simp [List.mem_filter, hi, hw])

theorem lastW_none {l : List Event} {x : Nat} (h : lastW l x = none) : ∀ i < l.length, isWriteTo x (MM.ev l i) = false := by
  intro i hi
  cases hw : isWriteTo x (MM.ev l i)
  · rfl
  · unfold lastW at h
    rw [List.getLast?_eq_none_iff] at h
    have : i ∈ (List.range l.length).filter fun i => isWriteTo x (MM.ev l i) := by simp [List.mem_filter, hi, hw]
    rw [h] at this; cases this

/-! ### Canonical traces: happens-before follows the trace -/

/-- In a handler trace, an event never happens before an earlier one. -/
theorem hb_forward {s : HS} (hg : Good s) {i j : Nat} (hi : i < s.trace.toList.length) (hj : j < s.trace.toList.length)
    (hij : i < j) : hb (MM.ev s.trace.toList j) (MM.ev s.trace.toList i) = false := by
  cases h : hb (MM.ev s.trace.toList j) (MM.ev s.trace.toList i)
  · rfl
  · exfalso
    have hlt := hb_inst_lt s hg _ _ (Weak.ev_mem hi) h
    have hmono := List.pairwise_iff_getElem.mp hg.2.2.2 i j hi hj hij
    rw [Weak.ev_eq hi, Weak.ev_eq hj] at hlt
    omega

/-- In a race-free handler trace, an earlier access conflicting with a later one happens before it. -/
theorem hb_of_conflict {s : HS} (hg : Good s) (hrf : RaceFree s.trace.toList) {i j : Nat}
    (hi : i < s.trace.toList.length) (hj : j < s.trace.toList.length) (hij : i < j)
    (hc : conflict (MM.ev s.trace.toList i) (MM.ev s.trace.toList j) = true) :
    hb (MM.ev s.trace.toList i) (MM.ev s.trace.toList j) = true := by
  rw [Weak.raceFree_iff] at hrf
  rw [Weak.ev_eq hi, Weak.ev_eq hj] at hc ⊢
  rcases hrf i j hi hj hij hc with h | h
  · exact h
  · have := hb_forward hg hi hj hij
    rw [Weak.ev_eq hi, Weak.ev_eq hj] at this
    rw [this] at h; cases h

/-- With race freedom up to RMW pairs: an earlier write conflicting with a later access happens
before it. -/
theorem hb_of_conflictA {s : HS} (hg : Good s) (hrf : RaceFreeA s.trace.toList) {i j : Nat}
    (hi : i < s.trace.toList.length) (hj : j < s.trace.toList.length) (hij : i < j)
    (hw : (MM.ev s.trace.toList i).kind = .write)
    (hc : conflict (MM.ev s.trace.toList i) (MM.ev s.trace.toList j) = true) :
    hb (MM.ev s.trace.toList i) (MM.ev s.trace.toList j) = true := by
  have h2 := List.pairwise_iff_getElem.mp hrf i j hi hj hij
  rw [Weak.ev_eq hi] at hw
  rw [Weak.ev_eq hi, Weak.ev_eq hj] at hc ⊢
  rcases h2 hc with h | h | h
  · exact h
  · have := hb_forward hg hi hj hij
    rw [Weak.ev_eq hi, Weak.ev_eq hj] at this
    rw [this] at h; cases h
  · simp only [RmwRW, Bool.and_eq_true, beq_iff_eq] at h
    rw [hw] at h; cases h.1.1.1.1.1.1

/-! ### The theorem -/

section
variable (fm : FloatModel) (K : Kernel) (L : Launch)

/-- The canonical run of tile block `k` with the choices (unspecified values, reduction orders) of
`b`: each read returns the block's own sequential memory. -/
def canonRun (k : Nat) (b : BlockOracle) : Except Fail (SCtrl × List Val) × HS :=
  handle b.toOracle.canon (blockTree fm K L k) L.initState

/-- The hypotheses of block-disjoint safety for one launch, for every choice of unspecified values and
reduction orders. -/
structure DisjointOK : Prop where
  ok : ∀ k < L.grid, ∀ b, BlockOk (canonRun fm K L k b)
  rf : ∀ k < L.grid, ∀ b, RaceFreeA (canonRun fm K L k b).2.trace.toList
  dis : ∀ j < L.grid, ∀ k < L.grid, j ≠ k → ∀ bj bk, ∀ a ∈ (canonRun fm K L j bj).2.trace.toList,
    ∀ b ∈ (canonRun fm K L k bk).2.trace.toList, a.addr = b.addr → a.kind = .read ∧ b.kind = .read

theorem good_init : Good L.initState := good_initial _

theorem canon_good (k : Nat) (b : BlockOracle) : Good (canonRun fm K L k b).2 := good_final _ _ _ (good_init L)

theorem run_good (k : Nat) (b : BlockOracle) : Good (blockRun fm K L k b).2 := good_final _ _ _ (good_init L)

theorem init_trace : L.initState.trace.toList = [] := rfl

theorem init_init : L.initState.init = L.init := rfl

theorem execOf_ev {R : Nat → Except Fail (SCtrl × List Val) × HS} {H : Nat → List Event} {k i : Nat}
    (hk : k < L.grid) : (execOf L R H).ev (k, i) = { ((R k).2.trace.toList ++ H k).getD i default with blk := k } := by
  simp [execOf, hk]

/-- A deviating read of block `n.1`, at position `n.2` of its run. -/
def IsDev (os : Nat → BlockOracle) (n : Nat × Nat) : Prop :=
  n.1 < L.grid ∧ ∃ (p : List Event) (e : Event) (c : Nat) (qR qC : List Event), e.kind = .read ∧ e.val ≠ c ∧
    c = seqValue p L.init e.addr ∧ (blockRun fm K L n.1 (os n.1)).2.trace.toList = p ++ e :: qR ∧
    (canonRun fm K L n.1 (os n.1)).2.trace.toList = p ++ { e with val := c } :: qC ∧ n.2 = p.length

theorem dev_of_ne (h : DisjointOK fm K L) (os : Nat → BlockOracle) {k : Nat} (hk : k < L.grid)
    (hne : blockRun fm K L k (os k) ≠ canonRun fm K L k (os k)) : ∃ i, IsDev fm K L os (k, i) := by
  rcases deviation (os k).toOracle (blockTree fm K L k) L.initState (good_init L) with h' | h'
  · exact absurd h' hne
  · obtain ⟨p, e, c, hkd, hv, hc, ⟨qR, hR⟩, ⟨qC, hC⟩⟩ := h'
    rw [init_trace] at hR hC hc
    rw [init_init] at hc
    exact ⟨p.length, hk, p, e, c, qR, qC, hkd, hv, by simpa using hc, by simpa [blockRun] using hR,
      by simpa [canonRun] using hC, rfl⟩

end

section
variable (fm : FloatModel) (K : Kernel) (L : Launch)

/-- The block runs of one choice of block oracles. -/
abbrev runsOf (os : Nat → BlockOracle) : Nat → Except Fail (SCtrl × List Val) × HS := fun k => blockRun fm K L k (os k)

/-- **Every run is canonical** in a legal execution of a block-disjoint launch. -/
theorem runs_canonical (h : DisjointOK fm K L) (os : Nat → BlockOracle) (H : Nat → List Event)
    (hH : HavocOk (runsOf fm K L os) H) (X : MM.Witness (Nat × Nat))
    (hX : MM.Consistent (execOf L (runsOf fm K L os) H) X L.init) :
    ∀ k < L.grid, blockRun fm K L k (os k) = canonRun fm K L k (os k) := by
  classical
  apply Classical.byContradiction
  intro hne
  have ⟨k0, hk0, hne0⟩ : ∃ k, k < L.grid ∧ blockRun fm K L k (os k) ≠ canonRun fm K L k (os k) :=
    Classical.byContradiction fun hn => hne fun k hk => Classical.byContradiction fun h' => hn ⟨k, hk, h'⟩
  let G := execOf L (runsOf fm K L os) H
  let Rel : Nat × Nat → Nat × Nat → Prop := fun a b => MM.Po G a b ∨ MM.Rf X a b ∨ MM.Rmw G a b
  have hac : ∀ x, ¬ Relation.TransGen Rel x x := hX.2.2.2.2.2.2
  -- the deviating reads, as a finite list of names
  let names := (List.range L.grid).flatMap fun k =>
    (List.range (blockRun fm K L k (os k)).2.trace.toList.length).map fun i => (k, i)
  let devs := names.filter fun n => decide (IsDev fm K L os n)
  have hmemdev : ∀ n, IsDev fm K L os n → n ∈ devs := by
    intro n hn
    have hn' := hn
    obtain ⟨hk, p, e, c, qR, qC, _, _, _, hR, _, hi⟩ := hn
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨n.1, List.mem_range.mpr hk, List.mem_map.mpr ⟨n.2, ?_, rfl⟩⟩, by simpa using hn'⟩
    rw [List.mem_range, hR, hi]; simp
  obtain ⟨i0, hi0⟩ := dev_of_ne fm K L h os hk0 hne0
  obtain ⟨d, hdm, hmin⟩ := exists_minimal Rel hac devs (List.ne_nil_of_mem (hmemdev _ hi0))
  have hdd : IsDev fm K L os d := by simpa using (List.mem_filter.mp hdm).2
  obtain ⟨k, i⟩ := d
  obtain ⟨hk, p, e, c, qR, qC, hke, hve, hce, hR, hC, hi⟩ := hdd
  simp only at hk hR hC hi
  subst hi
  -- basic facts
  have hgR := run_good fm K L k (os k)
  have hgC := canon_good fm K L k (os k)
  have htR := (block_run_ok (os k).toOracle fm K L k L.initState (trOK_init L))
  have hev : ∀ m, G.ev (k, m) = { ((p ++ e :: qR) ++ H k).getD m default with blk := k } := by
    intro m; show (execOf L _ H).ev (k, m) = _; rw [execOf_ev L hk]; simp only [runsOf]; rw [hR]
  have hevd : G.ev (k, p.length) = { e with blk := k } := by
    rw [hev]; simp only [List.append_assoc, List.cons_append, getD_mid]
  have hlenR : (blockRun fm K L k (os k)).2.trace.toList.length = p.length + 1 + qR.length := by rw [hR]; simp; omega
  have hdomd : G.dom (k, p.length) := ⟨hk, by show _ < ((blockRun fm K L k (os k)).2.trace.toList ++ H k).length; rw [List.length_append, hlenR]; omega⟩
  have hRd : MM.IsR G (k, p.length) := ⟨hdomd, by rw [hevd]; exact hke⟩
  -- positions in the prefix are canonical events
  have hevp : ∀ m < p.length, G.ev (k, m) = { MM.ev p m with blk := k } := by
    intro m hm
    rw [hev, List.append_assoc, getD_append_left hm]; unfold MM.ev; rw [Weak.getD_lt hm]
  have hCp : ∀ m < p.length, MM.ev (canonRun fm K L k (os k)).2.trace.toList m = MM.ev p m := by
    intro m hm; unfold MM.ev; rw [hC, getD_append_left hm, Weak.getD_lt hm]
  have hCd : MM.ev (canonRun fm K L k (os k)).2.trace.toList p.length = { e with val := c } := by unfold MM.ev; rw [hC, getD_mid]
  have hlenC : p.length < (canonRun fm K L k (os k)).2.trace.toList.length := by rw [hC]; simp
  have hdomk : ∀ m, m < p.length + 1 + qR.length + (H k).length → G.dom (k, m) := fun m hm =>
    ⟨hk, by show _ < ((blockRun fm K L k (os k)).2.trace.toList ++ H k).length; rw [List.length_append, hlenR]; omega⟩
  have hdomd : G.dom (k, p.length) := hdomk _ (by omega)
  have hRd : MM.IsR G (k, p.length) := ⟨hdomd, by rw [hevd]; exact hke⟩
  -- an earlier conflicting canonical access happens before in the full model
  have hbm : ∀ m m', m < m' → m' ≤ p.length → (MM.ev (canonRun fm K L k (os k)).2.trace.toList m).addr =
      (MM.ev (canonRun fm K L k (os k)).2.trace.toList m').addr → (MM.ev (canonRun fm K L k (os k)).2.trace.toList m).kind = .write →
      MM.Hb G X (k, m) (k, m') := by
    intro m m' hmm hm' ha hw
    have hc' := hb_of_conflictA hgC (h.rf k hk (os k)) (by omega) (by omega) hmm hw (by
      simp only [conflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Weak.kind_beq]; exact ⟨ha, Or.inl hw⟩)
    simp only [hb, rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc'
    have hgev : ∀ x ≤ p.length, (G.ev (k, x)).inst = (MM.ev (canonRun fm K L k (os k)).2.trace.toList x).inst ∧
        (G.ev (k, x)).deps = (MM.ev (canonRun fm K L k (os k)).2.trace.toList x).deps := by
      intro x hx
      rcases Nat.lt_or_eq_of_le hx with hx | hx
      · rw [hevp x hx, hCp x hx]; exact ⟨rfl, rfl⟩
      · subst hx; rw [hevd, hCd]; exact ⟨rfl, rfl⟩
    refine .single (Or.inl ⟨hdomk m (by omega), hdomk m' (by omega), ?_, ?_⟩)
    · show (G.ev (k, m)).blk = (G.ev (k, m')).blk
      simp only [G]; rw [execOf_ev L hk, execOf_ev L hk]
    · rw [(hgev m (by omega)).1, (hgev m' hm').2]; exact hc'.2
  have hcaus := hX.2.2.2.2.2.1
  have hcoh := hX.2.2.2.1
  have hseq := seqValue_lastW p L.init e.addr
  have hinstR := blockRun_inst fm K L k (os k)
  have hnextR : ∀ x ∈ (blockRun fm K L k (os k)).2.trace.toList, x.inst < (blockRun fm K L k (os k)).2.next :=
    fun x hx => (htR.1.1 x hx).2.1
  have he_mem : e ∈ (blockRun fm K L k (os k)).2.trace.toList := by rw [hR]; simp
  -- a path from `d` back to `d` is impossible; a path from another deviation to `d` contradicts minimality
  have cyc : ∀ w, Rel (k, p.length) w → MM.Rf X w (k, p.length) → False := fun w h1 h2 =>
    hac _ (Relation.TransGen.tail (.single h1) (Or.inr (Or.inl h2)))
  have key := hX.1 (k, p.length) hRd
  cases hrf : X.rf (k, p.length) with
  | none =>
    rw [hrf, hevd] at key
    simp only at key
    cases hl : lastW p e.addr with
    | none => rw [hl] at hseq; exact hve (key.trans (hce.trans hseq).symm)
    | some m =>
      obtain ⟨hm, hwm, _⟩ := lastW_spec hl
      obtain ⟨hkw, haw⟩ := Weak.isWriteTo_iff.mp hwm
      have hHb := hbm m p.length hm (Nat.le_refl _) (by rw [hCp m hm, hCd]; exact haw) (by rw [hCp m hm]; exact hkw)
      refine hcaus (k, p.length) (k, m) (Or.inr (Or.inr ⟨hRd, ⟨hdomk m (by omega), by rw [hevp m hm]; exact hkw⟩,
        by show (G.ev (k, p.length)).addr = (G.ev (k, m)).addr; rw [hevd, hevp m hm]; exact haw.symm,
        by intro h; cases h; omega, by rw [hrf]; trivial⟩)) hHb
  | some w =>
    rw [hrf] at key
    obtain ⟨hWw, hsl, hval⟩ := key
    obtain ⟨j, m⟩ := w
    have hjg : j < L.grid := hWw.1.1
    have hsl' : (G.ev (j, m)).addr = e.addr := by
      have h' : (G.ev (j, m)).addr = (G.ev (k, p.length)).addr := hsl
      rw [h', hevd]
    rw [hevd] at hval
    by_cases hjk : j = k
    · subst hjk
      rcases Nat.lt_trichotomy m p.length with hm | hm | hm
      · -- an own earlier write that is not the latest
        rw [hevp m hm] at hsl' hval
        have hkw : (MM.ev p m).kind = .write := by have := hWw.2; rw [hevp m hm] at this; exact this
        cases hl : lastW p e.addr with
        | none => have := lastW_none hl m hm; rw [Weak.isWriteTo_iff.mpr ⟨hkw, hsl'⟩] at this; cases this
        | some m' =>
          obtain ⟨hm', hwm', hle⟩ := lastW_spec hl
          obtain ⟨hkw', haw'⟩ := Weak.isWriteTo_iff.mp hwm'
          have hmm : m ≤ m' := hle m hm (Weak.isWriteTo_iff.mpr ⟨hkw, hsl'⟩)
          rw [hl] at hseq
          rcases Nat.lt_or_eq_of_le hmm with hmm | hmm
          · have h1 := hbm m m' hmm (by omega) (by rw [hCp m hm, hCp m' hm']; rw [hsl', haw']) (by rw [hCp m hm]; exact hkw)
            have hco := hcoh (j, m) (j, m') hWw ⟨hdomk m' (by omega), by rw [hevp m' hm']; exact hkw'⟩
              (by show (G.ev (j, m)).addr = (G.ev (j, m')).addr; rw [hevp m hm, hevp m' hm']; rw [hsl', haw']) h1
            have h2 := hbm m' p.length hm' (Nat.le_refl _) (by rw [hCp m' hm', hCd]; exact haw') (by rw [hCp m' hm']; exact hkw')
            exact hcaus (j, p.length) (j, m') (Or.inr (Or.inr ⟨hRd, ⟨hdomk m' (by omega), by rw [hevp m' hm']; exact hkw'⟩,
              by show (G.ev (j, p.length)).addr = (G.ev (j, m')).addr; rw [hevd, hevp m' hm']; exact haw'.symm,
              by intro h; cases h; omega, by rw [hrf]; exact hco⟩)) h2
          · subst hmm; exact hve (hval.symm.trans (hce.trans hseq).symm)
      · -- `d` itself is a read
        subst hm; have := hWw.2; rw [hevd] at this; rw [hke] at this; cases this
      · by_cases hmR : m < (blockRun fm K L j (os j)).2.trace.toList.length
        · -- an own later event
          have hevm : G.ev (j, m) = { MM.ev (blockRun fm K L j (os j)).2.trace.toList m with blk := j } := by
            show (execOf L _ H).ev (j, m) = _; rw [execOf_ev L hk]; simp only [runsOf]
            unfold MM.ev; rw [getD_append_left hmR]; rw [Weak.getD_lt hmR]
          have hpos : p.length < (blockRun fm K L j (os j)).2.trace.toList.length := by rw [hR]; simp
          have hmono := List.pairwise_iff_getElem.mp hgR.2.2.2 p.length m hpos hmR hm
          have hed : (blockRun fm K L j (os j)).2.trace.toList[p.length] = e := by simp [hR]
          rw [hed] at hmono
          rcases Nat.lt_or_eq_of_le hmono with hlt | heq
          · exact cyc (j, m) (Or.inl ⟨hdomd, hWw.1, by rw [hevd, hevm], by
              rw [hevd, hevm]; show e.inst < (MM.ev _ m).inst; rw [Weak.ev_eq hmR]; exact hlt⟩) hrf
          · have hw' := hWw.2; rw [hevm] at hw' hsl'
            obtain ⟨t, ht1, ht2⟩ := hinstR e he_mem _ (Weak.ev_mem hmR) hke hw'
              (by rw [Weak.ev_eq hmR]; exact heq)
            exact cyc (j, m) (Or.inr (Or.inr ⟨hRd, hWw, by rw [hevd, hevm], by
              rw [hevd, hevm]; show e.inst = (MM.ev _ m).inst; rw [Weak.ev_eq hmR]; exact heq,
              t, by rw [hevd]; exact ht1, by rw [hevm]; exact ht2⟩)) hrf
        · -- own havoc
          have hmH : m - (blockRun fm K L j (os j)).2.trace.toList.length < (H j).length := by
            have := hWw.1.2; simp only [G, execOf, runsOf, List.length_append] at this; omega
          have hevm : G.ev (j, m) = { (H j).getD (m - (blockRun fm K L j (os j)).2.trace.toList.length) default with blk := j } := by
            show (execOf L _ H).ev (j, m) = _; rw [execOf_ev L hk]; simp only [runsOf]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
          have hhav := (hH j).2 ((H j).getD (m - (blockRun fm K L j (os j)).2.trace.toList.length) default)
            (by rw [Weak.getD_lt hmH]; exact List.getElem_mem hmH)
          have hlt := hnextR e he_mem
          exact cyc (j, m) (Or.inl ⟨hdomd, hWw.1, by rw [hevd, hevm], by
            rw [hevd, hevm]; show e.inst < ((H j).getD _ default).inst; simp only [runsOf] at hhav; omega⟩) hrf
    · -- another block
      have hd'C : { e with val := c } ∈ (canonRun fm K L k (os k)).2.trace.toList := by rw [hC]; simp
      have hkw := hWw.2
      have hevj : ∀ x, G.ev (j, x) = { ((blockRun fm K L j (os j)).2.trace.toList ++ H j).getD x default with blk := j } := by
        intro x; show (execOf L _ H).ev (j, x) = _; rw [execOf_ev L hjg]
      have hlenj := hWw.1.2
      simp only [G, execOf, runsOf, List.length_append] at hlenj
      -- a write of `j`'s canonical trace at `d`'s address contradicts disjointness
      have hdis : ∀ x ∈ (canonRun fm K L j (os j)).2.trace.toList, x.addr = e.addr → x.kind = .write → False := by
        intro x hx ha hw
        have := (h.dis j hjg k hk hjk (os j) (os k) x hx _ hd'C ha).1
        rw [hw] at this; cases this
      -- the events of `j` after a deviation, and its havoc, are program-order or RMW-order after it
      have after : ∀ (p' : List Event) (e2 : Event) (qR' : List Event),
          (blockRun fm K L j (os j)).2.trace.toList = p' ++ e2 :: qR' → e2.kind = .read →
          p'.length < m → Rel (j, p'.length) (j, m) := by
        intro p' e2 qR' hR' hk2 hlt
        have hgRj := run_good fm K L j (os j)
        have he2 : e2 ∈ (blockRun fm K L j (os j)).2.trace.toList := by rw [hR']; simp
        have hev2 : G.ev (j, p'.length) = { e2 with blk := j } := by
          rw [hevj]; rw [hR']; simp only [List.append_assoc, List.cons_append, getD_mid]
        have hdom2 : G.dom (j, p'.length) := ⟨hjg, by
          show _ < ((blockRun fm K L j (os j)).2.trace.toList ++ H j).length; rw [List.length_append, hR']; simp; omega⟩
        by_cases hmR : m < (blockRun fm K L j (os j)).2.trace.toList.length
        · have hevm : G.ev (j, m) = { MM.ev (blockRun fm K L j (os j)).2.trace.toList m with blk := j } := by
            rw [hevj]; unfold MM.ev; rw [getD_append_left hmR, Weak.getD_lt hmR]
          have hpos : p'.length < (blockRun fm K L j (os j)).2.trace.toList.length := by rw [hR']; simp
          have hmono := List.pairwise_iff_getElem.mp hgRj.2.2.2 p'.length m hpos hmR hlt
          have hed : (blockRun fm K L j (os j)).2.trace.toList[p'.length] = e2 := by simp [hR']
          rw [hed] at hmono
          rcases Nat.lt_or_eq_of_le hmono with hl | heq
          · exact Or.inl ⟨hdom2, hWw.1, by rw [hev2, hevm], by
              rw [hev2, hevm]; show e2.inst < (MM.ev _ m).inst; rw [Weak.ev_eq hmR]; exact hl⟩
          · have hw' := hWw.2
            rw [hevm] at hw'
            obtain ⟨t, ht1, ht2⟩ := blockRun_inst fm K L j (os j) e2 he2 _ (Weak.ev_mem hmR) hk2 hw'
              (by rw [Weak.ev_eq hmR]; exact heq)
            exact Or.inr (Or.inr ⟨⟨hdom2, by rw [hev2]; exact hk2⟩, hWw, by rw [hev2, hevm], by
              rw [hev2, hevm]; show e2.inst = (MM.ev _ m).inst; rw [Weak.ev_eq hmR]; exact heq,
              t, by rw [hev2]; exact ht1, by rw [hevm]; exact ht2⟩)
        · have hmH : m - (blockRun fm K L j (os j)).2.trace.toList.length < (H j).length := by
            have := hWw.1.2; simp only [G, execOf, runsOf, List.length_append] at this; omega
          have hevm : G.ev (j, m) = { (H j).getD (m - (blockRun fm K L j (os j)).2.trace.toList.length) default with blk := j } := by
            rw [hevj, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
          have hhav := (hH j).2 ((H j).getD (m - (blockRun fm K L j (os j)).2.trace.toList.length) default)
            (by rw [Weak.getD_lt hmH]; exact List.getElem_mem hmH)
          have hlt2 : e2.inst < (blockRun fm K L j (os j)).2.next :=
            ((block_run_ok (os j).toOracle fm K L j L.initState (trOK_init L)).1.1 e2 he2).2.1
          exact Or.inl ⟨hdom2, hWw.1, by rw [hev2, hevm], by
            rw [hev2, hevm]; show e2.inst < ((H j).getD _ default).inst; simp only [runsOf] at hhav; omega⟩
      by_cases hRj : blockRun fm K L j (os j) = canonRun fm K L j (os j)
      · by_cases hmR : m < (blockRun fm K L j (os j)).2.trace.toList.length
        · have hevm : G.ev (j, m) = { MM.ev (blockRun fm K L j (os j)).2.trace.toList m with blk := j } := by
            rw [hevj]; unfold MM.ev; rw [getD_append_left hmR, Weak.getD_lt hmR]
          rw [hevm] at hkw hsl'
          exact hdis (MM.ev (blockRun fm K L j (os j)).2.trace.toList m) (by rw [← hRj]; exact Weak.ev_mem hmR) hsl' hkw
        · have hok := h.ok j hjg (os j)
          rw [← hRj] at hok
          have hH0 : H j = [] := (hH j).1 (fun hu => hu.1 hok)
          have := hWw.1.2
          simp only [G, execOf, runsOf, List.length_append, hH0, List.length_nil, Nat.add_zero] at this; omega
      · obtain ⟨ij, hdj⟩ := dev_of_ne fm K L h os hjg hRj
        have hmj := hmemdev _ hdj
        obtain ⟨_, p', e2, c', qR', qC', hk2, _, _, hR', hC', hij⟩ := hdj
        simp only at hR' hC' hij
        subst hij
        rcases Nat.lt_trichotomy m p'.length with hm | hm | hm
        · have hmp : m < (blockRun fm K L j (os j)).2.trace.toList.length := by rw [hR']; simp; omega
          have hevm : G.ev (j, m) = { MM.ev p' m with blk := j } := by
            rw [hevj, hR', List.append_assoc, getD_append_left hm]; unfold MM.ev; rw [Weak.getD_lt hm]
          rw [hevm] at hkw hsl'
          exact hdis (MM.ev p' m) (by rw [hC']; exact List.mem_append_left _ (by unfold MM.ev; rw [Weak.getD_lt hm]; exact List.getElem_mem hm)) hsl' hkw
        · subst hm
          have hev2 : G.ev (j, p'.length) = { e2 with blk := j } := by
            rw [hevj]; rw [hR']; simp only [List.append_assoc, List.cons_append, getD_mid]
          rw [hev2] at hkw; rw [hk2] at hkw; cases hkw
        · exact hmin _ hmj (Relation.TransGen.tail (.single (after p' e2 qR' hR' hk2 hm)) (Or.inr (Or.inl hrf)))

/-- **Block-disjoint safety.** A launch whose blocks' canonical runs complete, are v1-race-free, make
no unspecified or order choice, and do not conflict across blocks is defined in the full memory
model. -/
theorem disjoint_defined (P : Op) (hK : elabKernel P = some K) (h : DisjointOK fm K L) : DefinedF fm P L := by
  refine ⟨K, hK, fun os H hH hleg => ?_⟩
  obtain ⟨X, hX⟩ := hleg
  have hc := runs_canonical fm K L h os H hH X hX
  have hnub : ∀ k < L.grid, ¬ BlockUB (blockRun fm K L k (os k)) := fun k hk hu => hu.1 (by rw [hc k hk]; exact h.ok k hk (os k))
  have hH0 : ∀ k < L.grid, H k = [] := fun k hk => (hH k).1 (hnub k hk)
  refine ⟨hnub, ?_⟩
  rintro ⟨X', _, ⟨ka, ia⟩, ⟨kb, ib⟩, hcf, hab, hba, hms⟩
  obtain ⟨hda, hdb, hne, hsl, hw⟩ := hcf
  have hka : ka < L.grid := hda.1
  have hkb : kb < L.grid := hdb.1
  -- events of `G` are canonical events
  have hevG : ∀ k (hk : k < L.grid) i, i < (canonRun fm K L k (os k)).2.trace.toList.length →
      (execOf L (runsOf fm K L os) H).ev (k, i) = { MM.ev (canonRun fm K L k (os k)).2.trace.toList i with blk := k } := by
    intro k hk i hi
    rw [execOf_ev L hk]; simp only [runsOf]; rw [hc k hk, hH0 k hk, List.append_nil]; rfl
  have hlen : ∀ k (hk : k < L.grid) i, (execOf L (runsOf fm K L os) H).dom (k, i) → i < (canonRun fm K L k (os k)).2.trace.toList.length := by
    intro k hk i hd
    have := hd.2; simp only [runsOf] at this; rw [hc k hk, hH0 k hk, List.append_nil] at this; exact this
  have hia := hlen ka hka ia hda
  have hib := hlen kb hkb ib hdb
  have hsl' : (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia).addr = (MM.ev (canonRun fm K L kb (os kb)).2.trace.toList ib).addr := by
    have h' : ((execOf L (runsOf fm K L os) H).ev (ka, ia)).addr = ((execOf L (runsOf fm K L os) H).ev (kb, ib)).addr := hsl
    rw [hevG ka hka ia hia, hevG kb hkb ib hib] at h'; exact h'
  by_cases hkk : ka = kb
  · subst hkk
    have hne' : ia ≠ ib := fun h' => hne (by rw [h'])
    -- one block: the canonical trace is v1-race-free
    have hw' : (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia).kind = .write ∨
        (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ib).kind = .write := by
      rcases hw with hw | hw
      · left; have := hw.2; rw [hevG ka hka ia hia] at this; exact this
      · right; have := hw.2; rw [hevG ka hka ib hib] at this; exact this
    have toHb : ∀ x y, x < (canonRun fm K L ka (os ka)).2.trace.toList.length → y < (canonRun fm K L ka (os ka)).2.trace.toList.length →
        hb (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList x) (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList y) = true →
        MM.Hb (execOf L (runsOf fm K L os) H) X' (ka, x) (ka, y) := by
      intro x y hx hy hh
      simp only [hb, rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hh
      refine .single (Or.inl ⟨⟨hka, ?_⟩, ⟨hka, ?_⟩, by rw [hevG ka hka x hx, hevG ka hka y hy], ?_⟩)
      · show x < _; simp only [runsOf]; rw [hc ka hka, hH0 ka hka, List.append_nil]; exact hx
      · show y < _; simp only [runsOf]; rw [hc ka hka, hH0 ka hka, List.append_nil]; exact hy
      · rw [hevG ka hka x hx, hevG ka hka y hy]; exact hh.2
    have hcf' : conflict (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia) (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ib) = true := by
      simp only [conflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Weak.kind_beq]; exact ⟨hsl', hw'⟩
    -- an exempt pair (an atomic lane's read and write) is morally strong: both carry a scope, and
    -- every scope includes the own tile block
    have toMS : (∃ si, (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia).scope = some si) →
        (∃ sj, (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ib).scope = some sj) →
        MM.MoStrong (execOf L (runsOf fm K L os) H) (ka, ia) (ka, ib) := by
      rintro ⟨si, hsi⟩ ⟨sj, hsj⟩
      have hincl : ∀ sc : Scope, sc.incl ka ka = true := fun sc => by cases sc <;> simp [Scope.incl]
      refine ⟨fun h' => hne' (by cases h'; rfl), hsl, Or.inr (Or.inr ⟨si, sj, ?_, ?_, ?_, ?_⟩)⟩
      · rw [hevG ka hka ia hia]; exact hsi
      · rw [hevG ka hka ib hib]; exact hsj
      · rw [hevG ka hka ia hia, hevG ka hka ib hib]; exact hincl si
      · rw [hevG ka hka ia hia, hevG ka hka ib hib]; exact hincl sj
    have scopes : ∀ x y, RmwRW (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList x) (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList y) = true →
        (∃ s, (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList x).scope = some s) ∧
        (∃ s, (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList y).scope = some s) := by
      intro x y hr
      simp only [RmwRW, Bool.and_eq_true, Option.isSome_iff_exists] at hr
      exact ⟨hr.1.2, hr.2⟩
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · rcases List.pairwise_iff_getElem.mp (h.rf ka hka (os ka)) ia ib hia hib hlt
        (by rw [← Weak.ev_eq hia, ← Weak.ev_eq hib]; exact hcf') with hh | hh | hh
      · exact hab (toHb ia ib hia hib (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh))
      · exact hba (toHb ib ia hib hia (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh))
      · have := scopes ia ib (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh)
        exact hms (toMS this.1 this.2)
    · have hcf'' : conflict (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ib) (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia) = true := by
        simp only [conflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Weak.kind_beq] at hcf' ⊢
        exact ⟨hcf'.1.symm, hcf'.2.symm⟩
      rcases List.pairwise_iff_getElem.mp (h.rf ka hka (os ka)) ib ia hib hia hlt
        (by rw [← Weak.ev_eq hia, ← Weak.ev_eq hib]; exact hcf'') with hh | hh | hh
      · exact hba (toHb ib ia hib hia (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh))
      · exact hab (toHb ia ib hia hib (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh))
      · have := scopes ib ia (by rw [Weak.ev_eq hia, Weak.ev_eq hib]; exact hh)
        exact hms (toMS this.2 this.1)
  · -- two blocks: disjointness
    have hd2 := h.dis ka hka kb hkb hkk (os ka) (os kb) _ (Weak.ev_mem hia) _ (Weak.ev_mem hib) hsl'
    rcases hw with hw | hw
    · have h3 : (MM.ev (canonRun fm K L ka (os ka)).2.trace.toList ia).kind = .write := by
        have := hw.2; rw [hevG ka hka ia hia] at this; exact this
      rw [hd2.1] at h3; cases h3
    · have h3 : (MM.ev (canonRun fm K L kb (os kb)).2.trace.toList ib).kind = .write := by
        have := hw.2; rw [hevG kb hkb ib hib] at this; exact this
      rw [hd2.2] at h3; cases h3

end

end TIV.Meta.Disj
