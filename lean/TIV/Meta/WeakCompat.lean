/-
Weak compatibility (spec §5.5): on traces of weak accesses, the full memory model of
`Sem.MemModel` agrees with the v1 model of `Sem.Memory`.

For a trace `tr` whose accesses are all weak (no ordering, no scope, no RMW), whose token
dependencies name earlier instances and are transitively closed (as the interpreter's tokens are:
a memory operation's output token is its instance followed by its input tokens' instances):
* happens-before of the full model is v1's `hb`, whatever the witness (`hb_iff`);
* the full model's data races are v1's (`race_iff`), again for every witness;
* a race-free trace is legal in the full model exactly when its reads are v1-consistent
  (`legal_iff`); the witness is reads-from the trace-last happens-before-earlier write, and
  coherence is happens-before.
So `Legal` and race freedom together coincide with `ConsistentRF` and `RaceFree` (`weak_compat`).
-/
import TIV.Sem.MemModel
import TIV.Meta.Handler

namespace TIV.Meta.Weak

open TIV.Sem TIV.Sem.MM

/-- Every access is weak. -/
def AllWeak (tr : List Event) : Prop := ∀ e ∈ tr, e.ord = .weak ∧ e.scope = none ∧ e.rmw = none

/-- Every dependency is an earlier instance (the handler invariant `Good`). -/
def DepsEarlier (tr : List Event) : Prop := ∀ e ∈ tr, ∀ d ∈ e.deps, d < e.inst

/-- Restricted program order is transitive on the trace. -/
def DepsClosed (tr : List Event) : Prop :=
  ∀ a ∈ tr, ∀ b ∈ tr, ∀ c ∈ tr, rpo a b = true → rpo b c = true → rpo a c = true

/-- Well-formed weak traces. `early` and `mono` are the handler invariant `Good`. -/
structure WF (tr : List Event) : Prop where
  weak : AllWeak tr
  early : DepsEarlier tr
  mono : tr.Pairwise fun a b => a.inst ≤ b.inst
  closed : DepsClosed tr

section
variable {tr : List Event}

@[simp] theorem kind_beq (a b : Kind) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> decide

theorem getD_lt {l : List Event} {i : Nat} {d : Event} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_ge {l : List Event} {i : Nat} {d : Event} (h : ¬ i < l.length) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem ev_mem {i : Nat} (h : i < tr.length) : ev tr i ∈ tr := by
  unfold ev; rw [getD_lt h]; exact List.getElem_mem h

theorem not_release (hw : WF tr) (a : Nat) : ¬ IsRelease (Events.exe tr) a := by
  intro h
  simp only [IsRelease, Events.exe] at h
  by_cases ha : a < tr.length
  · rw [(hw.weak _ (ev_mem ha)).1] at h; rcases h with h | h <;> cases h
  · simp only [ev, getD_ge ha] at h; exact absurd h (by decide)

theorem no_scope (hw : WF tr) (a : Nat) : ((Events.exe tr).ev a).scope = none := by
  simp only [Events.exe]
  by_cases ha : a < tr.length
  · exact (hw.weak _ (ev_mem ha)).2.1
  · simp only [ev, getD_ge ha]; rfl

theorem rpo_lt (hw : WF tr) {a b : Event} (hb : b ∈ tr) (h : rpo a b = true) : a.inst < b.inst := by
  simp only [rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  exact hw.early b hb _ h.2

theorem rpo_iff (i j : Nat) (hi : i < tr.length) (hj : j < tr.length) :
    Rpo (Events.exe tr) i j ↔ rpo (ev tr i) (ev tr j) = true := by
  simp only [Rpo, Events.exe, Valid, rpo, waitsFor, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hi, hj, h1, h2⟩⟩

theorem rpo_dom {i j : Nat} (h : Rpo (Events.exe tr) i j) : i < tr.length ∧ j < tr.length := ⟨h.1, h.2.1⟩

/-- Happens-before of the full model is v1's `hb`, for every witness. -/
theorem hb_iff (hw : WF tr) (X : Witness Nat) (i j : Nat) :
    Hb (Events.exe tr) X i j ↔ i < tr.length ∧ j < tr.length ∧ hb (ev tr i) (ev tr j) = true := by
  constructor
  · intro h
    induction h with
    | single h =>
      rcases h with h | h
      · obtain ⟨hi, hj⟩ := rpo_dom h
        exact ⟨hi, hj, (rpo_iff _ _ hi hj).mp h⟩
      · exact absurd h.1 (not_release hw _)
    | tail _ h ih =>
      obtain ⟨hi, _, h1⟩ := ih
      rcases h with h | h
      · obtain ⟨hb', hc⟩ := rpo_dom h
        exact ⟨hi, hc, hw.closed _ (ev_mem hi) _ (ev_mem hb') _ (ev_mem hc) h1 ((rpo_iff _ _ hb' hc).mp h)⟩
      · exact absurd h.1 (not_release hw _)
  · rintro ⟨hi, hj, h⟩
    exact .single (Or.inl ((rpo_iff _ _ hi hj).mpr h))

/-- Moral strength of weak accesses is restricted program order in either direction. -/
theorem moStrong_hb (hw : WF tr) (X : Witness Nat) {i j : Nat} (h : MoStrong (Events.exe tr) i j) :
    Hb (Events.exe tr) X i j ∨ Hb (Events.exe tr) X j i := by
  obtain ⟨_, _, h⟩ := h
  rcases h with h | h | ⟨si, sj, hs, -⟩
  · exact Or.inl (.single (Or.inl h))
  · exact Or.inr (.single (Or.inl h))
  · rw [no_scope hw] at hs; cases hs

theorem conflict_iff (i j : Nat) (hi : i < tr.length) (hj : j < tr.length) (hne : i ≠ j) :
    Conflict (Events.exe tr) i j ↔ conflict (ev tr i) (ev tr j) = true := by
  simp only [Conflict, Events.exe, Valid, SameLoc, IsW, conflict, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, kind_beq]
  constructor
  · rintro ⟨-, -, -, ha, hk⟩
    exact ⟨ha, by rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]⟩
  · rintro ⟨ha, hk⟩
    refine ⟨hi, hj, hne, ha, ?_⟩
    rcases hk with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hj, h⟩

/-- v1's race freedom, by positions. -/
theorem raceFree_iff : RaceFree tr ↔ ∀ i j (hi : i < tr.length) (hj : j < tr.length), i < j →
    conflict tr[i] tr[j] = true → hb tr[i] tr[j] = true ∨ hb tr[j] tr[i] = true := by
  unfold RaceFree; exact List.pairwise_iff_getElem

theorem ev_eq {i : Nat} (hi : i < tr.length) : ev tr i = tr[i] := by
  unfold ev; rw [getD_lt hi]

/-- **The full model's data races are v1's**, for every witness. -/
theorem race_iff (hw : WF tr) (X : Witness Nat) : Race (Events.exe tr) X ↔ ¬ RaceFree tr := by
  rw [raceFree_iff]
  constructor
  · rintro ⟨i, j, hc, h1, h2, -⟩ hrf
    have hcf := (conflict_iff i j hc.1 hc.2.1 hc.2.2.1).mp hc
    obtain ⟨hi, hj, hne, -⟩ := hc
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · rw [ev_eq hi, ev_eq hj] at hcf
      rcases hrf i j hi hj hlt hcf with h | h
      · exact h1 ((hb_iff hw X i j).mpr ⟨hi, hj, by rw [ev_eq hi, ev_eq hj]; exact h⟩)
      · exact h2 ((hb_iff hw X j i).mpr ⟨hj, hi, by rw [ev_eq hi, ev_eq hj]; exact h⟩)
    · have hcf' : conflict tr[j] tr[i] = true := by
        rw [ev_eq hi, ev_eq hj] at hcf
        simp only [conflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcf ⊢
        exact ⟨hcf.1.symm, hcf.2.symm⟩
      rcases hrf j i hj hi hlt hcf' with h | h
      · exact h2 ((hb_iff hw X j i).mpr ⟨hj, hi, by rw [ev_eq hi, ev_eq hj]; exact h⟩)
      · exact h1 ((hb_iff hw X i j).mpr ⟨hi, hj, by rw [ev_eq hi, ev_eq hj]; exact h⟩)
  · intro hn
    apply Classical.byContradiction
    intro hno
    apply hn
    intro i j hi hj hlt hc
    apply Classical.byContradiction
    intro hnb
    apply hno
    have hne : i ≠ j := Nat.ne_of_lt hlt
    refine ⟨i, j, (conflict_iff i j hi hj hne).mpr (by rw [ev_eq hi, ev_eq hj]; exact hc), ?_, ?_, ?_⟩
    · intro h; obtain ⟨-, -, h⟩ := (hb_iff hw X i j).mp h; rw [ev_eq hi, ev_eq hj] at h; exact hnb (Or.inl h)
    · intro h; obtain ⟨-, -, h⟩ := (hb_iff hw X j i).mp h; rw [ev_eq hi, ev_eq hj] at h; exact hnb (Or.inr h)
    · intro h
      rcases moStrong_hb hw X h with h | h
      · obtain ⟨-, -, h⟩ := (hb_iff hw X i j).mp h; rw [ev_eq hi, ev_eq hj] at h; exact hnb (Or.inl h)
      · obtain ⟨-, -, h⟩ := (hb_iff hw X j i).mp h; rw [ev_eq hi, ev_eq hj] at h; exact hnb (Or.inr h)

/-- Races do not depend on the witness: a weak trace is racy exactly when it is legal and not
v1-race-free. -/
theorem racyExec_iff (hw : WF tr) (init : Nat → Nat) :
    RacyExec (Events.exe tr) init ↔ Legal (Events.exe tr) init ∧ ¬ RaceFree tr := by
  constructor
  · rintro ⟨X, hc, hr⟩; exact ⟨⟨X, hc⟩, (race_iff hw X).mp hr⟩
  · rintro ⟨⟨X, hc⟩, hr⟩; exact ⟨X, hc, (race_iff hw X).mpr hr⟩

end

/-! ### Reads -/

section
variable {tr : List Event}

theorem hb_lt (hw : WF tr) {i j : Nat} (hi : i < tr.length) (hj : j < tr.length)
    (h : hb (ev tr i) (ev tr j) = true) : i < j := by
  have hl := rpo_lt hw (ev_mem hj) h
  rcases Nat.lt_or_ge i j with hij | hij
  · exact hij
  · exfalso
    rcases Nat.eq_or_lt_of_le hij with he | hlt
    · subst he; omega
    · have := List.pairwise_iff_getElem.mp hw.mono j i hj hi hlt
      rw [ev_eq hi, ev_eq hj] at hl; omega

theorem hb_irrefl (hw : WF tr) {i : Nat} (hi : i < tr.length) : hb (ev tr i) (ev tr i) = false := by
  cases h : hb (ev tr i) (ev tr i)
  · rfl
  · have := hb_lt hw hi hi h; omega

/-- Race freedom by positions, in both orders. -/
theorem rf_pos (hw : RaceFree tr) {i j : Nat} (hi : i < tr.length) (hj : j < tr.length) (hne : i ≠ j)
    (hc : conflict (ev tr i) (ev tr j) = true) : hb (ev tr i) (ev tr j) = true ∨ hb (ev tr j) (ev tr i) = true := by
  rw [raceFree_iff] at hw
  rw [ev_eq hi, ev_eq hj] at hc ⊢
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hw i j hi hj hlt hc
  · have hc' : conflict tr[j] tr[i] = true := by
      simp only [conflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc ⊢
      exact ⟨hc.1.symm, hc.2.symm⟩
    exact (hw j i hj hi hlt hc').symm

/-- The candidate writes for the read at position `r`: positions of writes to its address that
happen before it. -/
def cands (tr : List Event) (r : Nat) : List Nat :=
  (List.range tr.length).filter fun w => isWriteTo (ev tr r).addr (ev tr w) && hb (ev tr w) (ev tr r)

theorem trace_eq_map (tr : List Event) : tr = (List.range tr.length).map (ev tr) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact (ev_eq h1).symm

theorem expectedRead_cands (init : Nat → Nat) (r : Nat) :
    expectedRead tr init (ev tr r) = match (cands tr r).getLast? with
      | some w => (ev tr w).val
      | none => init (ev tr r).addr := by
  have hf : tr.filter (fun w => isWriteTo (ev tr r).addr w && hb w (ev tr r)) =
      ((List.range tr.length).filter fun w => isWriteTo (ev tr r).addr (ev tr w) && hb (ev tr w) (ev tr r)).map (ev tr) := by
    conv => lhs; arg 2; rw [trace_eq_map tr]
    rw [List.filter_map]; rfl
  unfold expectedRead cands
  rw [hf, List.getLast?_map]
  cases (List.filter _ (List.range tr.length)).getLast? <;> rfl

theorem mem_cands {r w : Nat} : w ∈ cands tr r ↔ w < tr.length ∧ isWriteTo (ev tr r).addr (ev tr w) = true ∧
    hb (ev tr w) (ev tr r) = true := by
  simp [cands, List.mem_filter, List.mem_range, Bool.and_eq_true]

theorem le_of_getLast? : ∀ (l : List Nat), l.Pairwise (· < ·) → ∀ m, l.getLast? = some m → ∀ x ∈ l, x ≤ m
  | [], _, _, h, _, _ => by simp at h
  | [a], _, m, h, x, hx => by simp at h hx; omega
  | a :: b :: l, hp, m, h, x, hx => by
    rw [List.getLast?_cons_cons] at h
    have hp' := hp.of_cons
    rcases List.mem_cons.mp hx with rfl | hx
    · have hm : m ∈ b :: l := List.mem_of_getLast? h
      have := List.rel_of_pairwise_cons hp hm
      omega
    · exact le_of_getLast? (b :: l) hp' m h x hx

theorem cands_sorted (r : Nat) : (cands tr r).Pairwise (· < ·) := (List.pairwise_lt_range).filter _

theorem isWriteTo_iff {x : Nat} {e : Event} : isWriteTo x e = true ↔ e.kind = .write ∧ e.addr = x := by
  simp only [isWriteTo, Bool.and_eq_true, beq_iff_eq, kind_beq]

/-- The canonical witness: each read reads the trace-last write that happens before it, and
coherence is happens-before between writes to one address. -/
def canonW (tr : List Event) : Witness Nat where
  rf := fun r => if r < tr.length ∧ (ev tr r).kind = .read then (cands tr r).getLast? else none
  co := fun a b => a < tr.length ∧ b < tr.length ∧ (ev tr a).kind = .write ∧ (ev tr b).kind = .write ∧
    (ev tr a).addr = (ev tr b).addr ∧ hb (ev tr a) (ev tr b) = true

theorem hb_trans (hw : WF tr) {a b c : Nat} (ha : a < tr.length) (hb' : b < tr.length) (hc : c < tr.length)
    (h1 : hb (ev tr a) (ev tr b) = true) (h2 : hb (ev tr b) (ev tr c) = true) : hb (ev tr a) (ev tr c) = true :=
  hw.closed _ (ev_mem ha) _ (ev_mem hb') _ (ev_mem hc) h1 h2

/-- Every edge of program order or reads-from raises the instance id. -/
theorem noThinAir_of (G : Exe Nat) (X : Witness Nat)
    (h : ∀ a b, (Po G a b ∨ Rf X a b ∨ Rmw G a b) → (G.ev a).inst < (G.ev b).inst) : NoThinAir G X := by
  intro i hc
  have : ∀ a b, Relation.TransGen (fun a b => Po G a b ∨ Rf X a b ∨ Rmw G a b) a b → (G.ev a).inst < (G.ev b).inst := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h1 ih => have := h _ _ h1; omega
  have := this i i hc; omega

/-- **A race-free weak trace with v1-consistent reads is legal in the full model.** -/
theorem legal_of_consistent (hw : WF tr) (hrf : RaceFree tr) (init : Nat → Nat) (hc : ConsistentRF tr init) :
    Consistent (Events.exe tr) (canonW tr) init := by
  have hbI : ∀ i j, Hb (Events.exe tr) (canonW tr) i j ↔ i < tr.length ∧ j < tr.length ∧ hb (ev tr i) (ev tr j) = true :=
    hb_iff hw _
  -- reads-from goes to a happens-before-earlier write
  have hrfHb : ∀ w r, Rf (canonW tr) w r → r < tr.length ∧ w < tr.length ∧ hb (ev tr w) (ev tr r) = true := by
    intro w r h
    simp only [Rf, canonW] at h
    split at h
    · rename_i hr
      obtain ⟨hm, -, hh⟩ := mem_cands.mp (List.mem_of_getLast? h)
      exact ⟨hr.1, hm, hh⟩
    · cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- RfWf
    intro r hr
    obtain ⟨hrd, hk⟩ := hr
    simp only [Events.exe, Valid] at hrd hk
    have hv := hc _ (ev_mem hrd) hk
    rw [expectedRead_cands] at hv
    simp only [canonW, hrd, hk, and_self, ite_true]
    cases hl : (cands tr r).getLast? with
    | none => rw [hl] at hv; exact hv
    | some w =>
      rw [hl] at hv
      obtain ⟨hm, hwt, -⟩ := mem_cands.mp (List.mem_of_getLast? hl)
      obtain ⟨hk', ha⟩ := isWriteTo_iff.mp hwt
      exact ⟨⟨hm, hk'⟩, ha, hv.symm⟩
  · -- CoWf
    refine ⟨fun a b ⟨ha, hb', hka, hkb, hab, _⟩ => ⟨⟨ha, hka⟩, ⟨hb', hkb⟩, hab⟩, fun a ⟨ha, _, _, _, _, h⟩ => ?_,
      fun a b c ⟨ha, hb', hka, _, hab, h1⟩ ⟨_, hc', _, hkc, hbc, h2⟩ => ⟨ha, hc', hka, hkc, hab.trans hbc, hb_trans hw ha hb' hc' h1 h2⟩⟩
    rw [hb_irrefl hw ha] at h; cases h
  · -- CoTotalStrong
    intro a b ha hb' hab _ hs
    have hh : Hb (Events.exe tr) (canonW tr) a b ∨ Hb (Events.exe tr) (canonW tr) b a := by
      rcases hs with hs | hs | hs
      · exact moStrong_hb hw _ hs
      · exact Or.inl hs
      · exact Or.inr hs
    rcases hh with hh | hh
    · obtain ⟨h1, h2, h3⟩ := (hbI a b).mp hh
      exact Or.inl ⟨h1, h2, ha.2, hb'.2, hab, h3⟩
    · obtain ⟨h1, h2, h3⟩ := (hbI b a).mp hh
      exact Or.inr ⟨h1, h2, hb'.2, ha.2, hab.symm, h3⟩
  · -- Coherence
    intro a b ha hb' hab hh
    obtain ⟨h1, h2, h3⟩ := (hbI a b).mp hh
    exact ⟨h1, h2, ha.2, hb'.2, hab, h3⟩
  · -- Atomicity: no RMW events
    intro r w hrw
    exfalso
    obtain ⟨⟨hrd, _⟩, _, _, _, p, hp, _⟩ := hrw
    simp only [Events.exe, Valid] at hrd hp
    rw [(hw.weak _ (ev_mem hrd)).2.2] at hp; cases hp
  · -- Causality
    intro a b hcomm hba
    obtain ⟨hb1, ha1, hh⟩ := (hbI b a).mp hba
    rcases hcomm with h | h | h
    · obtain ⟨_, _, h'⟩ := hrfHb a b h
      have := hb_lt hw ha1 hb1 h'; have := hb_lt hw hb1 ha1 hh; omega
    · obtain ⟨_, _, _, _, _, h'⟩ := h
      have := hb_lt hw ha1 hb1 h'; have := hb_lt hw hb1 ha1 hh; omega
    · obtain ⟨⟨_, hka⟩, ⟨_, hkb⟩, hab, _, hm⟩ := h
      simp only [Events.exe] at hka hkb hab
      have hbc : b ∈ cands tr a := mem_cands.mpr ⟨hb1, isWriteTo_iff.mpr ⟨hkb, hab.symm⟩, hh⟩
      simp only [canonW, ha1, hka, and_self, ite_true] at hm
      cases hl : (cands tr a).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hbc; cases hbc
      | some w =>
        rw [hl] at hm
        obtain ⟨_, _, _, _, _, hwb⟩ := hm
        have hle := le_of_getLast? _ (cands_sorted a) w hl b hbc
        have := hb_lt hw (mem_cands.mp (List.mem_of_getLast? hl)).1 hb1 hwb
        omega
  · -- NoThinAir
    apply noThinAir_of
    intro a b h
    rcases h with ⟨-, -, -, h⟩ | h | h
    · exact h
    · obtain ⟨hr, hw', hh⟩ := hrfHb a b h
      exact rpo_lt hw (ev_mem hr) hh
    · -- weak traces have no RMW pairs
      exfalso
      obtain ⟨⟨hrd, _⟩, _, _, _, p, hp, _⟩ := h
      simp only [Events.exe, Valid] at hrd hp
      rw [(hw.weak _ (ev_mem hrd)).2.2] at hp; cases hp

/-- **In a race-free weak trace, every legal execution's reads are v1-consistent.** -/
theorem consistent_of_legal (hw : WF tr) (hrf : RaceFree tr) (init : Nat → Nat) (X : Witness Nat)
    (hX : Consistent (Events.exe tr) X init) : ConsistentRF tr init := by
  obtain ⟨hwf, -, -, hcoh, -, hcaus, -⟩ := hX
  have hbI := hb_iff hw X
  intro e he hk
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
  rw [← ev_eq hr] at hk ⊢
  rw [expectedRead_cands]
  have hR : IsR (Events.exe tr) r := ⟨hr, hk⟩
  have key := hwf r hR
  -- a write that happens before `r` contradicts any write `r` reads from that is co-before it
  cases hx : X.rf r with
  | none =>
    rw [hx] at key
    cases hl : (cands tr r).getLast? with
    | none => exact key
    | some m =>
      exfalso
      obtain ⟨hm, hwt, hh⟩ := mem_cands.mp (List.mem_of_getLast? hl)
      obtain ⟨hkm, ha⟩ := isWriteTo_iff.mp hwt
      have hne : r ≠ m := by intro h; subst h; rw [hk] at hkm; cases hkm
      exact hcaus r m (Or.inr (Or.inr ⟨hR, ⟨hm, hkm⟩, ha.symm, hne, by simp [hx]⟩)) ((hbI m r).mpr ⟨hm, hr, hh⟩)
  | some w =>
    rw [hx] at key
    obtain ⟨⟨hwd, hkw⟩, hloc, hval⟩ := key
    simp only [Events.exe, Valid, SameLoc] at hwd hkw hloc hval
    have hne : w ≠ r := by intro h; subst h; rw [hk] at hkw; cases hkw
    have hcf : conflict (ev tr w) (ev tr r) = true := by
      simp [conflict, hloc, hkw]
    have hwr : hb (ev tr w) (ev tr r) = true := by
      rcases rf_pos hrf hwd hr hne hcf with h | h
      · exact h
      · exact absurd ((hbI r w).mpr ⟨hr, hwd, h⟩) (hcaus w r (Or.inl (by simp [Rf, hx])))
    have hwc : w ∈ cands tr r := mem_cands.mpr ⟨hwd, isWriteTo_iff.mpr ⟨hkw, hloc⟩, hwr⟩
    cases hl : (cands tr r).getLast? with
    | none => rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hwc; cases hwc
    | some m =>
      simp only
      have hle := le_of_getLast? _ (cands_sorted r) m hl w hwc
      obtain ⟨hm, hwt, hmr⟩ := mem_cands.mp (List.mem_of_getLast? hl)
      obtain ⟨hkm, ham⟩ := isWriteTo_iff.mp hwt
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hval; exact hval.symm
      · exfalso
        have hcf2 : conflict (ev tr w) (ev tr m) = true := by simp [conflict, hkw, hloc, ham]
        rcases rf_pos hrf hwd hm (Nat.ne_of_lt hlt) hcf2 with h | h
        · have hco := hcoh w m ⟨hwd, hkw⟩ ⟨hm, hkm⟩ (by simp only [SameLoc, Events.exe]; rw [hloc, ham])
            ((hbI w m).mpr ⟨hwd, hm, h⟩)
          have hrm : r ≠ m := by intro h; subst h; rw [hk] at hkm; cases hkm
          exact hcaus r m (Or.inr (Or.inr ⟨hR, ⟨hm, hkm⟩, ham.symm, hrm, by simp [hx]; exact hco⟩))
            ((hbI m r).mpr ⟨hm, hr, hmr⟩)
        · have := hb_lt hw hm hwd h; omega

/-- **Weak compatibility.** On a well-formed weak trace, being legal and race-free in the full
model is the same as having v1-consistent reads and being v1-race-free. -/
theorem weak_compat (hw : WF tr) (init : Nat → Nat) :
    (Legal (Events.exe tr) init ∧ ¬ RacyExec (Events.exe tr) init) ↔ (ConsistentRF tr init ∧ RaceFree tr) := by
  rw [racyExec_iff hw]
  constructor
  · rintro ⟨⟨X, hX⟩, hn⟩
    have hrf : RaceFree tr := Classical.byContradiction fun h => hn ⟨⟨X, hX⟩, h⟩
    exact ⟨consistent_of_legal hw hrf init X hX, hrf⟩
  · rintro ⟨hc, hrf⟩
    exact ⟨⟨_, legal_of_consistent hw hrf init hc⟩, fun ⟨_, h⟩ => h hrf⟩

end

/-- Handler traces supply two of the four conditions (`Meta.Good`): dependencies are earlier
instances and instance ids are monotone along the trace. The other two, all accesses weak and
token dependencies transitively closed, are properties of the program and of the interpreter's
tokens. -/
theorem wf_of_good (s : HS) (hg : Good s) (hwk : AllWeak s.trace.toList) (hcl : DepsClosed s.trace.toList) :
    WF s.trace.toList :=
  ⟨hwk, fun e he d hd => (hg.2.1 e he).2 d hd, hg.2.2.2, hcl⟩

end TIV.Meta.Weak
