/-
The lock chain (contended locks, step a).

For a location whose accesses are pairwise morally strong (every access an atomic of device scope, as
`LayerNorm_1`'s lock word), coherence orders all its writes (`co_total_at`), and each atomic's write is
the immediate coherence successor of the write its read reads, or the first write when the read reads
the initial value (`rmw_succ`). So when every write to the location is an atomic's write, the
location's history is one chain in which each write follows the one its read observed.
-/
import TIV.Sem.MemModel

namespace TIV.Meta.Lock

open TIV.Sem TIV.Sem.MM

section
variable {ι : Type} (G : Exe ι) (X : Witness ι) (init : Nat → Nat)

/-- Accesses of location `l`. -/
def At (l : Nat) (i : ι) : Prop := G.dom i ∧ (G.ev i).addr = l

/-- Writes of location `l`. -/
def WAt (l : Nat) (i : ι) : Prop := IsW G i ∧ (G.ev i).addr = l

/-- Every two distinct accesses of `l` are morally strong. -/
def StrongAt (l : Nat) : Prop := ∀ a b, At G l a → At G l b → a ≠ b → MoStrong G a b

theorem co_total_at {l : Nat} (hc : Consistent G X init) (hs : StrongAt G l) {a b : ι} (ha : WAt G l a) (hb : WAt G l b)
    (hne : a ≠ b) : X.co a b ∨ X.co b a :=
  hc.2.2.1 a b ha.1 hb.1 (by simp only [SameLoc]; rw [ha.2, hb.2]) hne
    (Or.inl (hs a b ⟨ha.1.1, ha.2⟩ ⟨hb.1.1, hb.2⟩ hne))

/-- **An atomic's write is the immediate coherence successor of the write its read reads.** -/
theorem rmw_succ {l : Nat} (hc : Consistent G X init) (hs : StrongAt G l) {r w : ι} (hrw : Rmw G r w)
    (hl : (G.ev r).addr = l) :
    (∀ w', X.rf r = some w' → X.co w' w ∧ ∀ W, WAt G l W → W ≠ w → ¬ (X.co w' W ∧ X.co W w)) ∧
    (X.rf r = none → ∀ W, WAt G l W → W ≠ w → ¬ X.co W w) := by
  obtain ⟨hord, hbetween⟩ := hc.2.2.2.2.1 r w hrw
  have hrd : At G l r := ⟨hrw.1.1, hl⟩
  have hstrong : ∀ W, WAt G l W → MoStrong G W r := by
    intro W hW
    refine hs W r ⟨hW.1.1, hW.2⟩ hrd ?_
    intro he; subst he
    have h1 := hW.1.2; have h2 := hrw.1.2; rw [h1] at h2; cases h2
  refine ⟨fun w' hw' => ⟨hord w' hw', fun W hW hne => ?_⟩, fun hn W hW hne => ?_⟩
  · have := hbetween W hW.1 hne (hstrong W hW)
    rw [hw'] at this; exact this
  · have := hbetween W hW.1 hne (hstrong W hW)
    rw [hn] at this; exact this

end

/-! ### Mutual exclusion -/

theorem exists_min {α : Type} (R : α → α → Prop) (htr : ∀ a b c, R a b → R b c → R a c) (hir : ∀ a, ¬ R a a) :
    ∀ (l : List α), l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, ¬ R y m
  | [], h => absurd rfl h
  | a :: t, _ => by
    by_cases ht : t = []
    · subst ht
      exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact hir _⟩
    · obtain ⟨m, hm, hmin⟩ := exists_min R htr hir t ht
      by_cases ham : R a m
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; exact hir _
        · intro hya; exact hmin y hy (htr _ _ _ hya ham)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; exact ham
        · exact hmin y hy

section
variable {ι : Type} (G : Exe ι) (X : Witness ι) (l : Nat)

/-- An atomic pair on `l`. -/
def RmwAt (r w : ι) : Prop := Rmw G r w ∧ (G.ev r).addr = l ∧ (G.ev w).addr = l

/-- A successful acquire: reads 0, writes 1. -/
def AcqP (r w : ι) : Prop := RmwAt G l r w ∧ (G.ev r).val = 0 ∧ (G.ev w).val = 1 ∧ IsAcquire G r

/-- A release: writes 0. -/
def RelP (r w : ι) : Prop := RmwAt G l r w ∧ (G.ev w).val = 0 ∧ IsRelease G w

/-- A failed CAS: reads a nonzero value and writes it back. -/
def FailP (r w : ι) : Prop := RmwAt G l r w ∧ (G.ev r).val ≠ 0 ∧ (G.ev w).val = (G.ev r).val

/-- The write of an acquire or a release. -/
def AR (w : ι) : Prop := ∃ r, AcqP G l r w ∨ RelP G l r w

/-- A release `wr` matched to the acquire write `wa`: same tile block, coherence-after, and no other
release of that block coherence-between them. -/
def Matched (wa rr wr : ι) : Prop :=
  RelP G l rr wr ∧ (G.ev wa).blk = (G.ev wr).blk ∧ X.co wa wr ∧
    ∀ rr' wr', RelP G l rr' wr' → (G.ev wr').blk = (G.ev wr).blk → wr' ≠ wr → ¬ (X.co wa wr' ∧ X.co wr' wr)

/-- The shape of the accesses of `l` in one execution: every access of `l` is morally strong with
every other, and every write to `l` is an atomic's, whose lane (with the read of the same lane) is
an acquire, a failed CAS or a release. -/
structure LockBase : Prop where
  strong : StrongAt G l
  pairk : ∀ w, WAt G l w → ∃ r, RmwAt G l r w ∧ (AcqP G l r w ∨ FailP G l r w ∨ RelP G l r w)
  fin : ∃ ws : List ι, ∀ w, WAt G l w → w ∈ ws

theorem LockBase.pair {G : Exe ι} {l : Nat} (hp : LockBase G l) (w : ι) (hw : WAt G l w) : ∃ r, RmwAt G l r w :=
  let ⟨r, h, _⟩ := hp.pairk w hw; ⟨r, h⟩

/-- The lock protocol on `l` in one execution: the base shape, and each release is matched to an
acquire of its block. -/
structure LockProto extends LockBase G l : Prop where
  owned : ∀ rr wr, RelP G l rr wr → ∃ ra wa, AcqP G l ra wa ∧ Matched G X l wa rr wr

variable {G X l} {init : Nat → Nat}

theorem rmwAt_wat {r w : ι} (h : RmwAt G l r w) : WAt G l w := ⟨h.1.2.1, h.2.2⟩

theorem ar_wat {w : ι} (h : AR G l w) : WAt G l w := by
  obtain ⟨r, h | h⟩ := h
  · exact rmwAt_wat h.1
  · exact rmwAt_wat h.1

theorem co_irrefl (hc : Consistent G X init) (a : ι) : ¬ X.co a a := hc.2.1.2.1 a

theorem co_trans (hc : Consistent G X init) {a b c : ι} (h1 : X.co a b) (h2 : X.co b c) : X.co a c :=
  hc.2.1.2.2 a b c h1 h2

theorem co_ne (hc : Consistent G X init) {a b : ι} (h : X.co a b) : a ≠ b := by
  intro he; subst he; exact co_irrefl hc a h

/-- **The first acquire or release after an acquire reads a nonzero value**: its read reads either the
acquire's write (1) or a failed CAS's write (which writes back the nonzero value it read). -/
theorem read_nonzero (hc : Consistent G X init) (hp : LockProto G X l) {ra wa : ι} (ha : AcqP G l ra wa)
    {r W : ι} (hW : RmwAt G l r W) (hco : X.co wa W) (hnone : ∀ W', AR G l W' → ¬ (X.co wa W' ∧ X.co W' W)) :
    (G.ev r).val ≠ 0 := by
  have hwa : WAt G l wa := rmwAt_wat ha.1
  obtain ⟨hsome, hnon⟩ := rmw_succ G X init hc hp.strong hW.1 hW.2.1
  have hrf := hc.1 r hW.1.1
  cases hx : X.rf r with
  | none => exact absurd hco (hnon hx wa hwa (co_ne hc hco))
  | some w' =>
    rw [hx] at hrf
    obtain ⟨hw'w, hSL, hval⟩ := hrf
    have hw' : WAt G l w' := ⟨hw'w, by rw [hSL]; exact hW.2.1⟩
    obtain ⟨hco', hbet⟩ := hsome w' hx
    rw [← hval]
    by_cases he : w' = wa
    · subst he; rw [ha.2.2.1]; decide
    · rcases co_total_at G X init hc hp.strong hw' hwa he with h | h
      · exact absurd ⟨h, hco⟩ (hbet wa hwa (co_ne hc hco))
      · obtain ⟨r'', hr'', hk⟩ := hp.pairk w' hw'
        rcases hk with hk | hk | hk
        · exact absurd ⟨h, hco'⟩ (hnone w' ⟨r'', Or.inl hk⟩)
        · rw [hk.2.2]; exact hk.2.1
        · exact absurd ⟨h, hco'⟩ (hnone w' ⟨r'', Or.inr hk⟩)

open Classical in
/-- **Mutual exclusion**: no acquire or release falls, in coherence order, strictly between an
acquire and its matched release. -/
theorem mutex (hc : Consistent G X init) (hp : LockProto G X l) {ra wa rr wr : ι} (ha : AcqP G l ra wa)
    (hm : Matched G X l wa rr wr) : ∀ W, AR G l W → ¬ (X.co wa W ∧ X.co W wr) := by
  obtain ⟨ws, hws⟩ := hp.fin
  let Bad : ι → Prop := fun a => ∃ ra rr wr W, AcqP G l ra a ∧ Matched G X l a rr wr ∧ AR G l W ∧ X.co a W ∧ X.co W wr
  apply Classical.byContradiction
  intro hneg
  simp only [not_forall, Classical.not_not] at hneg
  obtain ⟨W0, hW0, hb0⟩ := hneg
  have hbad0 : Bad wa := ⟨ra, rr, wr, W0, ha, hm, hW0, hb0⟩
  have hne : ws.filter (fun x => decide (Bad x)) ≠ [] := by
    intro he
    have : wa ∈ ws.filter (fun x => decide (Bad x)) :=
      List.mem_filter.mpr ⟨hws wa (rmwAt_wat ha.1), decide_eq_true hbad0⟩
    rw [he] at this; simp at this
  obtain ⟨a, hamem, hmin⟩ := exists_min X.co (fun _ _ _ => co_trans hc) (co_irrefl hc) _ hne
  obtain ⟨_, hbad⟩ := List.mem_filter.mp hamem
  obtain ⟨ra, rr, wr, W, ha, hm, hW, hcaW, hcWr⟩ := of_decide_eq_true hbad
  have minbad : ∀ y, Bad y → ¬ X.co y a := fun y hy =>
    hmin y (List.mem_filter.mpr ⟨hws y (rmwAt_wat hy.choose_spec.choose_spec.choose_spec.choose_spec.1.1), decide_eq_true hy⟩)
  -- the first acquire or release after `a`, up to `wr`
  let Cand : ι → Prop := fun x => AR G l x ∧ X.co a x ∧ (X.co x wr ∨ x = wr)
  have hwrAR : AR G l wr := ⟨rr, Or.inr hm.1⟩
  have hne2 : ws.filter (fun x => decide (Cand x)) ≠ [] := by
    intro he
    have : wr ∈ ws.filter (fun x => decide (Cand x)) :=
      List.mem_filter.mpr ⟨hws wr (ar_wat hwrAR), decide_eq_true ⟨hwrAR, hm.2.2.1, Or.inr rfl⟩⟩
    rw [he] at this; simp at this
  obtain ⟨w1, hw1mem, hmin1⟩ := exists_min X.co (fun _ _ _ => co_trans hc) (co_irrefl hc) _ hne2
  obtain ⟨_, hc1⟩ := List.mem_filter.mp hw1mem
  obtain ⟨hw1AR, hcaw1, hw1wr⟩ := of_decide_eq_true hc1
  have none1 : ∀ W', AR G l W' → ¬ (X.co a W' ∧ X.co W' w1) := by
    rintro W' hW' ⟨h1, h2⟩
    refine hmin1 W' (List.mem_filter.mpr ⟨hws W' (ar_wat hW'), decide_eq_true ⟨hW', h1, Or.inl ?_⟩⟩) h2
    rcases hw1wr with h | h
    · exact co_trans hc h2 h
    · rw [← h]; exact h2
  -- it is a release
  obtain ⟨r1, hk1⟩ := hw1AR
  have hrel1 : RelP G l r1 w1 := by
    rcases hk1 with hk | hk
    · exact absurd hk.2.1 (read_nonzero hc hp ha hk.1 hcaw1 none1)
    · exact hk
  -- its acquire is `a`
  obtain ⟨ra1, wa1, ha1, hm1⟩ := hp.owned r1 w1 hrel1
  have hwa1 : wa1 = a := by
    apply Classical.byContradiction; intro hne'
    rcases co_total_at G X init hc hp.strong (rmwAt_wat ha1.1) (rmwAt_wat ha.1) hne' with h | h
    · exact minbad wa1 ⟨ra1, r1, w1, a, ha1, hm1, ⟨ra, Or.inl ha⟩, h, hcaw1⟩ h
    · exact none1 wa1 ⟨ra1, Or.inl ha1⟩ ⟨h, hm1.2.2.1⟩
  subst hwa1
  -- so it is `a`'s matched release
  have hw1 : w1 = wr := by
    rcases hw1wr with h | h
    · exact absurd ⟨hcaw1, h⟩ (hm.2.2.2 r1 w1 hrel1 (by rw [← hm1.2.1, hm.2.1]) (co_ne hc h))
    · exact h
  subst hw1
  exact none1 W hW ⟨hcaW, hcWr⟩


theorem strong_ne (hp : LockProto G X l) {a b : ι} (ha : At G l a) (hb : At G l b) (hne : a ≠ b) : MoStrong G a b :=
  hp.strong a b ha hb hne

theorem r_ne_w {r w : ι} (hr : IsR G r) (hw : IsW G w) : r ≠ w := by
  intro he; subst he; have := hr.2; rw [hw.2] at this; cases this

open Classical in
/-- **The lock chain is observed**: a lock write is observed by the read of every coherence-later
lock write, through reads-from and RMW order. -/
theorem obs_chain (hc : Consistent G X init) (hp : LockProto G X l) :
    ∀ x y, WAt G l x → X.co x y → ∀ r, RmwAt G l r y → Obs G X x r := by
  obtain ⟨ws, hws⟩ := hp.fin
  let Bad : ι → Prop := fun y => WAt G l y ∧ ∃ x, WAt G l x ∧ X.co x y ∧ ∃ r, RmwAt G l r y ∧ ¬ Obs G X x r
  apply Classical.byContradiction
  intro hneg
  simp only [not_forall] at hneg
  obtain ⟨x0, y0, hx0, hco0, r0, hr0, hn0⟩ := hneg
  have hne : ws.filter (fun x => decide (Bad x)) ≠ [] := by
    intro he
    have : y0 ∈ ws.filter (fun x => decide (Bad x)) :=
      List.mem_filter.mpr ⟨hws y0 (rmwAt_wat hr0), decide_eq_true ⟨rmwAt_wat hr0, x0, hx0, hco0, r0, hr0, hn0⟩⟩
    rw [he] at this; simp at this
  obtain ⟨y, hymem, hmin⟩ := exists_min X.co (fun _ _ _ => co_trans hc) (co_irrefl hc) _ hne
  obtain ⟨_, hbad⟩ := List.mem_filter.mp hymem
  obtain ⟨hy, x, hx, hco, r, hr, hn⟩ := of_decide_eq_true hbad
  have notbad : ∀ z, Bad z → ¬ X.co z y := fun z hz => hmin z (List.mem_filter.mpr ⟨hws z hz.1, decide_eq_true hz⟩)
  obtain ⟨hsome, hnon⟩ := rmw_succ G X init hc hp.strong hr.1 hr.2.1
  have hrf := hc.1 r hr.1.1
  have hrAt : At G l r := ⟨hr.1.1.1, hr.2.1⟩
  cases hxr : X.rf r with
  | none => exact hnon hxr x hx (co_ne hc hco) hco
  | some w' =>
    rw [hxr] at hrf
    obtain ⟨hw'w, hSL, _⟩ := hrf
    have hw' : WAt G l w' := ⟨hw'w, by rw [hSL]; exact hr.2.1⟩
    obtain ⟨hco', hbet⟩ := hsome w' hxr
    have step : MoStrong G w' r ∧ (Rf X w' r ∨ Rmw G w' r) :=
      ⟨strong_ne hp ⟨hw'w.1, hw'.2⟩ hrAt (r_ne_w hr.1.1 hw'w).symm, Or.inl hxr⟩
    apply hn
    by_cases he : x = w'
    · subst he; exact Relation.TransGen.single step
    · rcases co_total_at G X init hc hp.strong hx hw' he with h | h
      · obtain ⟨r'', hr''⟩ := hp.pair w' hw'
        have hobs : Obs G X x r'' := by
          apply Classical.byContradiction; intro hn'
          exact notbad w' ⟨hw', x, hx, h, r'', hr'', hn'⟩ hco'
        have s2 : MoStrong G r'' w' ∧ (Rf X r'' w' ∨ Rmw G r'' w') :=
          ⟨strong_ne hp ⟨hr''.1.1.1, hr''.2.1⟩ ⟨hw'w.1, hw'.2⟩ (r_ne_w hr''.1.1 hw'w), Or.inr hr''.1⟩
        exact (hobs.tail s2).tail step
      · exact absurd ⟨h, hco⟩ (hbet x hx (co_ne hc hco))

/-- **Critical sections are ordered**: of two distinct acquires on one lock, the release matched to
the first synchronizes with the second (§8.7 (c)). -/
theorem sections_ordered (hc : Consistent G X init) (hp : LockProto G X l) {ra wa rr wr ra' wa' rr' wr' : ι}
    (ha : AcqP G l ra wa) (hm : Matched G X l wa rr wr) (ha' : AcqP G l ra' wa') (hm' : Matched G X l wa' rr' wr')
    (hne : wa ≠ wa') : Sw G X wr ra' ∨ Sw G X wr' ra := by
  have sw : ∀ {ra wa rr wr ra' wa' : ι}, AcqP G l ra wa → Matched G X l wa rr wr → AcqP G l ra' wa' →
      X.co wa wa' → Sw G X wr ra' := by
    intro ra wa rr wr ra' wa' ha hm ha' hco
    have hnot := mutex hc hp ha hm wa' ⟨ra', Or.inl ha'⟩
    have hne2 : wr ≠ wa' := by
      intro he; have h1 := hm.1.2.1; have h2 := ha'.2.2.1; rw [he] at h1; rw [h1] at h2; cases h2
    have hco2 : X.co wr wa' := by
      rcases co_total_at G X init hc hp.strong (rmwAt_wat hm.1.1) (rmwAt_wat ha'.1) hne2 with h | h
      · exact h
      · exact absurd ⟨hco, h⟩ hnot
    exact ⟨hm.1.2.2, ha'.2.2.2, wr, ra', Or.inl rfl, obs_chain hc hp wr wa' (rmwAt_wat hm.1.1) hco2 ra' ha'.1, Or.inl rfl⟩
  rcases co_total_at G X init hc hp.strong (rmwAt_wat ha.1) (rmwAt_wat ha'.1) hne with h | h
  · exact Or.inl (sw ha hm ha' h)
  · exact Or.inr (sw ha' hm' ha h)


open Classical in
/-- **Lock values are 0 or 1** when the lock starts at 0: an acquire writes 1, a release 0, and a
failed CAS writes back the value it read, which is its predecessor's (or the initial value). -/
theorem lock_vals (hc : Consistent G X init) (hp : LockBase G l) (h0 : init l = 0) :
    ∀ w, WAt G l w → (G.ev w).val = 0 ∨ (G.ev w).val = 1 := by
  obtain ⟨ws, hws⟩ := hp.fin
  let Bad : ι → Prop := fun w => WAt G l w ∧ ¬ ((G.ev w).val = 0 ∨ (G.ev w).val = 1)
  apply Classical.byContradiction
  intro hneg
  simp only [not_forall] at hneg
  obtain ⟨w0, hw0, hb0⟩ := hneg
  have hne : ws.filter (fun x => decide (Bad x)) ≠ [] := by
    intro he
    have : w0 ∈ ws.filter (fun x => decide (Bad x)) := List.mem_filter.mpr ⟨hws w0 hw0, decide_eq_true ⟨hw0, hb0⟩⟩
    rw [he] at this; simp at this
  obtain ⟨w, hwmem, hmin⟩ := exists_min X.co (fun _ _ _ => co_trans hc) (co_irrefl hc) _ hne
  obtain ⟨_, hbad⟩ := List.mem_filter.mp hwmem
  obtain ⟨hw, hnv⟩ := of_decide_eq_true hbad
  obtain ⟨r, hr, hk⟩ := hp.pairk w hw
  rcases hk with hk | hk | hk
  · exact hnv (Or.inr hk.2.2.1)
  · apply hnv
    rw [hk.2.2]
    have hrf := hc.1 r hr.1.1
    cases hx : X.rf r with
    | none => rw [hx] at hrf; rw [hrf, hr.2.1, h0]; exact Or.inl rfl
    | some w' =>
      rw [hx] at hrf
      obtain ⟨hw'w, hSL, hval⟩ := hrf
      have hw' : WAt G l w' := ⟨hw'w, by rw [hSL]; exact hr.2.1⟩
      have hco := (rmw_succ G X init hc hp.strong hr.1 hr.2.1).1 w' hx |>.1
      rw [← hval]
      apply Classical.byContradiction; intro hn'
      exact hmin w' (List.mem_filter.mpr ⟨hws w' hw', decide_eq_true ⟨hw', hn'⟩⟩) hco
  · exact hnv (Or.inl hk.2.1)

end

end TIV.Meta.Lock
