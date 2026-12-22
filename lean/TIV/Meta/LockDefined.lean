/-
Safety in the full memory model with contended locks (step d to e).

For a kernel accepted by the renaming check `tchkR`, every tile block's run under any oracle is
related to its canonical run (`exec_relR`): it completes with an aligned trace, or diverges with a
trace aligned to a prefix of the canonical one. Facts checked on the canonical runs (`LockFacts`)
then transfer to every legal execution: each lock word follows the lock protocol (`LockProto`),
conflicting accesses of different blocks outside lock words lie in critical sections of one lock,
which `sections_ordered` orders by happens-before, and the launch is defined (`DefinedF`).
-/
import TIV.Meta.RenameExec
import TIV.Meta.LockChain
import TIV.Meta.LockSafe

namespace TIV.Meta.LD

open TIV TIV.Sem TIV.Meta TIV.Meta.Ren TIV.Meta.Lock

/-! ### Block runs related to their canonical runs -/

theorem srr_init2 {L L' : Launch} (hs : allocShapes L = allocShapes L') :
    SRR (Ren.mk id (fun _ => False) (fun _ => False) 0 0) L.initState L'.initState :=
  ⟨rfl, rfl, layout_shape_eq hs, rfl, rfl, rfl, rfl, ⟨id, id⟩, fun _ _ _ h => by simp [Launch.initState] at h,
    fun _ h => by simp [Launch.initState] at h, fun _ h => h.elim, fun _ h => h.elim, by simp [Launch.initState],
    by simp [Launch.initState], by simp [Launch.initState]; exact .nil⟩

theorem paramVals_tile (K : Kernel) (L : Launch) : ∀ v ∈ paramVals K L, isTok v = false := by
  intro v hv
  simp only [paramVals, List.mem_mapIdx] at hv
  obtain ⟨i, _, rfl⟩ := hv
  split <;> rfl

theorem er_init (K : Kernel) (L : Launch) (r : Ren) :
    Ren.ER r (fun _ => false) (fun _ => false) (fun _ => none) (bindN (fun _ => default) 0 (paramVals K L))
      (bindN (fun _ => default) 0 (paramVals K L)) := by
  intro x
  refine ⟨Or.inl ⟨rfl, ?_⟩, fun _ => ⟨fun _ => rfl, fun h => (by cases h)⟩, fun _ h => (by cases h)⟩
  rw [bindN_apply]
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact paramVals_tile K L _ (List.getElem_mem _)
  · rfl

/-- The relation of a block's run to its canonical run. -/
def BlockRel (C R : Except Fail (SCtrl × List Val) × HS) : Prop :=
  (∃ r, R.1 = .error .diverge ∧ DivR r C.2 R.2) ∨
  ∃ r c vs1 vs2, C.1 = .ok (c, vs1) ∧ R.1 = .ok (c, vs2) ∧ SRR r C.2 R.2

/-- **Every block run is related to its canonical run**, under any two oracles and on any two
launches with the same shapes, arguments and grid (the check does not look at data). -/
theorem block_rel2 (fm : FloatModel) (hm : MmaSize fm) (K : Kernel) (L L' : Launch) (k : Nat) (outs : List Bool × List Bool)
    (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs) (o1 o2 : Oracle)
    (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args) (hg : L.grid = L'.grid)
    {c : SCtrl} {vs : List Val} (hok : (handle o1 (blockTree fm K L k) L.initState).1 = .ok (c, vs)) :
    BlockRel (handle o1 (blockTree fm K L k) L.initState) (handle o2 (blockTree fm K L' k) L'.initState) := by
  have hT : blockTree fm K L' k = blockTree fm K L k := by
    unfold blockTree; rw [paramVals_contents K hs ha, hg]
  rw [hT]
  let r0 : Ren := Ren.mk id (fun _ => False) (fun _ => False) 0 0
  have hrel : RelR o1 o2 r0 (ORR outs.1 outs.2) (blockTree fm K L k) (blockTree fm K L k) := by
    unfold blockTree
    exact relR_bind (R := fun _ _ _ => True) (relR_setBlk (relR_pure trivial)) fun r' _ _ _ _ =>
      exec_relR fm hm _ K.body _ _ _ outs ht r' _ _ (er_init K L r')
  have h1 : handle o1 (blockTree fm K L k) L.initState = (.ok (c, vs), (handle o1 (blockTree fm K L k) L.initState).2) := by
    rw [← hok]
  rcases hrel _ _ (srr_init2 hs) _ _ h1 with ⟨r', s2', hd, _, hdv⟩ | ⟨r', a2, s2', h2, _, hr, hs'⟩
  · left; exact ⟨r', by rw [hd], by rw [hd]; exact hdv⟩
  · right
    obtain ⟨c2, vs2⟩ := a2
    have hc : c = c2 := hr.1
    subst hc
    exact ⟨r', c, vs, vs2, hok, by rw [h2], by rw [h2]; exact hs'⟩

theorem block_rel (fm : FloatModel) (hm : MmaSize fm) (K : Kernel) (L : Launch) (k : Nat) (outs : List Bool × List Bool)
    (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs) (o1 o2 : Oracle)
    {c : SCtrl} {vs : List Val} (hok : (handle o1 (blockTree fm K L k) L.initState).1 = .ok (c, vs)) :
    BlockRel (handle o1 (blockTree fm K L k) L.initState) (handle o2 (blockTree fm K L k) L.initState) :=
  block_rel2 fm hm K L L k outs ht o1 o2 rfl rfl rfl hok

/-! ### Positional alignment of a block run with its canonical run -/

theorem gl {l m : List Event} {i : Nat} (h : i < l.length) : (l ++ m)[i]! = l[i]! := by
  rw [getElem!_pos (l ++ m) i (by simp; omega), getElem!_pos l i h, List.getElem_append_left h]

theorem gr {l m : List Event} {i : Nat} (h : i < m.length) : (l ++ m)[l.length + i]! = m[i]! := by
  rw [getElem!_pos (l ++ m) _ (by simp; omega), getElem!_pos m i h, List.getElem_append_right (by omega)]
  simp

theorem flat_len {α} (ps : List (α × α)) : (ps.flatMap fun q => [q.1, q.2]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons q ps ih => simp [List.flatMap_cons, ih]; omega

theorem flat_get : ∀ (ps : List (Event × Event)) (t : Nat), t < ps.length →
    (ps.flatMap fun q => [q.1, q.2])[2 * t]! = ps[t]!.1 ∧ (ps.flatMap fun q => [q.1, q.2])[2 * t + 1]! = ps[t]!.2
  | [], t, h => by simp at h
  | q :: ps, 0, _ => by simp
  | q :: ps, t + 1, h => by
    obtain ⟨e1, e2⟩ := flat_get ps t (by simpa using h)
    have hl : [q.1, q.2].length = 2 := rfl
    have hlen : t < ps.length := by simpa using h
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons]
      have := gr (l := [q.1, q.2]) (m := ps.flatMap fun q => [q.1, q.2]) (i := 2 * t) (by rw [flat_len]; omega)
      rw [hl] at this; rw [show 2 * (t + 1) = 2 + 2 * t by omega, this, e1]; simp
    · simp only [List.flatMap_cons]
      have := gr (l := [q.1, q.2]) (m := ps.flatMap fun q => [q.1, q.2]) (i := 2 * t + 1) (by rw [flat_len]; omega)
      rw [hl] at this; rw [show 2 * (t + 1) + 1 = 2 + (2 * t + 1) by omega, this, e2]; simp

/-- An extra event of a trace (at an extra id of `F`): a failed compare-and-swap lane, paired with its
neighbor, copying the attributes of an acquire read `e`. -/
def XEv (F : Nat → Prop) (T : List Event) (i : Nat) (e : Event) : Prop :=
  i < T.length ∧ F T[i]!.inst ∧ T[i]!.addr = e.addr ∧ T[i]!.blk = e.blk ∧ T[i]!.ord = e.ord ∧ T[i]!.scope = e.scope ∧
    T[i]!.rmw = e.rmw ∧ e.kind = .read ∧ e.ord = .acquire ∧
    (T[i]!.kind = .read → i + 1 < T.length ∧ T[i + 1]!.kind = .write ∧ T[i + 1]!.inst = T[i]!.inst ∧
      T[i + 1]!.addr = T[i]!.addr ∧ T[i + 1]!.rmw = T[i]!.rmw ∧ T[i]!.val ≠ 0 ∧ T[i + 1]!.val = T[i]!.val) ∧
    (T[i]!.kind = .write → 0 < i ∧ T[i - 1]!.kind = .read ∧ T[i - 1]!.inst = T[i]!.inst ∧
      T[i - 1]!.addr = T[i]!.addr ∧ T[i - 1]!.rmw = T[i]!.rmw ∧ T[i - 1]!.val ≠ 0 ∧ T[i]!.val = T[i - 1]!.val) ∧
    (T[i]!.kind = .read ∨ T[i]!.kind = .write)

theorem xev_append {F : Nat → Prop} {T : List Event} {i : Nat} {e : Event} (h : XEv F T i e) (m : List Event) :
    XEv F (T ++ m) i e := by
  obtain ⟨hi, f, a, b, o, sc, rm, ek, eo, hr, hw, hk⟩ := h
  rw [← gl (m := m) hi] at f a b o sc rm hk hr hw
  refine ⟨by simp; omega, f, a, b, o, sc, rm, ek, eo, fun hk' => ?_, fun hk' => ?_, hk⟩
  · obtain ⟨h', k1, k2, k3, k4, k5, k6⟩ := hr hk'
    rw [← gl (m := m) h'] at k1 k2 k3 k4 k6
    exact ⟨by simp; omega, k1, k2, k3, k4, k5, k6⟩
  · obtain ⟨h', k1, k2, k3, k4, k5, k6⟩ := hw hk'
    rw [← gl (m := m) (show i - 1 < T.length by omega)] at k1 k2 k3 k4 k5 k6
    exact ⟨h', k1, k2, k3, k4, k5, k6⟩

theorem gm {pre ex post : List Event} {t : Nat} (h : t < ex.length) : (pre ++ ex ++ post)[pre.length + t]! = ex[t]! := by
  rw [List.append_assoc, gr (by simp; omega), gl h]

/-- Every event of an extras block is an extra event, wherever the block sits. -/
theorem xev_of_spinX {F : Nat → Prop} {ex : List Event} {e e' : Event} (hx : SpinX F ex e)
    (he : e'.addr = e.addr ∧ e'.blk = e.blk ∧ e'.ord = e.ord ∧ e'.scope = e.scope ∧ e'.rmw = e.rmw ∧ e'.kind = e.kind)
    (pre post : List Event) : ∀ t < ex.length, XEv F (pre ++ ex ++ post) (pre.length + t) e' := by
  obtain ⟨ps, rfl, hp, _, hk⟩ := hx
  intro t ht
  have hne : ps ≠ [] := by intro h; subst h; simp at ht
  obtain ⟨ek, eo⟩ := hk hne
  obtain ⟨ea, eb, eo', es, er, ekk⟩ := he
  have hlen : (pre ++ ps.flatMap (fun q => [q.1, q.2]) ++ post).length = pre.length + 2 * ps.length + post.length := by
    rw [List.length_append, List.length_append, flat_len]
  rw [flat_len] at ht
  rcases Nat.mod_two_eq_zero_or_one t with hm | hm
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
    have hu : u < ps.length := by omega
    obtain ⟨g1, g2⟩ := flat_get ps u hu
    have hpu : ps[u]! = ps[u] := getElem!_pos ps u hu
    obtain ⟨f1, i21, k1, k2, v1, v2, a1, a2, b1, b2, o1, o2, s1, s2, r1, r2⟩ := hp _ (List.getElem_mem hu)
    have gA : (pre ++ ps.flatMap (fun q => [q.1, q.2]) ++ post)[pre.length + 2 * u]! = ps[u].1 := by
      rw [gm (by rw [flat_len]; omega), g1, hpu]
    have gB : (pre ++ ps.flatMap (fun q => [q.1, q.2]) ++ post)[pre.length + 2 * u + 1]! = ps[u].2 := by
      rw [show pre.length + 2 * u + 1 = pre.length + (2 * u + 1) by omega, gm (by rw [flat_len]; omega), g2, hpu]
    unfold XEv
    rw [gA]
    refine ⟨by rw [hlen]; omega, f1, by rw [a1, ea], by rw [b1, eb], by rw [o1, eo'], by rw [s1, es], by rw [r1, er],
      by rw [ekk, ek], by rw [eo', eo], fun _ => ⟨by rw [hlen]; omega, ?_⟩, fun hw => (by rw [k1] at hw; cases hw), Or.inl k1⟩
    rw [gB]; exact ⟨k2, i21, by rw [a2, a1], by rw [r2, r1], v1, v2⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
    have hu : u < ps.length := by omega
    obtain ⟨g1, g2⟩ := flat_get ps u hu
    have hpu : ps[u]! = ps[u] := getElem!_pos ps u hu
    obtain ⟨f1, i21, k1, k2, v1, v2, a1, a2, b1, b2, o1, o2, s1, s2, r1, r2⟩ := hp _ (List.getElem_mem hu)
    have gA : (pre ++ ps.flatMap (fun q => [q.1, q.2]) ++ post)[pre.length + (2 * u + 1) - 1]! = ps[u].1 := by
      rw [show pre.length + (2 * u + 1) - 1 = pre.length + 2 * u by omega, gm (by rw [flat_len]; omega), g1, hpu]
    have gB : (pre ++ ps.flatMap (fun q => [q.1, q.2]) ++ post)[pre.length + (2 * u + 1)]! = ps[u].2 := by
      rw [gm (by rw [flat_len]; omega), g2, hpu]
    unfold XEv
    rw [gB]
    refine ⟨by rw [hlen]; omega, by rw [i21]; exact f1, by rw [a2, ea], by rw [b2, eb], by rw [o2, eo'], by rw [s2, es],
      by rw [r2, er], by rw [ekk, ek], by rw [eo', eo], fun hr => (by rw [k2] at hr; cases hr), fun _ => ⟨by omega, ?_⟩, Or.inr k2⟩
    rw [gA]; exact ⟨k1, i21.symm, by rw [a1, a2], by rw [r1, r2], v1, v2⟩

/-- A position map from run 2's trace into run 1's: matched positions agree and come in order,
unmatched ones are extras copying a run-1 acquire read, and every run-1 position before a matched one
is matched or a run-1 extra. -/
def AlignF (r : Ren) (T1 T2 : List Event) (f : Nat → Option Nat) : Prop :=
  (∀ i2 i1, i2 < T2.length → f i2 = some i1 → i1 < T1.length ∧ EvR r T1[i1]! T2[i2]! ∧ AK T1[i1]! ∧ AK T2[i2]! ∧
      WL (T1.take i1) (T2.take i2) T1[i1]! T2[i2]!) ∧
  (∀ i2 j2 i1 j1, i2 < j2 → j2 < T2.length → f i2 = some i1 → f j2 = some j1 → i1 < j1) ∧
  (∀ i2, i2 < T2.length → f i2 = none → ∃ j1 < T1.length, XEv r.F2 T2 i2 T1[j1]!) ∧
  (∀ i2 i1, i2 < T2.length → f i2 = some i1 → ∀ j1 < i1, (∃ j2 < i2, f j2 = some j1) ∨ ∃ e, XEv r.F1 T1 j1 e)

/-- Every run-1 position is matched or a run-1 extra. -/
def Total (r : Ren) (T1 : List Event) (f : Nat → Option Nat) (n2 : Nat) : Prop :=
  ∀ j1 < T1.length, (∃ j2 < n2, f j2 = some j1) ∨ ∃ e, XEv r.F1 T1 j1 e

theorem take_app {l m : List Event} {i : Nat} (h : i ≤ l.length) : (l ++ m).take i = l.take i :=
  List.take_append_of_le_length h

/-- An atomic write's matched position follows its paired read's. -/
def Adj (T2 : List Event) (f : Nat → Option Nat) : Prop :=
  ∀ i2 i1, i2 < T2.length → f i2 = some i1 → T2[i2]!.kind = .write → T2[i2]!.rmw.isSome = true →
    0 < i2 ∧ 0 < i1 ∧ f (i2 - 1) = some (i1 - 1)

theorem spinX_write {F : Nat → Prop} {ex : List Event} {e : Event} (h : SpinX F ex e) (hw : e.kind = .write) : ex = [] := by
  obtain ⟨ps, rfl, _, _, hk⟩ := h
  cases ps with
  | nil => rfl
  | cons q ps => have := (hk (by simp)).1; rw [hw] at this; cases this

theorem trR_align {r : Ren} : ∀ {T1 T2 : List Event}, TrR r T1 T2 → ∃ f, AlignF r T1 T2 f ∧ Total r T1 f T2.length ∧
    Adj T2 f ∧ (0 < T2.length → f (T2.length - 1) = some (T1.length - 1))
  | _, _, .nil => ⟨fun _ => none, ⟨fun _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h, fun _ h => by simp at h,
      fun _ _ h => by simp at h⟩, fun _ h => by simp at h, fun _ _ h => by simp at h, fun h => by simp at h⟩
  | _, _, @TrR.step _ l1 l2 ex1 ex2 e1 e2 ht hx1 hx2 he hw hak => by
    obtain ⟨f, ⟨m1, m2, m3, m4⟩, tot, adj, lastm⟩ := trR_align ht
    have hlen1 : (l1 ++ ex1 ++ [e1]).length = l1.length + ex1.length + 1 := by simp; omega
    have hlen2 : (l2 ++ ex2 ++ [e2]).length = l2.length + ex2.length + 1 := by simp; omega
    have g1 : ∀ j, j < l1.length → (l1 ++ ex1 ++ [e1])[j]! = l1[j]! := fun j hj => by rw [List.append_assoc, gl hj]
    have g2 : ∀ j, j < l2.length → (l2 ++ ex2 ++ [e2])[j]! = l2[j]! := fun j hj => by rw [List.append_assoc, gl hj]
    have E1 : (l1 ++ ex1 ++ [e1])[l1.length + ex1.length]! = e1 := by
      have := gr (l := l1 ++ ex1) (m := [e1]) (i := 0) (by simp); simpa using this
    have E2 : (l2 ++ ex2 ++ [e2])[l2.length + ex2.length]! = e2 := by
      have := gr (l := l2 ++ ex2) (m := [e2]) (i := 0) (by simp); simpa using this
    let f' : Nat → Option Nat := fun i =>
      if i < l2.length then f i else if i < l2.length + ex2.length then none
      else if i = l2.length + ex2.length then some (l1.length + ex1.length) else none
    have hf_old : ∀ i, i < l2.length → f' i = f i := fun i hi => by simp [f', hi]
    have hf_ex : ∀ i, l2.length ≤ i → i < l2.length + ex2.length → f' i = none := fun i h1 h2 => by
      simp [f', h2, show ¬ i < l2.length by omega]
    have hf_new : f' (l2.length + ex2.length) = some (l1.length + ex1.length) := by
      simp only [f', show ¬ (l2.length + ex2.length < l2.length + ex2.length) by omega, ite_false, ite_true]
      split
      · omega
      · rfl
    have hf_cases : ∀ i, i < l2.length + ex2.length + 1 →
        (i < l2.length ∧ f' i = f i) ∨ (l2.length ≤ i ∧ i < l2.length + ex2.length ∧ f' i = none) ∨
        (i = l2.length + ex2.length ∧ f' i = some (l1.length + ex1.length)) := by
      intro i hi
      by_cases h1 : i < l2.length
      · exact Or.inl ⟨h1, hf_old i h1⟩
      · by_cases h2 : i < l2.length + ex2.length
        · exact Or.inr (Or.inl ⟨by omega, h2, hf_ex i (by omega) h2⟩)
        · exact Or.inr (Or.inr ⟨by omega, by rw [show i = l2.length + ex2.length by omega]; exact hf_new⟩)
    have hsym : e1.addr = e2.addr ∧ e1.blk = e2.blk ∧ e1.ord = e2.ord ∧ e1.scope = e2.scope ∧ e1.rmw = e2.rmw ∧ e1.kind = e2.kind :=
      ⟨he.2.2.2.1, he.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.1⟩
    have hrefl : e1.addr = e1.addr ∧ e1.blk = e1.blk ∧ e1.ord = e1.ord ∧ e1.scope = e1.scope ∧ e1.rmw = e1.rmw ∧ e1.kind = e1.kind :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨f', ⟨fun i2 i1 hi hf => ?_, fun i2 j2 i1 j1 hij hj hfi hfj => ?_, fun i2 hi hf => ?_, fun i2 i1 hi hf j1 hj1 => ?_⟩, ?_,
      fun i2 i1 hi hf hwr hat => ?_, fun _ => ?_⟩
    · -- matched positions
      rw [hlen2] at hi
      rcases hf_cases i2 hi with ⟨hl, he'⟩ | ⟨_, _, he'⟩ | ⟨rfl, he'⟩
      · rw [he'] at hf
        obtain ⟨h1, ev, a1, a2, wl⟩ := m1 i2 i1 hl hf
        refine ⟨by rw [hlen1]; omega, ?_⟩
        rw [g1 i1 h1, g2 i2 hl, List.append_assoc, take_app (by omega), List.append_assoc, take_app (by omega)]
        exact ⟨ev, a1, a2, wl⟩
      · rw [he'] at hf; cases hf
      · rw [he'] at hf; simp only [Option.some.injEq] at hf; subst hf
        refine ⟨by rw [hlen1]; omega, ?_⟩
        have t1 : (l1 ++ ex1 ++ [e1]).take (l1.length + ex1.length) = l1 ++ ex1 := by
          rw [take_app (by simp), ← List.length_append]; exact List.take_length
        have t2 : (l2 ++ ex2 ++ [e2]).take (l2.length + ex2.length) = l2 ++ ex2 := by
          rw [take_app (by simp), ← List.length_append]; exact List.take_length
        rw [E1, E2, t1, t2]
        exact ⟨he, hak.1, hak.2, hw⟩
    · -- order
      rw [hlen2] at hj
      rcases hf_cases j2 hj with ⟨hl, he'⟩ | ⟨_, _, he'⟩ | ⟨rfl, he'⟩
      · rw [he'] at hfj
        rw [hf_old i2 (by omega)] at hfi
        exact m2 i2 j2 i1 j1 hij hl hfi hfj
      · rw [he'] at hfj; cases hfj
      · rw [he'] at hfj; simp only [Option.some.injEq] at hfj; subst hfj
        rcases hf_cases i2 (by omega) with ⟨hl, he''⟩ | ⟨_, _, he''⟩ | ⟨rfl, _⟩
        · rw [he''] at hfi; have := (m1 i2 i1 hl hfi).1; omega
        · rw [he''] at hfi; cases hfi
        · omega
    · -- extras
      rw [hlen2] at hi
      rcases hf_cases i2 hi with ⟨hl, he'⟩ | ⟨h1, h2, _⟩ | ⟨rfl, he'⟩
      · rw [he'] at hf
        obtain ⟨j1, hj1, hxe⟩ := m3 i2 hl hf
        refine ⟨j1, by rw [hlen1]; omega, ?_⟩
        rw [g1 j1 hj1, List.append_assoc]
        exact xev_append hxe _
      · refine ⟨l1.length + ex1.length, by rw [hlen1]; omega, ?_⟩
        rw [E1]
        have := xev_of_spinX hx2 (e' := e1) hsym l2 [e2] (i2 - l2.length) (by omega)
        rwa [show l2.length + (i2 - l2.length) = i2 by omega] at this
      · rw [he'] at hf; cases hf
    · -- prefix
      rw [hlen2] at hi
      rcases hf_cases i2 hi with ⟨hl, he'⟩ | ⟨_, _, he'⟩ | ⟨rfl, he'⟩
      · rw [he'] at hf
        rcases m4 i2 i1 hl hf j1 hj1 with ⟨j2, hj2, hfj⟩ | ⟨e, hxe⟩
        · exact Or.inl ⟨j2, hj2, by rw [hf_old j2 (by omega)]; exact hfj⟩
        · have h1 := (m1 i2 i1 hl hf).1
          exact Or.inr ⟨e, by rw [List.append_assoc]; exact xev_append hxe _⟩
      · rw [he'] at hf; cases hf
      · rw [he'] at hf; simp only [Option.some.injEq] at hf; subst hf
        by_cases hj : j1 < l1.length
        · rcases tot j1 hj with ⟨j2, hj2, hfj⟩ | ⟨e, hxe⟩
          · exact Or.inl ⟨j2, by omega, by rw [hf_old j2 hj2]; exact hfj⟩
          · exact Or.inr ⟨e, by rw [List.append_assoc]; exact xev_append hxe _⟩
        · right; refine ⟨e1, ?_⟩
          have := xev_of_spinX hx1 (e' := e1) hrefl l1 [e1] (j1 - l1.length) (by omega)
          rwa [show l1.length + (j1 - l1.length) = j1 by omega] at this
    · -- totality
      intro j1 hj1
      rw [hlen1] at hj1
      by_cases hj : j1 < l1.length
      · rcases tot j1 hj with ⟨j2, hj2, hfj⟩ | ⟨e, hxe⟩
        · exact Or.inl ⟨j2, by rw [hlen2]; omega, by rw [hf_old j2 hj2]; exact hfj⟩
        · exact Or.inr ⟨e, by rw [List.append_assoc]; exact xev_append hxe _⟩
      · by_cases hj' : j1 < l1.length + ex1.length
        · right; refine ⟨e1, ?_⟩
          have := xev_of_spinX hx1 (e' := e1) hrefl l1 [e1] (j1 - l1.length) (by omega)
          rwa [show l1.length + (j1 - l1.length) = j1 by omega] at this
        · left; refine ⟨l2.length + ex2.length, by rw [hlen2]; omega, ?_⟩
          rw [show j1 = l1.length + ex1.length by omega]; exact hf_new
    · -- adjacency of atomic writes and their reads
      rw [hlen2] at hi
      rcases hf_cases i2 hi with ⟨hl, he'⟩ | ⟨_, _, he'⟩ | ⟨rfl, he'⟩
      · rw [he'] at hf
        rw [g2 i2 hl] at hwr hat
        obtain ⟨h1, h2, h3⟩ := adj i2 i1 hl hf hwr hat
        exact ⟨h1, h2, by rw [hf_old (i2 - 1) (by omega)]; exact h3⟩
      · rw [he'] at hf; cases hf
      · rw [he'] at hf; simp only [Option.some.injEq] at hf; subst hf
        rw [E2] at hwr hat
        have hx2' := spinX_write hx2 hwr
        have hx1' := spinX_write hx1 (by rw [he.2.2.1]; exact hwr)
        subst hx2' hx1'
        obtain ⟨⟨p1, p2, hp1, hp2, _⟩, _⟩ := hw (by rw [he.2.2.1]; exact hwr) (by rw [he.2.2.2.2.2.2.2.1]; exact hat)
        simp only [List.append_nil] at hp1 hp2
        have hl2 : 0 < l2.length := by
          cases l2 with
          | nil => simp at hp2
          | cons _ _ => simp
        have hl1 : 0 < l1.length := by
          cases l1 with
          | nil => simp at hp1
          | cons _ _ => simp
        simp only [List.length_nil, Nat.add_zero]
        refine ⟨hl2, hl1, ?_⟩
        rw [hf_old _ (by omega)]
        exact lastm hl2
    · -- the last positions are matched
      rw [hlen2, hlen1]
      simp only [Nat.add_sub_cancel]
      exact hf_new

/-- The matched run-1 positions form a prefix `[0, N)` of run 1's trace (up to run-1 extras), which is
the whole trace or ends at an acquire read. -/
def Bound (r : Ren) (T1 T2 : List Event) (f : Nat → Option Nat) : Prop :=
  ∃ N ≤ T1.length, (∀ j1 < N, (∃ j2 < T2.length, f j2 = some j1) ∨ ∃ e, XEv r.F1 T1 j1 e) ∧
    (∀ j2 i1, j2 < T2.length → f j2 = some i1 → i1 < N) ∧ (N < T1.length → T1[N]!.kind = .read ∧ T1[N]!.ord = .acquire)

theorem divR_align {r : Ren} {s1 s2 : HS} (h : DivR r s1 s2) :
    ∃ f, AlignF r s1.trace.toList s2.trace.toList f ∧ Adj s2.trace.toList f ∧ Bound r s1.trace.toList s2.trace.toList f := by
  obtain ⟨l1, ex1, e1, rest, l2, ex, h1, hx1, ht, hx, hne, h2⟩ := h
  obtain ⟨f, ⟨m1, m2, m3, m4⟩, tot, adj, _⟩ := trR_align ht
  rw [h1, h2]
  let T1 := l1 ++ ex1 ++ e1 :: rest
  have g1 : ∀ j, j < l1.length → T1[j]! = l1[j]! := fun j hj => by simp only [T1]; rw [List.append_assoc, gl hj]
  have g2 : ∀ j, j < l2.length → (l2 ++ ex)[j]! = l2[j]! := fun j hj => gl hj
  have E1 : T1[l1.length + ex1.length]! = e1 := by
    have := gr (l := l1 ++ ex1) (m := e1 :: rest) (i := 0) (by simp); simpa [T1] using this
  have hlen1 : T1.length = l1.length + ex1.length + 1 + rest.length := by simp [T1]; omega
  have hT1 : ∀ j, j < l1.length → T1.take j = l1.take j := fun j hj => by
    simp only [T1]; rw [List.append_assoc, take_app (by omega)]
  have hT2 : ∀ j, j < l2.length → (l2 ++ ex).take j = l2.take j := fun j hj => take_app (by omega)
  refine ⟨fun i => if i < l2.length then f i else none, ⟨fun i2 i1 hi hf => ?_, fun i2 j2 i1 j1 hij hj hfi hfj => ?_,
    fun i2 hi hf => ?_, fun i2 i1 hi hf j1 hj1 => ?_⟩, fun i2 i1 hi hf hwr hat => ?_,
    l1.length + ex1.length, by rw [hlen1]; omega, fun j1 hj1 => ?_, fun j2 i1 hj2 hf => ?_, fun _ => ?_⟩
  · simp only at hf
    split at hf
    · rename_i hl
      obtain ⟨hb, ev, a1, a2, wl⟩ := m1 i2 i1 hl hf
      refine ⟨by rw [hlen1]; omega, ?_⟩
      rw [g1 i1 hb, g2 i2 hl, hT1 i1 hb, hT2 i2 hl]; exact ⟨ev, a1, a2, wl⟩
    · cases hf
  · simp only at hfi hfj
    split at hfj
    · split at hfi
      · exact m2 i2 j2 i1 j1 hij (by assumption) hfi hfj
      · cases hfi
    · cases hfj
  · simp only at hf
    split at hf
    · rename_i hl
      obtain ⟨j1, hj1, hxe⟩ := m3 i2 hl hf
      refine ⟨j1, by rw [hlen1]; omega, ?_⟩
      rw [g1 j1 hj1]; exact xev_append hxe _
    · rename_i hl
      refine ⟨l1.length + ex1.length, by rw [hlen1]; omega, ?_⟩
      rw [E1]
      have hl2 : (l2 ++ ex).length = l2.length + ex.length := by simp
      have := xev_of_spinX hx (e' := e1) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ l2 [] (i2 - l2.length) (by omega)
      rw [show l2.length + (i2 - l2.length) = i2 by omega, List.append_nil] at this
      exact this
  · simp only at hf
    split at hf
    · rename_i hl
      rcases m4 i2 i1 hl hf j1 hj1 with ⟨j2, hj2, hfj⟩ | ⟨e, hxe⟩
      · exact Or.inl ⟨j2, hj2, by simp [show j2 < l2.length by omega, hfj]⟩
      · right; refine ⟨e, ?_⟩
        have := xev_append hxe (ex1 ++ e1 :: rest)
        rwa [← List.append_assoc] at this
    · cases hf
  · -- adjacency
    simp only at hf
    split at hf
    · rename_i hl
      rw [g2 i2 hl] at hwr hat
      obtain ⟨a1, a2, a3⟩ := adj i2 i1 hl hf hwr hat
      exact ⟨a1, a2, by simp [show i2 - 1 < l2.length by omega, a3]⟩
    · cases hf
  · -- the matched prefix
    by_cases hj : j1 < l1.length
    · rcases tot j1 hj with ⟨j2, hj2, hfj⟩ | ⟨e, hxe⟩
      · exact Or.inl ⟨j2, by simp; omega, by simp [hj2, hfj]⟩
      · right; refine ⟨e, ?_⟩
        have := xev_append hxe (ex1 ++ e1 :: rest)
        rwa [← List.append_assoc] at this
    · right; refine ⟨e1, ?_⟩
      have := xev_of_spinX hx1 (e' := e1) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ l1 (e1 :: rest) (j1 - l1.length) (by omega)
      rwa [show l1.length + (j1 - l1.length) = j1 by omega] at this
  · simp only at hf
    split at hf
    · rename_i hl; have := (m1 j2 i1 hl hf).1; omega
    · cases hf
  · rw [E1]
    obtain ⟨ps, hps, _, _, hk⟩ := hx
    exact hk (by intro h0; subst h0; exact hne (by simp [hps]))

/-- **A block run aligned with its canonical run.** -/
theorem block_align {C R : Except Fail (SCtrl × List Val) × HS} (h : BlockRel C R) :
    ∃ r f, AlignF r C.2.trace.toList R.2.trace.toList f ∧ Adj R.2.trace.toList f ∧ Bound r C.2.trace.toList R.2.trace.toList f := by
  rcases h with ⟨r, _, hd⟩ | ⟨r, _, _, _, _, _, hs⟩
  · obtain ⟨f, al, adj, bd⟩ := divR_align hd
    exact ⟨r, f, al, adj, bd⟩
  · obtain ⟨f, al, tot, adj, _⟩ := trR_align hs.tr
    refine ⟨r, f, al, adj, C.2.trace.toList.length, Nat.le_refl _, fun j1 hj1 => tot j1 hj1, fun j2 i1 hj2 hf => (al.1 j2 i1 hj2 hf).1,
      fun h => absurd h (Nat.lt_irrefl _)⟩

/-! ### Facts checked on the canonical runs -/

def IsAcqR (e : Event) : Prop := e.rmw.isSome = true ∧ e.kind = .read ∧ e.ord = .acquire
def IsRelW (e : Event) : Prop := e.rmw.isSome = true ∧ e.kind = .write ∧ e.ord = .release

/-- A canonical release at `i` owned by the acquire read at `ja`: the acquire comes first and the
release depends on it, and every other release of the lock word is ordered before the acquire or
after the release. -/
def Owns (T : List Event) (ja i : Nat) : Prop :=
  ja < i ∧ IsAcqR T[ja]! ∧ T[ja]!.addr = T[i]!.addr ∧ T[ja]!.inst ∈ T[i]!.deps ∧
    ∀ i' < T.length, IsRelW T[i']! → T[i']!.addr = T[i]!.addr → i' ≠ i → T[i']!.inst ∈ T[ja]!.deps ∨ T[i]!.inst ∈ T[i']!.deps

/-- Position `p` lies in a critical section of lock word `l`: between an acquire read and the
release it owns, depending on the acquire and depended on by the release, with no acquire read in
between. -/
def InSec (T : List Event) (p l : Nat) : Prop :=
  ∃ ja wr, wr < T.length ∧ IsRelW T[wr]! ∧ T[wr]!.addr = l ∧ Owns T ja wr ∧ ja < p ∧ p < wr ∧
    T[ja]!.inst ∈ T[p]!.deps ∧ T[p]!.inst ∈ T[wr]!.deps ∧ ∀ q, p < q → q < wr → ¬ IsAcqR T[q]!

/-- The facts checked on one block's canonical trace. -/
structure CanonOK (isL : Nat → Bool) (T : List Event) : Prop where
  atom : ∀ i < T.length, (isL T[i]!.addr = true ↔ T[i]!.rmw.isSome = true)
  atomK : ∀ i < T.length, T[i]!.rmw.isSome = true →
    T[i]!.rmw = some 0 ∧ T[i]!.scope = some .device ∧ (T[i]!.ord = .acquire ∨ T[i]!.ord = .release)
  ordA : ∀ i < T.length, T[i]!.ord ≠ .weak → T[i]!.rmw.isSome = true
  acqR : ∀ i < T.length, IsAcqR T[i]! → T[i]!.val = 0
  acqW : ∀ i < T.length, T[i]!.rmw.isSome = true → T[i]!.kind = .write → T[i]!.ord = .acquire →
    T[i]!.val = 1 ∧ 0 < i ∧ T[i - 1]!.val = 0
  relW : ∀ i < T.length, IsRelW T[i]! → T[i]!.val = 0
  pairR : ∀ i < T.length, IsAcqR T[i]! → i + 1 < T.length ∧ T[i + 1]!.kind = .write ∧ T[i + 1]!.inst = T[i]!.inst ∧
    T[i + 1]!.rmw = T[i]!.rmw ∧ T[i + 1]!.addr = T[i]!.addr ∧ T[i + 1]!.ord = T[i]!.ord ∧ T[i + 1]!.deps = T[i]!.deps
  owns : ∀ i < T.length, IsRelW T[i]! → ∃ ja, Owns T ja i
  rf : RaceFreeA T

/-- The facts checked on the canonical runs of a launch. -/
structure LockFacts (fm : FloatModel) (K : Kernel) (L : Launch) (isL : Nat → Bool) : Prop where
  ok : ∀ k < L.grid, BlockOk (Disj.canonRun fm K L k LockSafe.b0)
  canon : ∀ k < L.grid, CanonOK isL (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList
  cross : ∀ j < L.grid, ∀ k < L.grid, j ≠ k → ∀ p q,
    p < (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList.length → q < (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.length →
    (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList[p]!.addr = (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList[q]!.addr →
    ((Disj.canonRun fm K L j LockSafe.b0).2.trace.toList[p]!.kind = .write ∨
      (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList[q]!.kind = .write) →
    isL (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList[p]!.addr = false →
    ∃ l, InSec (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList p l ∧ InSec (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList q l

/-- Canonical traces have no extras: their acquire reads read 0 and their acquire writes follow a 0. -/
theorem canon_noX {isL : Nat → Bool} {T : List Event} (hc : CanonOK isL T) (F : Nat → Prop) (j : Nat) (e : Event) :
    ¬ XEv F T j e := by
  rintro ⟨hj, _, _, _, ho, _, _, _, eo, hrd, hwr, hk⟩
  have hacq : T[j]!.ord = .acquire := by rw [ho, eo]
  have hat : T[j]!.rmw.isSome = true := hc.ordA j hj (by rw [hacq]; decide)
  rcases hk with hk | hk
  · exact (hrd hk).2.2.2.2.2.1 (hc.acqR j hj ⟨hat, hk, hacq⟩)
  · obtain ⟨_, _, _, _, _, hv, _⟩ := hwr hk
    exact hv (hc.acqW j hj hat hk hacq).2.2

/-! ### The execution of the block runs -/

/-- The execution of block traces `T2` (no havoc). -/
def ExeOf (grid : Nat) (T2 : Nat → List Event) : MM.Exe (Nat × Nat) where
  ev := fun ki => if ki.1 < grid then { (T2 ki.1)[ki.2]! with blk := ki.1 } else default
  dom := fun ki => ki.1 < grid ∧ ki.2 < (T2 ki.1).length

section
variable {grid : Nat} {T1 T2 : Nat → List Event} {rr : Nat → Ren} {ff : Nat → Nat → Option Nat} {isL : Nat → Bool}

/-- The per-block hypotheses: canonical facts and alignments. -/
structure Blocks (grid : Nat) (T1 T2 : Nat → List Event) (rr : Nat → Ren) (ff : Nat → Nat → Option Nat) (isL : Nat → Bool) : Prop where
  canon : ∀ k < grid, CanonOK isL (T1 k)
  al : ∀ k < grid, AlignF (rr k) (T1 k) (T2 k) (ff k)
  adj : ∀ k < grid, Adj (T2 k) (ff k)
  bd : ∀ k < grid, Bound (rr k) (T1 k) (T2 k) (ff k)
  cross : ∀ j < grid, ∀ k < grid, j ≠ k → ∀ p q, p < (T1 j).length → q < (T1 k).length →
    (T1 j)[p]!.addr = (T1 k)[q]!.addr → ((T1 j)[p]!.kind = .write ∨ (T1 k)[q]!.kind = .write) →
    isL (T1 j)[p]!.addr = false → ∃ l, InSec (T1 j) p l ∧ InSec (T1 k) q l

theorem ev_eq {k i : Nat} (hk : k < grid) : (ExeOf grid T2).ev (k, i) = { (T2 k)[i]! with blk := k } := by
  simp [ExeOf, hk]

/-- An event of a block run is matched with a canonical event, or is an extra. -/
theorem classify (hb : Blocks grid T1 T2 rr ff isL) {k i : Nat} (hk : k < grid) (hi : i < (T2 k).length) :
    (∃ i1, ff k i = some i1 ∧ i1 < (T1 k).length ∧ EvR (rr k) (T1 k)[i1]! (T2 k)[i]!) ∨
    (ff k i = none ∧ ∃ j1 < (T1 k).length, XEv (rr k).F2 (T2 k) i (T1 k)[j1]!) := by
  cases h : ff k i with
  | none => exact Or.inr ⟨rfl, (hb.al k hk).2.2.1 i hi h⟩
  | some i1 =>
    obtain ⟨h1, ev, _⟩ := (hb.al k hk).1 i i1 hi h
    exact Or.inl ⟨i1, rfl, h1, ev⟩

/-- Events at lock words are atomics of device scope on lane 0; events elsewhere are not atomics. -/
theorem lock_atomic (hb : Blocks grid T1 T2 rr ff isL) {k i : Nat} (hk : k < grid) (hi : i < (T2 k).length) :
    (isL (T2 k)[i]!.addr = true ↔ (T2 k)[i]!.rmw.isSome = true) ∧
    ((T2 k)[i]!.rmw.isSome = true → (T2 k)[i]!.rmw = some 0 ∧ (T2 k)[i]!.scope = some .device ∧
      ((T2 k)[i]!.ord = .acquire ∨ (T2 k)[i]!.ord = .release)) := by
  have hc := hb.canon k hk
  rcases classify hb hk hi with ⟨i1, _, h1, ev⟩ | ⟨_, j1, hj1, hx⟩
  · obtain ⟨_, _, _, ha, _, ho, hs, hr, _⟩ := ev
    rw [← ha, ← hr, ← hs, ← ho]
    exact ⟨hc.atom i1 h1, hc.atomK i1 h1⟩
  · obtain ⟨_, _, ha, _, ho, hs, hr, ek, eo, _⟩ := hx
    have hat : (T1 k)[j1]!.rmw.isSome = true := hc.ordA j1 hj1 (by rw [eo]; decide)
    rw [ha, hr, hs, ho]
    exact ⟨⟨fun _ => hat, fun _ => (hc.atom j1 hj1).mpr hat⟩, fun _ => hc.atomK j1 hj1 hat⟩


theorem take_last {T : List Event} {i : Nat} (h0 : 0 < i) (h : i ≤ T.length) : (T.take i).getLast? = some T[i - 1]! := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left h, List.getElem?_take, if_pos (by omega)]
  rw [getElem!_pos T (i - 1) (by omega)]
  simp [List.getElem?_eq_getElem (show i - 1 < T.length by omega)]

theorem lastVal_take {T : List Event} {i : Nat} (h0 : 0 < i) (h : i ≤ T.length) : lastVal (T.take i) = T[i - 1]!.val := by
  simp [lastVal, take_last h0 h]

theorem casF_one {n : Nat} (h : 1 = casF n 0) : n = 1 := by simp [casF] at h; exact h.symm

/-- **Lock words have the base shape of the lock protocol** in the execution of the block runs. -/
theorem lock_base (hb : Blocks grid T1 T2 rr ff isL) (l : Nat) (hl : isL l = true) : LockBase (ExeOf grid T2) l := by
  let G := ExeOf grid T2
  have hev : ∀ k i, k < grid → G.ev (k, i) = { (T2 k)[i]! with blk := k } := fun k i hk => ev_eq hk
  refine ⟨?_, ?_, ?_⟩
  · -- every two accesses of a lock word are morally strong
    rintro ⟨k, i⟩ ⟨k', i'⟩ ⟨⟨hk, hi⟩, ha⟩ ⟨⟨hk', hi'⟩, ha'⟩ hne
    simp only at hk hi hk' hi'
    rw [hev k i hk] at ha; rw [hev k' i' hk'] at ha'
    simp only at ha ha'
    have s1 := ((lock_atomic hb hk hi).2 ((lock_atomic hb hk hi).1.mp (by rw [ha]; exact hl))).2.1
    have s2 := ((lock_atomic hb hk' hi').2 ((lock_atomic hb hk' hi').1.mp (by rw [ha']; exact hl))).2.1
    refine ⟨hne, by simp only [MM.SameLoc]; rw [hev k i hk, hev k' i' hk']; simp only; rw [ha, ha'], Or.inr (Or.inr ⟨.device, .device, ?_, ?_, rfl, rfl⟩)⟩
    · rw [hev k i hk]; exact s1
    · rw [hev k' i' hk']; exact s2
  · -- every lock write has a classified partner read
    rintro ⟨k, i⟩ ⟨⟨⟨hk, hi⟩, hkw⟩, ha⟩
    simp only at hk hi
    rw [hev k i hk] at hkw ha
    simp only at hkw ha
    have hat : (T2 k)[i]!.rmw.isSome = true := (lock_atomic hb hk hi).1.mp (by rw [ha]; exact hl)
    obtain ⟨hr0, hsc, hord⟩ := (lock_atomic hb hk hi).2 hat
    -- the partner read is the previous event, in both cases
    have rmwAt : ∀ (hi0 : 0 < i), (T2 k)[i - 1]!.kind = .read → (T2 k)[i - 1]!.inst = (T2 k)[i]!.inst →
        (T2 k)[i - 1]!.rmw = (T2 k)[i]!.rmw → (T2 k)[i - 1]!.addr = (T2 k)[i]!.addr → RmwAt G l (k, i - 1) (k, i) := by
      intro hi0 kr ie re ae
      refine ⟨⟨⟨⟨hk, by simp only; omega⟩, by rw [hev k _ hk]; exact kr⟩, ⟨⟨hk, hi⟩, by rw [hev k _ hk]; exact hkw⟩,
        by rw [hev k _ hk, hev k _ hk], by rw [hev k _ hk, hev k _ hk]; exact ie, ?_⟩, by rw [hev k _ hk]; simp only; rw [ae, ha],
        by rw [hev k _ hk]; exact ha⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hat
      exact ⟨t, by rw [hev k _ hk]; simp only; rw [re, ht], by rw [hev k _ hk]; simp only; exact ht⟩
    rcases classify hb hk hi with ⟨i1, hf, h1, ev⟩ | ⟨hf, j1, hj1, hx⟩
    · obtain ⟨_, _, _, _, wl⟩ := (hb.al k hk).1 i i1 hi hf
      obtain ⟨hi0, hi10, _⟩ := (hb.adj k hk) i i1 hi hf hkw hat
      have hc := hb.canon k hk
      obtain ⟨_, _, ek, _, _, eo, _, er, _⟩ := ev
      obtain ⟨⟨p1, p2, hp1, hp2, _, k2, _, i2e, _, r2, _, a2, _, o2, _, _⟩, hacq, hrel⟩ :=
        wl (by rw [ek]; exact hkw) (by rw [er]; exact hat)
      rw [take_last hi0 (by omega)] at hp2
      rw [take_last hi10 (by omega)] at hp1
      simp only [Option.some.injEq] at hp1 hp2
      subst hp1 hp2
      have hR := rmwAt hi0 k2 i2e r2 a2
      have hat1 : (T1 k)[i1]!.rmw.isSome = true := by rw [er]; exact hat
      rcases hord with ho | ho
      · obtain ⟨n, hn1, hn2⟩ := hacq (by rw [eo]; exact ho)
        obtain ⟨hv1, _, hv0⟩ := hc.acqW i1 h1 hat1 (by rw [ek]; exact hkw) (by rw [eo]; exact ho)
        rw [lastVal_take hi10 (by omega), hv0, hv1] at hn1
        have hn : n = 1 := casF_one hn1
        subst hn
        rw [lastVal_take hi0 (by omega)] at hn2
        refine ⟨(k, i - 1), hR, ?_⟩
        by_cases hz : (T2 k)[i - 1]!.val = 0
        · left
          refine ⟨hR, by rw [hev k _ hk]; exact hz, by rw [hev k _ hk]; simp only; rw [hn2, hz]; rfl, ?_⟩
          left; rw [hev k _ hk]; simp only; rw [o2, ho]
        · right; left
          refine ⟨hR, by rw [hev k _ hk]; exact hz, ?_⟩
          rw [hev k _ hk, hev k _ hk]; simp only; rw [hn2]; unfold casF; rw [if_neg hz]
      · have hv := hc.relW i1 h1 ⟨hat1, by rw [ek]; exact hkw, by rw [eo]; exact ho⟩
        have hw2 := hrel (by rw [eo]; exact ho)
        refine ⟨(k, i - 1), hR, Or.inr (Or.inr ⟨hR, ?_, ?_⟩)⟩
        · rw [hev k _ hk]; simp only; rw [← hw2, hv]
        · left; rw [hev k _ hk]; exact ho
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hwc, _⟩ := hx
      obtain ⟨hi0, kr, ie, ae, re, vne, veq⟩ := hwc hkw
      have hR := rmwAt hi0 kr ie re ae
      refine ⟨(k, i - 1), hR, Or.inr (Or.inl ⟨hR, by rw [hev k _ hk]; exact vne, ?_⟩)⟩
      rw [hev k _ hk, hev k _ hk]; exact veq
  · refine ⟨(List.range grid).flatMap (fun k => (List.range (T2 k).length).map (k, ·)), ?_⟩
    rintro ⟨k, i⟩ ⟨⟨⟨hk, hi⟩, _⟩, _⟩
    simp only at hk hi
    exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

end

section
variable {grid : Nat} {T1 T2 : Nat → List Event} {rr : Nat → Ren} {ff : Nat → Nat → Option Nat} {isL : Nat → Bool}

/-- Canonical dependencies give restricted program order between matched events. -/
theorem rpo_transfer (hb : Blocks grid T1 T2 rr ff isL) {k i j i1 j1 : Nat} (hk : k < grid) (hi : i < (T2 k).length)
    (hj : j < (T2 k).length) (hfi : ff k i = some i1) (hfj : ff k j = some j1) (hd : (T1 k)[i1]!.inst ∈ (T1 k)[j1]!.deps) :
    MM.Rpo (ExeOf grid T2) (k, i) (k, j) := by
  obtain ⟨_, ⟨_, hi1, _, _, _, _, _, _, hnf, _⟩, _⟩ := (hb.al k hk).1 i i1 hi hfi
  obtain ⟨_, ⟨_, _, _, _, hdep, _⟩, _⟩ := (hb.al k hk).1 j j1 hj hfj
  refine ⟨⟨hk, hi⟩, ⟨hk, hj⟩, by rw [ev_eq hk, ev_eq hk], ?_⟩
  rw [ev_eq hk, ev_eq hk]
  simp only
  rw [← hi1]
  exact hdep.2.1 _ hd hnf

/-- Canonical positions inside the aligned prefix are matched. -/
theorem matched_of_lt (hb : Blocks grid T1 T2 rr ff isL) {k j1 i i1 : Nat} (hk : k < grid) (hi : i < (T2 k).length)
    (hfi : ff k i = some i1) (hj : j1 ≤ i1) : ∃ j2 < (T2 k).length, ff k j2 = some j1 := by
  obtain ⟨N, _, hpre, hlt, _⟩ := hb.bd k hk
  have := hlt i i1 hi hfi
  rcases hpre j1 (by omega) with h | ⟨e, hx⟩
  · exact h
  · exact absurd hx (canon_noX (hb.canon k hk) _ _ _)

end

section
variable {grid : Nat} {T1 T2 : Nat → List Event} {rr : Nat → Ren} {ff : Nat → Nat → Option Nat} {isL : Nat → Bool}

theorem co_of_rpo {X : MM.Witness (Nat × Nat)} {init : Nat → Nat} (hc : MM.Consistent (ExeOf grid T2) X init) {a b : Nat × Nat}
    (ha : MM.IsW (ExeOf grid T2) a) (hb : MM.IsW (ExeOf grid T2) b) (hs : MM.SameLoc (ExeOf grid T2) a b)
    (h : MM.Rpo (ExeOf grid T2) a b) : X.co a b :=
  hc.2.2.2.1 a b ha hb hs (Relation.TransGen.single (Or.inl h))

/-- A release in a block run is matched with a canonical release. -/
theorem rel_matched (hb : Blocks grid T1 T2 rr ff isL) {k i : Nat} (hk : k < grid) (hi : i < (T2 k).length)
    (hw : (T2 k)[i]!.kind = .write) (hl : isL (T2 k)[i]!.addr = true) (hr : (T2 k)[i]!.ord = .release ∨ (T2 k)[i]!.ord = .acqRel) :
    ∃ i1, ff k i = some i1 ∧ i1 < (T1 k).length ∧ IsRelW (T1 k)[i1]! ∧ EvR (rr k) (T1 k)[i1]! (T2 k)[i]! := by
  have hat := (lock_atomic hb hk hi).1.mp hl
  have hord := ((lock_atomic hb hk hi).2 hat).2.2
  have hrel : (T2 k)[i]!.ord = .release := by
    rcases hr with h | h
    · exact h
    · rcases hord with h' | h' <;> rw [h'] at h <;> cases h
  rcases classify hb hk hi with ⟨i1, hf, h1, ev⟩ | ⟨_, j1, _, hx⟩
  · obtain ⟨_, _, ek, _, _, eo, _, er, _⟩ := id ev
    exact ⟨i1, hf, h1, ⟨by rw [er]; exact hat, by rw [ek]; exact hw, by rw [eo]; exact hrel⟩, ev⟩
  · obtain ⟨_, _, _, _, ho, _, _, _, eo, _⟩ := hx
    rw [ho, eo] at hrel; cases hrel

theorem take_lastVal' {T : List Event} {i : Nat} (h : i + 1 ≤ T.length) : lastVal (T.take (i + 1)) = T[i]!.val := by
  have := lastVal_take (T := T) (i := i + 1) (by omega) h
  simpa using this

/-- **A release in the execution of the block runs is matched to the acquire that owns it in the
canonical run.** -/
theorem owned_at (hb : Blocks grid T1 T2 rr ff isL) {X : MM.Witness (Nat × Nat)} {init : Nat → Nat}
    (hc : MM.Consistent (ExeOf grid T2) X init) {l : Nat} (hl : isL l = true) (h0 : init l = 0) {r : Nat × Nat} {k i i0 ja : Nat}
    (hrel : RelP (ExeOf grid T2) l r (k, i)) (hf0 : ff k i = some i0) (hown : Owns (T1 k) ja i0) :
    ∃ j2, 0 < j2 ∧ j2 < (T2 k).length ∧ ff k (j2 - 1) = some ja ∧ ff k j2 = some (ja + 1) ∧
      AcqP (ExeOf grid T2) l (k, j2 - 1) (k, j2) ∧ Matched (ExeOf grid T2) X l (k, j2) r (k, i) := by
  let G := ExeOf grid T2
  have hev : ∀ k i, k < grid → G.ev (k, i) = { (T2 k)[i]! with blk := k } := fun k i hk => ev_eq hk
  have base := lock_base hb l hl
  obtain ⟨⟨_, ⟨⟨hk, hi⟩, hkw⟩, _, _, _⟩, _, hwa⟩ := hrel.1
  have hwv := hrel.2.1
  have hwr := hrel.2.2
  simp only at hk hi
  simp only [MM.IsRelease] at hwr
  rw [hev k i hk] at hkw hwa hwv hwr
  simp only at hkw hwa hwv hwr
  obtain ⟨i1, hf, h1, hrw1, ev⟩ := rel_matched hb hk hi hkw (by rw [hwa]; exact hl) hwr
  have hcan := hb.canon k hk
  rw [hf] at hf0; simp only [Option.some.injEq] at hf0; subst hf0
  obtain ⟨hja, hacq, hadr, hdep, hoth⟩ := hown
  obtain ⟨hja1, pk, pi, pr, pa, po, pd⟩ := hcan.pairR ja (by omega) hacq
  have hne : ja + 1 ≠ i1 := by
    intro he; rw [he] at po; rw [hrw1.2.2, hacq.2.2] at po; cases po
  obtain ⟨j2, hj2, hfj⟩ := matched_of_lt hb hk hi hf (show ja + 1 ≤ i1 by omega)
  obtain ⟨_, evw, _, akw, wlw⟩ := (hb.al k hk).1 j2 (ja + 1) hj2 hfj
  have atw1 : (T1 k)[ja + 1]!.rmw.isSome = true := by rw [pr]; exact hacq.1
  have kw2 : (T2 k)[j2]!.kind = .write := by rw [← evw.2.2.1]; exact pk
  have atw2 : (T2 k)[j2]!.rmw.isSome = true := by rw [← evw.2.2.2.2.2.2.2.1]; exact atw1
  obtain ⟨j0, j10, hfr⟩ := (hb.adj k hk) j2 (ja + 1) hj2 hfj kw2 atw2
  simp only [Nat.add_sub_cancel] at hfr
  obtain ⟨_, evr, _, akr, _⟩ := (hb.al k hk).1 (j2 - 1) ja (by omega) hfr
  obtain ⟨⟨p1, p2, hp1, hp2, _, k2, _, i2e, _, r2, _, a2, _, o2, _, d2⟩, hval, _⟩ :=
    wlw (by rw [pk]) atw1
  rw [take_last j0 (by omega)] at hp2
  rw [take_last (by omega) (by omega)] at hp1
  simp only [Option.some.injEq, Nat.add_sub_cancel] at hp1 hp2
  subst hp1 hp2
  -- the acquire pair in the execution
  have hRA : RmwAt G l (k, j2 - 1) (k, j2) := by
    have hadw : (T2 k)[j2]!.addr = l := by
      rw [← evw.2.2.2.1, pa, hadr, ev.2.2.2.1, hwa]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp atw2
    refine ⟨⟨⟨⟨hk, by simp only; omega⟩, by rw [hev k _ hk]; exact k2⟩, ⟨⟨hk, hj2⟩, by rw [hev k _ hk]; exact kw2⟩,
      by rw [hev k _ hk, hev k _ hk], by rw [hev k _ hk, hev k _ hk]; exact i2e, t, ?_, ?_⟩, ?_, ?_⟩
    · rw [hev k _ hk]; simp only; rw [r2, ht]
    · rw [hev k _ hk]; exact ht
    · rw [hev k _ hk]; simp only; rw [a2, hadw]
    · rw [hev k _ hk]; exact hadw
  have ordw : (T2 k)[j2]!.ord = .acquire := by rw [← evw.2.2.2.2.2.1, po]; exact hacq.2.2
  obtain ⟨n, hn1, hn2⟩ := hval (by rw [po]; exact hacq.2.2)
  rw [take_lastVal' (by omega), hcan.acqR ja (by omega) hacq, (hcan.acqW (ja + 1) hja1 atw1 pk (by rw [po]; exact hacq.2.2)).1] at hn1
  have hn : n = 1 := casF_one hn1
  subst hn
  rw [lastVal_take j0 (by omega)] at hn2
  have hv01 := lock_vals hc base h0 (k, j2) (rmwAt_wat hRA)
  rw [hev k _ hk] at hv01
  simp only at hv01
  have hz : (T2 k)[j2 - 1]!.val = 0 := by
    apply Classical.byContradiction
    intro hz
    rw [hn2] at hv01
    unfold casF at hv01
    rw [if_neg hz] at hv01
    rcases hv01 with h | h
    · exact hz h
    · have hr0 := ((lock_atomic hb hk (show j2 - 1 < (T2 k).length by omega)).2 (by rw [r2]; exact atw2)).1
      exact akr k2 hr0 (by rw [o2, ordw]) h
  refine ⟨j2, j0, hj2, hfr, hfj, ⟨hRA, by rw [hev k _ hk]; exact hz, ?_, ?_⟩, hrel, by rw [hev k _ hk, hev k _ hk], ?_, ?_⟩
  · rw [hev k _ hk]; simp only; rw [hn2, hz]; rfl
  · left; rw [hev k _ hk]; simp only; rw [o2, ordw]
  · -- the release depends on the acquire
    have hrp := rpo_transfer hb hk hj2 hi hfj hf (by rw [pi]; exact hdep)
    have isw0 : MM.IsW G (k, i) := ⟨⟨hk, hi⟩, by rw [hev k _ hk]; exact hkw⟩
    exact co_of_rpo hc (rmwAt_wat hRA).1 isw0
      (by simp only [MM.SameLoc]; rw [(rmwAt_wat hRA).2, hev k _ hk]; exact hwa.symm) hrp
  · -- no other release of the block falls between
    rintro r' ⟨k', i'⟩ hrel' hblk hne' ⟨hc1, hc2⟩
    obtain ⟨⟨_, ⟨⟨hk', hi'⟩, hkw'⟩, _, _, _⟩, _, hwa'⟩ := hrel'.1
    simp only at hk' hi'
    have hwr' := hrel'.2.2
    simp only [MM.IsRelease] at hwr'
    rw [hev k' i' hk'] at hkw' hwa' hwr' hblk
    rw [hev k i hk] at hblk
    simp only at hkw' hwa' hblk hwr'
    subst k'
    obtain ⟨i1', hf', h1', hrw1', ev'⟩ := rel_matched hb hk hi' hkw' (by rw [hwa']; exact hl) hwr'
    have hii : i' ≠ i := fun h => hne' (by rw [h])
    have hi1 : i1' ≠ i1 := by
      intro he; subst he
      rcases Nat.lt_or_gt_of_ne hii with h | h
      · exact Nat.lt_irrefl _ ((hb.al k hk).2.1 i' i _ _ h hi hf' hf)
      · exact Nat.lt_irrefl _ ((hb.al k hk).2.1 i i' _ _ h hi' hf hf')
    have isw : MM.IsW G (k, i) := ⟨⟨hk, hi⟩, by rw [hev k _ hk]; exact hkw⟩
    have isw' : MM.IsW G (k, i') := ⟨⟨hk, hi'⟩, by rw [hev k _ hk]; exact hkw'⟩
    have sl : (G.ev (k, i')).addr = (G.ev (k, i)).addr := by rw [hev k _ hk, hev k _ hk]; simp only; rw [hwa', hwa]
    rcases hoth i1' h1' hrw1' (by rw [ev.2.2.2.1, ev'.2.2.2.1, hwa, hwa']) hi1 with hd | hd
    · have hrp := rpo_transfer hb hk hi' hj2 hf' hfj (by rw [pd]; exact hd)
      have := co_of_rpo hc isw' (rmwAt_wat hRA).1 (by simp only [MM.SameLoc]; rw [(rmwAt_wat hRA).2, sl, hev k _ hk]; exact hwa) hrp
      exact co_irrefl hc _ (co_trans hc hc1 this)
    · have hrp := rpo_transfer hb hk hi hi' hf hf' hd
      have := co_of_rpo hc isw isw' sl.symm hrp
      exact co_irrefl hc _ (co_trans hc hc2 this)

/-- **Every release in the execution of the block runs is matched to an acquire of its block.** -/
theorem lock_owned (hb : Blocks grid T1 T2 rr ff isL) {X : MM.Witness (Nat × Nat)} {init : Nat → Nat}
    (hc : MM.Consistent (ExeOf grid T2) X init) {l : Nat} (hl : isL l = true) (h0 : init l = 0) :
    ∀ r w, RelP (ExeOf grid T2) l r w → ∃ ra wa, AcqP (ExeOf grid T2) l ra wa ∧ Matched (ExeOf grid T2) X l wa r w := by
  rintro r ⟨k, i⟩ hrel
  obtain ⟨⟨_, ⟨⟨hk, hi⟩, hkw⟩, _, _, _⟩, _, hwa⟩ := hrel.1
  have hwr := hrel.2.2
  simp only at hk hi
  simp only [MM.IsRelease] at hwr
  rw [ev_eq hk] at hkw hwa hwr
  simp only at hkw hwa hwr
  obtain ⟨i1, hf, h1, hrw1, _⟩ := rel_matched hb hk hi hkw (by rw [hwa]; exact hl) hwr
  obtain ⟨ja, hown⟩ := (hb.canon k hk).owns i1 h1 hrw1
  obtain ⟨j2, _, _, _, _, ha, hm⟩ := owned_at hb hc hl h0 hrel hf hown
  exact ⟨_, _, ha, hm⟩

/-- **The lock protocol holds on every lock word** of a consistent execution of the block runs. -/
theorem lock_proto (hb : Blocks grid T1 T2 rr ff isL) {X : MM.Witness (Nat × Nat)} {init : Nat → Nat}
    (hc : MM.Consistent (ExeOf grid T2) X init) {l : Nat} (hl : isL l = true) (h0 : init l = 0) :
    LockProto (ExeOf grid T2) X l :=
  { lock_base hb l hl with owned := lock_owned hb hc hl h0 }

end

section
variable {grid : Nat} {T1 T2 : Nat → List Event} {rr : Nat → Ren} {ff : Nat → Nat → Option Nat} {isL : Nat → Bool}

/-- Events away from lock words are matched. -/
theorem nonlock_matched (hb : Blocks grid T1 T2 rr ff isL) {k i : Nat} (hk : k < grid) (hi : i < (T2 k).length)
    (hn : isL (T2 k)[i]!.addr = false) : ∃ i1, ff k i = some i1 ∧ i1 < (T1 k).length ∧ EvR (rr k) (T1 k)[i1]! (T2 k)[i]! := by
  rcases classify hb hk hi with h | ⟨_, j1, hj1, hx⟩
  · exact h
  · obtain ⟨_, _, _, _, _, _, hr, _, eo, _⟩ := hx
    have hat : (T2 k)[i]!.rmw.isSome = true := by rw [hr]; exact (hb.canon k hk).ordA j1 hj1 (by rw [eo]; decide)
    rw [(lock_atomic hb hk hi).1.mpr hat] at hn; cases hn

/-- Canonical positions below the divergence point are matched. -/
theorem matched_below (hb : Blocks grid T1 T2 rr ff isL) {k : Nat} (hk : k < grid) :
    ∃ N ≤ (T1 k).length, (∀ j1 < N, ∃ j2 < (T2 k).length, ff k j2 = some j1) ∧
      (∀ j2 i1, j2 < (T2 k).length → ff k j2 = some i1 → i1 < N) ∧
      (N < (T1 k).length → (T1 k)[N]!.kind = .read ∧ (T1 k)[N]!.ord = .acquire) := by
  obtain ⟨N, hN, hpre, hlt, hend⟩ := hb.bd k hk
  refine ⟨N, hN, fun j1 hj1 => ?_, hlt, hend⟩
  rcases hpre j1 hj1 with h | ⟨e, hx⟩
  · exact h
  · exact absurd hx (canon_noX (hb.canon k hk) _ _ _)

/-- A matched atomic write at a lock word and the read just before it form an atomic pair. -/
theorem pair_at (hb : Blocks grid T1 T2 rr ff isL) {k j j1 l : Nat} (hk : k < grid) (hj : j < (T2 k).length)
    (hf : ff k j = some j1) (hw : (T2 k)[j]!.kind = .write) (hat : (T2 k)[j]!.rmw.isSome = true) (ha : (T2 k)[j]!.addr = l) :
    0 < j ∧ ff k (j - 1) = some (j1 - 1) ∧ RmwAt (ExeOf grid T2) l (k, j - 1) (k, j) := by
  obtain ⟨_, ev, _, _, wl⟩ := (hb.al k hk).1 j j1 hj hf
  obtain ⟨j0, j10, hfr⟩ := (hb.adj k hk) j j1 hj hf hw hat
  obtain ⟨⟨p1, p2, _, hp2, _, k2, _, i2e, _, r2, _, a2, _⟩, _⟩ :=
    wl (by rw [ev.2.2.1]; exact hw) (by rw [ev.2.2.2.2.2.2.2.1]; exact hat)
  rw [take_last j0 (by omega)] at hp2
  simp only [Option.some.injEq] at hp2
  subst hp2
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hat
  refine ⟨j0, hfr, ⟨⟨⟨⟨hk, by simp only; omega⟩, by rw [ev_eq hk]; exact k2⟩, ⟨⟨hk, hj⟩, by rw [ev_eq hk]; exact hw⟩,
    by rw [ev_eq hk, ev_eq hk], by rw [ev_eq hk, ev_eq hk]; exact i2e, t, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [ev_eq hk]; simp only; rw [r2, ht]
  · rw [ev_eq hk]; exact ht
  · rw [ev_eq hk]; simp only; rw [a2, ha]
  · rw [ev_eq hk]; exact ha

/-- **A matched position inside a canonical critical section lies inside a critical section of the
execution**: after the acquire that owns it and before its release, both in restricted program order. -/
theorem sec_exec (hb : Blocks grid T1 T2 rr ff isL) {X : MM.Witness (Nat × Nat)} {init : Nat → Nat}
    (hc : MM.Consistent (ExeOf grid T2) X init) {l : Nat} (h0 : init l = 0) {k i p : Nat} (hk : k < grid)
    (hi : i < (T2 k).length) (hf : ff k i = some p) (hs : InSec (T1 k) p l) :
    isL l = true ∧ ∃ ja wa rl wl, AcqP (ExeOf grid T2) l ja wa ∧ Matched (ExeOf grid T2) X l wa rl wl ∧
      MM.Rpo (ExeOf grid T2) ja (k, i) ∧ MM.Rpo (ExeOf grid T2) (k, i) wl ∧ wa.1 = k := by
  obtain ⟨ja, wr, hwr, hrw, hwl, hown, hjp, hpw, hd1, hd2, hnoacq⟩ := hs
  have hcan := hb.canon k hk
  have hl : isL l = true := by rw [← hwl]; exact (hcan.atom wr hwr).mpr hrw.1
  obtain ⟨N, hN, hbel, hlt, hend⟩ := matched_below hb hk
  have hpN := hlt i p hi hf
  have hwN : wr < N := by
    apply Classical.byContradiction
    intro hc'
    have hNw : N < wr := by
      rcases Nat.lt_or_ge N wr with h | h
      · exact h
      · exfalso
        have hNe : N = wr := by omega
        obtain ⟨hk1, _⟩ := hend (by omega)
        rw [hNe, hrw.2.1] at hk1; cases hk1
    obtain ⟨hk1, ho1⟩ := hend (by omega)
    exact hnoacq N hpN hNw ⟨hcan.ordA N (by omega) (by rw [ho1]; decide), hk1, ho1⟩
  obtain ⟨iw, hiw, hfw⟩ := hbel wr hwN
  obtain ⟨_, evw, _, _, wlw⟩ := (hb.al k hk).1 iw wr hiw hfw
  have kw2 : (T2 k)[iw]!.kind = .write := by rw [← evw.2.2.1]; exact hrw.2.1
  have at2 : (T2 k)[iw]!.rmw.isSome = true := by rw [← evw.2.2.2.2.2.2.2.1]; exact hrw.1
  have ad2 : (T2 k)[iw]!.addr = l := by rw [← evw.2.2.2.1]; exact hwl
  obtain ⟨_, _, hRW⟩ := pair_at hb hk hiw hfw kw2 at2 ad2
  have ord2 : (T2 k)[iw]!.ord = .release := by rw [← evw.2.2.2.2.2.1]; exact hrw.2.2
  have hval : (T2 k)[iw]!.val = 0 := by
    rw [← (wlw hrw.2.1 hrw.1).2.2 hrw.2.2]; exact hcan.relW wr hwr hrw
  have hrel : RelP (ExeOf grid T2) l (k, iw - 1) (k, iw) :=
    ⟨hRW, by rw [ev_eq hk]; exact hval, Or.inl (by rw [ev_eq hk]; exact ord2)⟩
  obtain ⟨j2, _, _, hfa, _, ha, hm⟩ := owned_at hb hc hl h0 hrel hfw hown
  exact ⟨hl, _, _, _, _, ha, hm, rpo_transfer hb hk (by omega) hi hfa hf hd1, rpo_transfer hb hk hi hiw hf hfw hd2, rfl⟩


theorem pw_get {R : Event → Event → Prop} {T : List Event} (h : T.Pairwise R) {a b : Nat} (hab : a < b) (hb : b < T.length) :
    R T[a]! T[b]! := by
  rw [getElem!_pos T a (by omega), getElem!_pos T b hb]
  exact List.pairwise_iff_getElem.mp h a b (by omega) hb hab

/-- Same-block conflicts away from lock words are ordered by restricted program order. -/
theorem same_block (hb : Blocks grid T1 T2 rr ff isL) {k i i' : Nat} (hk : k < grid) (hi : i < (T2 k).length)
    (hi' : i' < (T2 k).length) (hne : i < i') (hn : isL (T2 k)[i]!.addr = false)
    (ha : (T2 k)[i]!.addr = (T2 k)[i']!.addr) (hw : (T2 k)[i]!.kind = .write ∨ (T2 k)[i']!.kind = .write) :
    MM.Rpo (ExeOf grid T2) (k, i) (k, i') ∨ MM.Rpo (ExeOf grid T2) (k, i') (k, i) := by
  obtain ⟨i1, hf, h1, ev⟩ := nonlock_matched hb hk hi hn
  obtain ⟨i1', hf', h1', ev'⟩ := nonlock_matched hb hk hi' (by rw [← ha]; exact hn)
  have hlt := (hb.al k hk).2.1 i i' i1 i1' hne hi' hf hf'
  have hcan := hb.canon k hk
  have hr := pw_get hcan.rf hlt h1'
  have hrw : RmwRW (T1 k)[i1]! (T1 k)[i1']! = false := by
    have : (T1 k)[i1]!.rmw.isSome = false := by
      cases h : (T1 k)[i1]!.rmw.isSome
      · rfl
      · have := (hcan.atom i1 h1).mpr h; rw [ev.2.2.2.1, hn] at this; cases this
    unfold RmwRW; rw [this]; simp
  have hcf : conflict (T1 k)[i1]! (T1 k)[i1']! = true := by
    simp only [conflict, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
    refine ⟨by rw [ev.2.2.2.1, ev'.2.2.2.1, ha], ?_⟩
    rcases hw with h | h
    · left; rw [ev.2.2.1, h]; rfl
    · right; rw [ev'.2.2.1, h]; rfl
  rcases hr hcf with h | h | h
  · left; refine rpo_transfer hb hk hi hi' hf hf' ?_
    simp only [hb, Sem.hb, rpo, waitsFor, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.2
  · right; refine rpo_transfer hb hk hi' hi hf' hf ?_
    simp only [Sem.hb, rpo, waitsFor, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.2
  · rw [hrw] at h; cases h

theorem hb_chain {G : MM.Exe (Nat × Nat)} {X : MM.Witness (Nat × Nat)} {a b c d : Nat × Nat} (h1 : MM.Rpo G a b) (h2 : MM.Sw G X b c)
    (h3 : MM.Rpo G c d) : MM.Hb G X a d :=
  Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single (Or.inl h1)) (Or.inr h2)) (Or.inl h3)

/-- **The execution of the block runs is race free.** -/
theorem race_free (hb : Blocks grid T1 T2 rr ff isL) {X : MM.Witness (Nat × Nat)} {init : Nat → Nat}
    (hc : MM.Consistent (ExeOf grid T2) X init) (h0 : ∀ l, isL l = true → init l = 0) : ¬ MM.Race (ExeOf grid T2) X := by
  rintro ⟨⟨k, i⟩, ⟨k', i'⟩, ⟨⟨hk, hi⟩, ⟨hk', hi'⟩, hne, hsl, hw⟩, hn1, hn2, hns⟩
  simp only at hk hi hk' hi'
  simp only [MM.SameLoc, ev_eq hk, ev_eq hk'] at hsl
  simp only [MM.IsW, ev_eq hk, ev_eq hk'] at hw
  by_cases hl : isL (T2 k)[i]!.addr = true
  · -- lock words: both accesses are strong atomics
    exact hns ((lock_base hb _ hl).strong (k, i) (k', i') ⟨⟨hk, hi⟩, by rw [ev_eq hk]⟩ ⟨⟨hk', hi'⟩, by rw [ev_eq hk']; exact hsl.symm⟩ hne)
  have hl : isL (T2 k)[i]!.addr = false := by simpa using hl
  have hw' : (T2 k)[i]!.kind = .write ∨ (T2 k')[i']!.kind = .write := by
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  by_cases hkk : k = k'
  · subst hkk
    have hii : i ≠ i' := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hii with h | h
    · rcases same_block hb hk hi hi' h hl hsl hw' with r | r
      · exact hn1 (Relation.TransGen.single (Or.inl r))
      · exact hn2 (Relation.TransGen.single (Or.inl r))
    · rcases same_block hb hk hi' hi h (by rw [← hsl]; exact hl) hsl.symm hw'.symm with r | r
      · exact hn2 (Relation.TransGen.single (Or.inl r))
      · exact hn1 (Relation.TransGen.single (Or.inl r))
  · -- different blocks: both in critical sections of one lock
    obtain ⟨p, hf, hp, ev⟩ := nonlock_matched hb hk hi hl
    obtain ⟨q, hf', hq, ev'⟩ := nonlock_matched hb hk' hi' (by rw [← hsl]; exact hl)
    obtain ⟨l, hs1, hs2⟩ := hb.cross k hk k' hk' hkk p q hp hq (by rw [ev.2.2.2.1, ev'.2.2.2.1, hsl])
      (by rcases hw' with h | h
          · left; rw [ev.2.2.1, h]
          · right; rw [ev'.2.2.1, h]) (by rw [ev.2.2.2.1]; exact hl)
    have hlk : isL l = true := (sec_exec hb hc (h0 l (by
      obtain ⟨_, wr, hwr, hrw, hwl, _⟩ := hs1; rw [← hwl]; exact ((hb.canon k hk).atom wr hwr).mpr hrw.1)) hk hi hf hs1).1
    obtain ⟨_, ja, wa, rl, wl, ha, hm, r1, r2, hwk⟩ := sec_exec hb hc (h0 l hlk) hk hi hf hs1
    obtain ⟨_, ja', wa', rl', wl', ha', hm', r1', r2', hwk'⟩ := sec_exec hb hc (h0 l hlk) hk' hi' hf' hs2
    rcases sections_ordered hc (lock_proto hb hc hlk (h0 l hlk)) ha hm ha' hm' (fun h => hkk (by rw [← hwk, ← hwk', h])) with s | s
    · exact hn1 (hb_chain r2 s r1')
    · exact hn2 (hb_chain r2' s r1)

end

/-! ### Definedness -/

theorem execOf_nil (L : Launch) (runs : Nat → Except Fail (SCtrl × List Val) × HS) (H : Nat → List Event)
    (hH : ∀ k < L.grid, H k = []) : execOf L runs H = ExeOf L.grid (fun k => (runs k).2.trace.toList) := by
  unfold execOf ExeOf
  congr 1
  · funext ki
    by_cases hk : ki.1 < L.grid
    · simp only [hk, if_true, hH _ hk, List.append_nil]
      have e : ∀ (l : List Event) (i : Nat), l.getD i default = l[i]! := fun l i => by
        rw [getElem!_def, List.getD_eq_getElem?_getD]; cases l[i]? <;> rfl
      rw [e]
    · simp only [hk, if_false]
  · funext ki
    apply propext
    constructor
    · rintro ⟨hk, hi⟩; exact ⟨hk, by rw [hH _ hk, List.append_nil] at hi; exact hi⟩
    · rintro ⟨hk, hi⟩; exact ⟨hk, by rw [hH _ hk, List.append_nil]; exact hi⟩

/-- **Contended locks are defined in the full model.** A kernel accepted by the renaming check whose
canonical runs satisfy the lock facts, with lock words initially 0, is defined: in every legal
execution each block completes or diverges, and the execution is race free. -/
theorem lock_defined2 (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L0 L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (outs : List Bool × List Bool) (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs)
    (hs : allocShapes L0 = allocShapes L) (ha : L0.args = L.args) (hg : L0.grid = L.grid)
    (isL : Nat → Bool) (hf0 : LockFacts fm K L0 isL) (h0 : ∀ l, isL l = true → L.init l = 0) : DefinedF fm P L := by
  refine ⟨K, hK, fun os H hH hleg => ?_⟩
  have hf : LockFacts fm K L0 isL := hf0
  have hgk : ∀ k, k < L.grid → k < L0.grid := fun k hk => by rw [hg]; exact hk
  have hrel : ∀ k < L.grid, BlockRel (Disj.canonRun fm K L0 k LockSafe.b0) (blockRun fm K L k (os k)) := by
    intro k hk
    obtain ⟨c, vs, hc, _⟩ := hf.ok k (hgk k hk)
    exact block_rel2 fm hm K L0 L k outs ht _ _ hs ha hg hc
  have hnub : ∀ k < L.grid, ¬ BlockUB (blockRun fm K L k (os k)) := by
    intro k hk ⟨hno, hnd⟩
    rcases hrel k hk with ⟨_, hd, _⟩ | ⟨_, c, vs1, vs2, h1, h2, _⟩
    · exact hnd hd
    · obtain ⟨c', vs', hc', hcc⟩ := hf.ok k (hgk k hk)
      rw [h1] at hc'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc'
      exact hno ⟨c, vs2, h2, hc'.1 ▸ hcc⟩
  refine ⟨hnub, ?_⟩
  have hH0 : ∀ k < L.grid, H k = [] := fun k hk => (hH k).1 (hnub k hk)
  rw [execOf_nil L _ H hH0]
  rintro ⟨X, hc, hrace⟩
  let T1 := fun k => (Disj.canonRun fm K L0 k LockSafe.b0).2.trace.toList
  let T2 := fun k => (blockRun fm K L k (os k)).2.trace.toList
  have hal : ∀ k, ∃ r f, k < L.grid → AlignF r (T1 k) (T2 k) f ∧ Adj (T2 k) f ∧ Bound r (T1 k) (T2 k) f := by
    intro k
    by_cases hk : k < L.grid
    · obtain ⟨r, f, h⟩ := block_align (hrel k hk)
      exact ⟨r, f, fun _ => h⟩
    · exact ⟨⟨id, fun _ => False, fun _ => False, 0, 0⟩, fun _ => none, fun h => absurd h hk⟩
  let rr := fun k => (hal k).choose
  let ff := fun k => (hal k).choose_spec.choose
  have hsa : ∀ k, k < L.grid → AlignF (rr k) (T1 k) (T2 k) (ff k) ∧ Adj (T2 k) (ff k) ∧ Bound (rr k) (T1 k) (T2 k) (ff k) :=
    fun k => (hal k).choose_spec.choose_spec
  have hb : Blocks L.grid T1 T2 rr ff isL :=
    ⟨fun k hk => hf.canon k (hgk k hk), fun k hk => (hsa k hk).1, fun k hk => (hsa k hk).2.1, fun k hk => (hsa k hk).2.2,
      fun j hj k hk => hf.cross j (hgk j hj) k (hgk k hk)⟩
  exact race_free hb hc h0 hrace

theorem lock_defined (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (outs : List Bool × List Bool) (ht : tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none) = some outs)
    (isL : Nat → Bool) (hf : LockFacts fm K L isL) (h0 : ∀ l, isL l = true → L.init l = 0) : DefinedF fm P L :=
  lock_defined2 fm hm P L L K hK outs ht rfl rfl rfl isL hf h0

end TIV.Meta.LD
