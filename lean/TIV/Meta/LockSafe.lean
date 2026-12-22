/-
Full-model safety of kernels with locks, for every launch a contract admits (step 6).

On one launch, `Disj.disjoint_defined` gives `DefinedF` from the block-disjoint hypotheses
(`DisjointOK`). With the extended taint check (`DIA.tchkA`), those hypotheses transfer from a
reference launch to every launch with the same shapes, arguments and grid whose clean memory (the
lock words, of element type `E`) has the same initial contents (`disjointOK_transfer`). The check
`lockSafeB` runs the canonical block runs on the zero-contents launch of each admitted argument list;
`lock_safe` then gives `DefinedF` for every admitted launch whose lock words start at zero.
-/
import TIV.Meta.DataIndepA
import TIV.Meta.Disjoint
import TIV.Meta.Safe

namespace TIV.Meta.LockSafe

open TIV TIV.Sem TIV.Meta TIV.Meta.DIA TIV.Meta.Disj

variable {E : ElemTy}

theorem relMA_setBlk {o1 o2 : Oracle} {R : α → β → Prop} {b : Nat} {k1 : Eff α} {k2 : Eff β} (h : RelMA E o1 o2 R k1 k2) :
    RelMA E o1 o2 R (.setBlk b k1) (.setBlk b k2) := by
  intro s1 s2 hs a1 s1' h1 hside
  simp only [handle] at h1 ⊢
  exact h { s1 with blk := b } { s2 with blk := b }
    ⟨⟨hs.h.allocs, rfl, hs.h.cur, hs.h.next, hs.h.nunspec, hs.h.nreduce, hs.h.tr, hs.h.attr⟩, hs.g1, hs.g2, hs.attr, hs.lk⟩
    a1 s1' h1 hside

theorem er_refl (ν : AEnv) : ER (fun _ => false) ν ν := fun _ => by simp [VR]

theorem blockTree_relA {o1 o2 : Oracle} (h1r : o1.read = none) (h2r : o2.read = none) (fm : FloatModel) (hm : MmaSize fm)
    (K : Kernel) (L L' : Launch) (k : Nat) (outs : List Bool)
    (ht : tchkA K.body (fun _ => false) = some outs) (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args)
    (hg : L.grid = L'.grid) : RelMA E o1 o2 (OR outs) (blockTree fm K L k) (blockTree fm K L' k) := by
  unfold blockTree
  rw [paramVals_contents K hs ha, ← hg]
  exact relMA_bind (R := (· = ·)) (relMA_setBlk (relMA_pure rfl)) fun _ _ _ =>
    exec_relA h1r h2r fm hm _ K.body _ outs ht _ _ (er_refl _)

/-- The default choices: the canonical oracle's. -/
def b0 : BlockOracle := { ans := fun _ => 0 }

theorem raceFreeA_strip {tr1 tr2 : List Event} (h : tr1.map strip = tr2.map strip) (hr : RaceFreeA tr1) :
    RaceFreeA tr2 := by
  have e1 : ∀ a b : Event, conflict (strip a) (strip b) = conflict a b := by intro a b; rfl
  have e2 : ∀ a b : Event, hb (strip a) (strip b) = hb a b := by intro a b; rfl
  have e3 : ∀ a b : Event, RmwRW (strip a) (strip b) = RmwRW a b := by intro a b; rfl
  have h1 : RaceFreeA (tr1.map strip) := by
    unfold RaceFreeA at *; rw [List.pairwise_map]
    exact hr.imp fun h' hc => by rw [e2, e2, e3]; exact h' (by rw [← e1]; exact hc)
  rw [h] at h1
  unfold RaceFreeA at *; rw [List.pairwise_map] at h1
  exact h1.imp fun h' hc => by have := h' (by rw [e1]; exact hc); rwa [e2, e2, e3] at this

theorem sa_init (L L' : Launch) (hs : allocShapes L = allocShapes L')
    (hclean : ∀ a, Clean E (layout L.allocs) a → L.init a = L'.init a) : SA E L.initState L'.initState :=
  ⟨⟨layout_shape_eq hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, good_initial _, good_initial _, rfl,
    fun a ha => by simp only [Launch.initState, Array.toList_empty, seqValue, List.filter_nil, List.getLast?_nil]; exact hclean a ha⟩

/-- The checked hypotheses, on the default choices only. -/
structure DisjointOK0 (fm : FloatModel) (K : Kernel) (L : Launch) : Prop where
  ok : ∀ k < L.grid, BlockOk (canonRun fm K L k b0)
  rf : ∀ k < L.grid, RaceFreeA (canonRun fm K L k b0).2.trace.toList
  dis : ∀ j < L.grid, ∀ k < L.grid, j ≠ k → ∀ a ∈ (canonRun fm K L j b0).2.trace.toList,
    ∀ b ∈ (canonRun fm K L k b0).2.trace.toList, a.addr = b.addr → a.kind = .read ∧ b.kind = .read

/-- **Transfer of the block-disjoint hypotheses** from the default choices on one launch to every
choice on every launch with other data but the same clean (lock) contents. -/
theorem disjointOK_transfer (fm : FloatModel) (hm : MmaSize fm) (K : Kernel) (L L' : Launch) (outs : List Bool)
    (h : DisjointOK0 fm K L) (ht : tchkA K.body (fun _ => false) = some outs)
    (hside : ∀ k < L.grid, Side E L.initState (canonRun fm K L k b0).2)
    (hs : allocShapes L = allocShapes L') (ha : L.args = L'.args) (hg : L.grid = L'.grid)
    (hclean : ∀ a, Clean E (layout L.allocs) a → L.init a = L'.init a) : DisjointOK fm K L' := by
  have rel : ∀ k < L.grid, ∀ b : BlockOracle, ∃ r1 r2, canonRun fm K L k b0 = (.ok r1, (canonRun fm K L k b0).2) ∧
      canonRun fm K L' k b = (.ok r2, (canonRun fm K L' k b).2) ∧ OR outs r1 r2 ∧
      SA E (canonRun fm K L k b0).2 (canonRun fm K L' k b).2 := by
    intro k hk b
    obtain ⟨c, vs, hr, -⟩ := h.ok k hk
    have h1 : handle b0.toOracle.canon (blockTree fm K L k) L.initState = (.ok (c, vs), (canonRun fm K L k b0).2) := by
      show canonRun fm K L k b0 = _; rw [← hr]
    obtain ⟨r2, s2', h2, hor, hsa⟩ := blockTree_relA (o1 := b0.toOracle.canon) (o2 := b.toOracle.canon) rfl rfl fm hm K L L' k outs ht hs ha hg
      L.initState L'.initState (sa_init L L' hs hclean) _ _ h1 (hside k hk)
    have h2' : canonRun fm K L' k b = (.ok r2, s2') := h2
    refine ⟨(c, vs), r2, by rw [← hr], by rw [h2'], hor, by rw [h2']; exact hsa⟩
  have hgk : ∀ k, k < L'.grid → k < L.grid := fun k hk => by rw [hg]; exact hk
  have corr : ∀ k (hk : k < L.grid) (b : BlockOracle), ∀ x ∈ (canonRun fm K L' k b).2.trace.toList,
      ∃ y ∈ (canonRun fm K L k b0).2.trace.toList, y.addr = x.addr ∧ y.kind = x.kind := by
    intro k hk b x hx
    obtain ⟨_, _, _, _, _, hsa⟩ := rel k hk b
    have : strip x ∈ (canonRun fm K L k b0).2.trace.toList.map strip := by rw [hsa.h.tr]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp this
    exact ⟨y, hy, by have := congrArg Event.addr hyx; simpa [strip] using this,
      by have := congrArg Event.kind hyx; simpa [strip] using this⟩
  refine ⟨fun k hk b => ?_, fun k hk b => ?_, fun j hj k hk hjk bj bk a ha b hb hab => ?_⟩
  · obtain ⟨r1, r2, e1, e2, hor, _⟩ := rel k (hgk k hk) b
    obtain ⟨c, vs, hr, hc⟩ := h.ok k (hgk k hk)
    rw [e1] at hr; simp only [Except.ok.injEq] at hr; subst hr
    refine ⟨c, r2.2, by rw [e2]; exact congrArg Except.ok (Prod.ext hor.1.symm rfl), hc⟩
  · obtain ⟨_, _, _, _, _, hsa⟩ := rel k (hgk k hk) b
    exact raceFreeA_strip hsa.h.tr (h.rf k (hgk k hk))
  · obtain ⟨a', ha', haa, hka⟩ := corr j (hgk j hj) bj a ha
    obtain ⟨b', hb', hbb, hkb⟩ := corr k (hgk k hk) bk b hb
    have := h.dis j (hgk j hj) k (hgk k hk) hjk a' ha' b' hb' (by rw [haa, hbb, hab])
    rw [hka, hkb] at this; exact this

/-! ### The executable check -/

def cleanB (E : ElemTy) (allocs : Array Alloc) (a : Nat) : Bool := (access allocs a E false).isNone

def sideEvB (E : ElemTy) (allocs : Array Alloc) (e : Event) : Bool :=
  (!(decide (e.kind = .write) && cleanB E allocs e.addr) || e.rmw.isSome) && (e.rmw.isNone || cleanB E allocs e.addr)

theorem clean_of_cleanB {allocs : Array Alloc} {a : Nat} (h : cleanB E allocs a = true) : Clean E allocs a := by
  simpa [cleanB, Clean, Option.isNone_iff_eq_none] using h

theorem cleanB_of_clean {allocs : Array Alloc} {a : Nat} (h : Clean E allocs a) : cleanB E allocs a = true := by
  simpa [cleanB, Clean, Option.isNone_iff_eq_none] using h

theorem sideEv_of_sideEvB {allocs : Array Alloc} {e : Event} (h : sideEvB E allocs e = true) : SideEv E allocs e := by
  simp only [sideEvB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hk hc hn => ?_, fun hn => ?_⟩
  · rcases h1 with (h1 | h1) | h1
    · exact h1 hk
    · rw [cleanB_of_clean hc] at h1; cases h1
    · rw [hn] at h1; cases h1
  · rcases h2 with h2 | h2
    · cases hr : e.rmw with
      | none => exact absurd hr hn
      | some _ => rw [hr] at h2; cases h2
    · exact clean_of_cleanB h2

def blockOkB (r : Except Fail (SCtrl × List Val) × HS) : Bool :=
  match r with
  | (.ok (c, _), _) => decide (c = .ret) || decide (c = .next)
  | _ => false

theorem blockOk_of_blockOkB {r : Except Fail (SCtrl × List Val) × HS} (h : blockOkB r = true) : BlockOk r := by
  obtain ⟨r1, s⟩ := r
  cases r1 with
  | error _ => simp [blockOkB] at h
  | ok cv =>
    obtain ⟨c, vs⟩ := cv
    simp only [blockOkB, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨c, vs, rfl, h⟩

/-! #### Cross-block conflicts, by one sorted pass -/

/-- Events tagged with their tile block conflict only within one block, or as two reads. -/
def crossOK (x y : Event × Nat) : Bool := x.2 == y.2 || (x.1.kind == .read && y.1.kind == .read)

def runCheckC : List (Event × Nat) → Bool
  | [] => true
  | a :: rest => (rest.takeWhile (fun b => b.1.addr == a.1.addr)).all (fun b => crossOK a b || a.1.addr != b.1.addr) &&
      runCheckC rest

/-- The relation the pass establishes (symmetric). -/
def CrossRel (x y : Event × Nat) : Prop := x.1.addr = y.1.addr → crossOK x y = true

theorem crossRel_symm {x y : Event × Nat} (h : CrossRel x y) : CrossRel y x := by
  intro ha
  have := h ha.symm
  simp only [crossOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this ⊢
  rcases this with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨h.2, h.1⟩

theorem runCheckC_sound : ∀ (l : List (Event × Nat)), l.Pairwise (fun x y => addrLeI x y = true) →
    runCheckC l = true → l.Pairwise CrossRel
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hs, h => by
    simp only [runCheckC, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hrun, hrest⟩ := h
    refine List.pairwise_cons.mpr ⟨?_, runCheckC_sound rest (List.pairwise_cons.mp hs).2 hrest⟩
    intro b hb ha
    have := hrun b (mem_takeWhile_of_sortedI a rest hs b hb ha.symm)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · exact h
    · exact absurd ha h

def crossB (l : List (Event × Nat)) : Bool := runCheckC (l.mergeSort addrLeI)

theorem crossB_sound (l : List (Event × Nat)) (h : crossB l = true) : l.Pairwise CrossRel := by
  have hs : (l.mergeSort addrLeI).Pairwise (fun x y => addrLeI x y = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [addrLeI, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [addrLeI, Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact ((List.mergeSort_perm l addrLeI).pairwise_iff (fun h => crossRel_symm h)).mp (runCheckC_sound _ hs h)

theorem pairwise_of_mem {R : α → α → Prop} (hsym : ∀ {x y}, R x y → R y x) {l : List α} (h : l.Pairwise R)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hij : i ≠ j := fun h' => hne (by subst h'; rfl)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h i j hi hj hlt
  · exact hsym (List.pairwise_iff_getElem.mp h j i hj hi hlt)

/-- The block-disjoint hypotheses and the side condition, decided on one launch: each block's
canonical run is computed once; cross-block conflicts by one sorted pass. -/
def disjB (fm : FloatModel) (K : Kernel) (L : Launch) (E : ElemTy) : Bool :=
  let runs := (List.range L.grid).map fun k => (k, canonRun fm K L k b0)
  runs.all (fun (_, r) => blockOkB r && raceFreeFastA r.2.trace.toList && r.2.trace.toList.all (sideEvB E r.2.allocs)) &&
    crossB (runs.flatMap fun (k, r) => r.2.trace.toList.map (·, k))

theorem disjB_sound (fm : FloatModel) (K : Kernel) (L : Launch) (h : disjB fm K L E = true) :
    DisjointOK0 fm K L ∧ ∀ k < L.grid, Side E L.initState (canonRun fm K L k b0).2 := by
  simp only [disjB, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ k < L.grid, blockOkB (canonRun fm K L k b0) = true ∧ raceFreeFastA (canonRun fm K L k b0).2.trace.toList = true ∧
      (canonRun fm K L k b0).2.trace.toList.all (sideEvB E (canonRun fm K L k b0).2.allocs) = true := by
    intro k hk
    have := h1 (k, canonRun fm K L k b0) ⟨k, hk, rfl⟩
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1, this.1.2, List.all_eq_true.mpr this.2⟩
  have hcross := crossB_sound _ h2
  have hal : ∀ k, (canonRun fm K L k b0).2.allocs = L.initState.allocs := fun k => handle_allocs _ _ _
  refine ⟨⟨fun k hk => blockOk_of_blockOkB (h1' k hk).1, fun k hk => raceFreeFastA_sound _ (h1' k hk).2.1,
    fun j hj k hk hjk a ha b hb hab => ?_⟩, fun k hk => ?_⟩
  · have mem : ∀ k (hk : k < L.grid) e, e ∈ (canonRun fm K L k b0).2.trace.toList →
        (e, k) ∈ ((List.range L.grid).map fun k => (k, canonRun fm K L k b0)).flatMap
          (fun (k, r) => r.2.trace.toList.map (·, k)) := by
      intro k hk e he
      exact List.mem_flatMap.mpr ⟨(k, canonRun fm K L k b0), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩,
        List.mem_map.mpr ⟨e, he, rfl⟩⟩
    have := pairwise_of_mem (fun h => crossRel_symm h) hcross (mem j hj a ha) (mem k hk b hb)
      (fun h' => hjk (congrArg Prod.snd h')) hab
    simp only [crossOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
    rcases this with h | h
    · exact absurd h hjk
    · exact ⟨by simpa using h.1, by simpa using h.2⟩
  · refine ⟨(canonRun fm K L k b0).2.trace.toList, by rw [init_trace]; rfl, fun e he => ?_⟩
    have := List.all_eq_true.mp (h1' k hk).2.2 e he
    rw [hal] at this
    exact sideEv_of_sideEvB this

/-- Decidable full-model safety for kernels whose cross-block communication is through lock words of
element type `E` that start at zero: every admitted argument list is checked on its zero launch. -/
def lockSafeB (c : Contract.Contract) (P : Op) (E : ElemTy) : Bool :=
  match elabKernel P with
  | none => false
  | some K =>
    boundedC c && (tchkA K.body (fun _ => false)).isSome && c.allocs.all (·.init.isNone) &&
      (argCands c).all fun args => !(c.admitsLaunch (zeroLaunch c args)) || disjB execModel K (zeroLaunch c args) E

theorem layout_zero : ∀ (as : List (ElemTy × List Nat × Bool)), (∀ x ∈ as, ∀ v ∈ x.2.1, v = 0) →
    ∀ al ∈ (layout as).toList, ∀ v ∈ al.data.toList, v = 0 := by
  intro as h
  unfold layout
  suffices hh : ∀ (acc : Array Alloc × Nat), (∀ al ∈ acc.1.toList, ∀ v ∈ al.data.toList, v = 0) →
      ∀ al ∈ (as.foldl (fun (acc : Array Alloc × Nat) (x : ElemTy × List Nat × Bool) =>
        (acc.1.push { base := acc.2, elem := x.1, data := x.2.1.toArray, writable := x.2.2 },
          (acc.2 + max (x.1.size * x.2.1.length) 1 + 256 + 255) / 256 * 256)) acc).1.toList, ∀ v ∈ al.data.toList, v = 0 by
    exact hh _ (by simp)
  induction as with
  | nil => intro acc ha; exact ha
  | cons x xs ih =>
    intro acc ha
    simp only [List.foldl]
    refine ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ fun al hal v hv => ?_
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hal
    rcases hal with hal | hal
    · exact ha al hal v hv
    · subst hal; exact h x (by simp) v (by simpa using hv)

theorem zeroLaunch_init (c : Contract.Contract) (hc : c.allocs.all (·.init.isNone) = true) (args : List LArg) (a : Nat) :
    (zeroLaunch c args).init a = 0 := by
  have hz := layout_zero (zeroLaunch c args).allocs (fun x hx v hv => by
    simp only [zeroLaunch, List.mem_map] at hx
    obtain ⟨al, hal, rfl⟩ := hx
    have hn := List.all_eq_true.mp hc al hal
    simp only [Option.isNone_iff_eq_none] at hn
    simp only [initOf, hn] at hv
    simp at hv; exact hv.2)
  unfold Launch.init initAt
  split
  · rename_i al hf
    have hal := Array.mem_of_find?_eq_some hf
    rw [getElem!_def]
    split
    · rename_i v hv
      exact hz al (Array.mem_toList_iff.mpr hal) v (by
        have := Array.mem_of_getElem? hv; exact Array.mem_toList_iff.mpr this)
    · rfl
  · rfl

/-- **Full-model safety from the check**: every launch the contract admits whose lock words (the
clean addresses of element type `E`) start at zero is defined in the full memory model. -/
theorem lock_safe (c : Contract.Contract) (P : Op) (E : ElemTy) (h : lockSafeB c P E = true) :
    ∀ L, c.admitsLaunch L = true → (∀ a, Clean E (layout L.allocs) a → L.init a = 0) → DefinedF execModel P L := by
  intro L hL hz
  unfold lockSafeB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true] at h
    obtain ⟨⟨⟨hb, outs, ht⟩, hni⟩, hall⟩ := h
    have hsh : allocShapes (zeroLaunch c L.args) = allocShapes L := by
      rw [zeroLaunch_shapes, admits_shapes hL]
    have hg : (zeroLaunch c L.args).grid = L.grid := by
      have h0 := hL
      simp only [Contract.Contract.admitsLaunch, Contract.Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
      obtain ⟨⟨⟨⟨⟨⟨⟨hg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h0
      simp [zeroLaunch, hg]
    have hadm : c.admitsLaunch (zeroLaunch c L.args) = true := admitsLaunch_zero hL
    have hc := hall L.args (admits_mem hb hL)
    rw [hadm] at hc
    simp only [Bool.not_true, Bool.false_or] at hc
    obtain ⟨hd, hside⟩ := disjB_sound (E := E) execModel K _ hc
    have hd' := disjointOK_transfer execModel execModel_mmaSize K (zeroLaunch c L.args) L outs hd ht hside hsh rfl hg
      (fun a ha => by
        rw [zeroLaunch_init c (List.all_eq_true.mpr hni)]
        have ha' : Clean E (layout L.allocs) a := by
          unfold Clean at ha ⊢; rw [← access_congr (layout_shape_eq hsh)]; exact ha
        exact (hz a ha').symm)
    exact disjoint_defined execModel K L P hK hd'

end TIV.Meta.LockSafe
