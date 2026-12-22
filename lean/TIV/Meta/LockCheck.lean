/-
The executable check for contended spinlocks (step 5).

`lockFactsB` decides the lock facts (`LockFacts`) on the canonical runs of one launch: per block, the
lock-word atomics, their values, the acquire that owns each release, the critical sections and race
freedom up to atomic lanes; across blocks, one sorted pass checks that conflicts away from lock words
lie in critical sections of one lock word. `lockSafeR` runs it on the zero launch of every admitted
argument list, and `lock_safe_contended` turns that into full-model definedness of every admitted
launch whose lock words start at zero, through `lock_defined2`.
-/
import TIV.Meta.LockDefined

open TIV TIV.Sem TIV.Meta TIV.Meta.Ren TIV.Meta.Lock
namespace TIV.Meta.LD

/-! ### The executable check on canonical traces -/

def isAcqRB (e : Event) : Bool := e.rmw.isSome && decide (e.kind = .read) && decide (e.ord = .acquire)
def isRelWB (e : Event) : Bool := e.rmw.isSome && decide (e.kind = .write) && decide (e.ord = .release)

theorem isAcqR_of {e : Event} (h : isAcqRB e = true) : IsAcqR e := by
  simp only [isAcqRB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
theorem isAcqRB_of {e : Event} (h : IsAcqR e) : isAcqRB e = true := by
  simp only [isAcqRB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
theorem isRelW_of {e : Event} (h : isRelWB e = true) : IsRelW e := by
  simp only [isRelWB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
theorem isRelWB_of {e : Event} (h : IsRelW e) : isRelWB e = true := by
  simp only [isRelWB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

section
variable (A : Array Event)

def ownsB (ja i : Nat) : Bool :=
  decide (ja < i) && isAcqRB A[ja]! && A[ja]!.addr == A[i]!.addr && A[i]!.deps.contains A[ja]!.inst &&
    (List.range A.size).all fun i' => !isRelWB A[i']! || A[i']!.addr != A[i]!.addr || i' == i ||
      A[ja]!.deps.contains A[i']!.inst || A[i']!.deps.contains A[i]!.inst

def noAcqB (ja wr : Nat) : Bool := (List.range' (ja + 1) (wr - (ja + 1))).all fun q => !isAcqRB A[q]!

/-- The critical sections: each release with the first acquire that owns it and has no acquire
between. -/
def secsB : List (Nat × Nat) :=
  (List.range A.size).filterMap fun wr =>
    if isRelWB A[wr]! then ((List.range wr).find? fun ja => ownsB A ja wr && noAcqB A ja wr).map (·, wr) else none

def inSecB (p : Nat) (s : Nat × Nat) : Bool :=
  decide (s.1 < p) && decide (p < s.2) && A[p]!.deps.contains A[s.1]!.inst && A[s.2]!.deps.contains A[p]!.inst

/-- The lock word of the critical section `p` is in, if one is found. -/
def secOfB (p : Nat) : Option Nat := ((secsB A).find? (inSecB A p)).map fun s => A[s.2]!.addr

def canonB (isL : Nat → Bool) : Bool :=
  A.all (fun e => isL e.addr == e.rmw.isSome) &&
  A.all (fun e => !e.rmw.isSome || (e.rmw == some 0 && decide (e.scope = some .device) && (decide (e.ord = .acquire) || decide (e.ord = .release)))) &&
  A.all (fun e => decide (e.ord = .weak) || e.rmw.isSome) &&
  A.all (fun e => !isAcqRB e || e.val == 0) &&
  A.all (fun e => !isRelWB e || e.val == 0) &&
  (List.range A.size).all (fun i => !A[i]!.rmw.isSome || !decide (A[i]!.kind = .write) || !decide (A[i]!.ord = .acquire) ||
    (A[i]!.val == 1 && decide (0 < i) && A[i - 1]!.val == 0)) &&
  (List.range A.size).all (fun i => !isAcqRB A[i]! || (decide (i + 1 < A.size) && decide (A[i + 1]!.kind = .write) &&
    A[i + 1]!.inst == A[i]!.inst && A[i + 1]!.rmw == A[i]!.rmw && A[i + 1]!.addr == A[i]!.addr &&
    decide (A[i + 1]!.ord = A[i]!.ord) && A[i + 1]!.deps == A[i]!.deps)) &&
  (List.range A.size).all (fun i => !isRelWB A[i]! || (List.range i).any fun ja => ownsB A ja i) &&
  raceFreeFastA A.toList

end

theorem arr_get (T : List Event) (i : Nat) : T.toArray[i]! = T[i]! := by
  simp [getElem!_def]

theorem all_arr {f : Event → Bool} {T : List Event} (h : T.toArray.all f = true) : ∀ i < T.length, f T[i]! = true := by
  intro i hi
  rw [Array.all_eq_true] at h
  have := h i (by simpa using hi)
  rw [getElem!_pos T i hi]; simpa using this

theorem owns_of {T : List Event} {ja i : Nat} (h : ownsB T.toArray ja i = true) : Owns T ja i := by
  simp only [ownsB, arr_get, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    List.mem_range, List.size_toArray, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, isAcqR_of h2, h3, h4, fun i' hi' hr ha hne => ?_⟩
  rcases h5 i' hi' with ((((h | h) | h) | h) | h)
  · rw [isRelWB_of hr] at h; cases h
  · exact absurd ha h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

theorem canonB_sound {isL : Nat → Bool} {T : List Event} (h : canonB T.toArray isL = true) : CanonOK isL T := by
  simp only [canonB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have a1 := all_arr h1; have a2 := all_arr h2; have a3 := all_arr h3; have a4 := all_arr h4; have a5 := all_arr h5
  simp only [List.all_eq_true, List.mem_range, List.size_toArray, arr_get] at h6 h7 h8
  refine ⟨fun i hi => ?_, fun i hi hat => ?_, fun i hi ho => ?_, fun i hi ha => ?_, fun i hi hat hw ho => ?_,
    fun i hi hr => ?_, fun i hi ha => ?_, fun i hi hr => ?_, raceFreeFastA_sound _ (by simpa using h9)⟩
  · have := a1 i hi; simp only [beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this; rw [this]
  · have := a2 i hi; rw [hat] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have := a3 i hi; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact absurd h ho
    · exact h
  · have := a4 i hi; rw [isAcqRB_of ha] at this; simpa using this
  · have := h6 i hi; rw [hat] at this
    simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with (h | h) | h
    · exact absurd hw h
    · exact absurd ho h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · have := a5 i hi; rw [isRelWB_of hr] at this; simpa using this
  · have := h7 i hi; rw [isAcqRB_of ha] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.size_toArray, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := this
    exact ⟨a, b, c, d, e, f, g⟩
  · have := h8 i hi; rw [isRelWB_of hr] at this
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨ja, _, hja⟩ := this
    exact ⟨ja, owns_of hja⟩

theorem secOf_sound {T : List Event} {p l : Nat} (hp : p < T.length) (h : secOfB T.toArray p = some l) : InSec T p l := by
  simp only [secOfB, Option.map_eq_some_iff] at h
  obtain ⟨⟨ja, wr⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hin := List.find?_some hf
  simp only [inSecB, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, arr_get] at hin
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hin
  simp only [secsB, List.mem_filterMap, List.mem_range, List.size_toArray] at hm
  obtain ⟨wr', hwr, hx⟩ := hm
  split at hx
  · rename_i hr
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx
    obtain ⟨ja', hfa, rfl, rfl⟩ := hx
    have ho := List.find?_some hfa
    simp only [Bool.and_eq_true] at ho
    rw [arr_get] at hr
    simp only [arr_get]
    refine ⟨ja', wr', hwr, isRelW_of hr, rfl, owns_of ho.1, h1, h2, h3, h4, fun q hq1 hq2 hq => ?_⟩
    have := ho.2
    simp only [noAcqB, List.all_eq_true, List.mem_range'_1, arr_get] at this
    have := this q ⟨by omega, by omega⟩
    rw [isAcqRB_of hq] at this; cases this
  · cases hx


/-! ### Cross-block conflicts, by one sorted pass -/

/-- Section code: 0 outside a found section, `l + 1` in a section of lock word `l`. -/
def secCode (A : Array Event) (p : Nat) : Nat := match secOfB A p with
  | none => 0
  | some l => l + 1

/-- Tagged events (the value replaced by the section code) conflict only within one block, as two
reads, at a lock word, or inside critical sections of one lock word. -/
def crossOKL (isL : Nat → Bool) (x y : Event × Nat) : Bool :=
  x.2 == y.2 || (decide (x.1.kind = .read) && decide (y.1.kind = .read)) || isL x.1.addr || isL y.1.addr ||
    (x.1.val == y.1.val && x.1.val != 0)

def runCheckL (isL : Nat → Bool) : List (Event × Nat) → Bool
  | [] => true
  | a :: rest => (rest.takeWhile (fun b => b.1.addr == a.1.addr)).all (fun b => crossOKL isL a b || a.1.addr != b.1.addr) &&
      runCheckL isL rest

def CrossL (isL : Nat → Bool) (x y : Event × Nat) : Prop := x.1.addr = y.1.addr → crossOKL isL x y = true

theorem crossL_symm {isL : Nat → Bool} {x y : Event × Nat} (h : CrossL isL x y) : CrossL isL y x := by
  intro ha
  have := h ha.symm
  simp only [crossOKL, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this ⊢
  rcases this with ((((h | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h.symm)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h.2, h.1⟩)))
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr ⟨h.1.symm, by rw [← h.1]; exact h.2⟩

theorem runCheckL_sound (isL : Nat → Bool) : ∀ (l : List (Event × Nat)), l.Pairwise (fun x y => addrLeI x y = true) →
    runCheckL isL l = true → l.Pairwise (CrossL isL)
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hs, h => by
    simp only [runCheckL, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hrun, hrest⟩ := h
    refine List.pairwise_cons.mpr ⟨?_, runCheckL_sound isL rest (List.pairwise_cons.mp hs).2 hrest⟩
    intro b hb ha
    have := hrun b (mem_takeWhile_of_sortedI a rest hs b hb ha.symm)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · exact h
    · exact absurd ha h

def crossLB (isL : Nat → Bool) (l : List (Event × Nat)) : Bool := runCheckL isL (l.mergeSort addrLeI)

theorem crossLB_sound (isL : Nat → Bool) (l : List (Event × Nat)) (h : crossLB isL l = true) : l.Pairwise (CrossL isL) := by
  have hs : (l.mergeSort addrLeI).Pairwise (fun x y => addrLeI x y = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [addrLeI, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [addrLeI, Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact ((List.mergeSort_perm l addrLeI).pairwise_iff (fun h => crossL_symm h)).mp (runCheckL_sound isL _ hs h)

def tagged (A : Array Event) (k : Nat) : List (Event × Nat) :=
  (List.range A.size).map fun p => ({ A[p]! with val := secCode A p }, k)

/-- The lock facts, decided on one launch: each block's canonical run is computed once. -/
def lockFactsB (fm : FloatModel) (K : Kernel) (L : Launch) (isL : Nat → Bool) : Bool :=
  let runs := (List.range L.grid).map fun k => (k, Disj.canonRun fm K L k LockSafe.b0)
  runs.all (fun (_, r) => LockSafe.blockOkB r && canonB r.2.trace.toList.toArray isL) &&
    crossLB isL (runs.flatMap fun (k, r) => tagged r.2.trace.toList.toArray k)

theorem lockFactsB_sound (fm : FloatModel) (K : Kernel) (L : Launch) (isL : Nat → Bool) (h : lockFactsB fm K L isL = true) :
    LockFacts fm K L isL := by
  simp only [lockFactsB, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ k < L.grid, LockSafe.blockOkB (Disj.canonRun fm K L k LockSafe.b0) = true ∧
      canonB (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.toArray isL = true := by
    intro k hk
    have := h1 (k, Disj.canonRun fm K L k LockSafe.b0) ⟨k, hk, rfl⟩
    simp only [Bool.and_eq_true] at this
    exact this
  have hcross := crossLB_sound isL _ h2
  refine ⟨fun k hk => LockSafe.blockOk_of_blockOkB (h1' k hk).1, fun k hk => canonB_sound (h1' k hk).2,
    fun j hj k hk hjk p q hp hq ha hw hn => ?_⟩
  let Tj := (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList
  let Tk := (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList
  have mem : ∀ k (hk : k < L.grid) p, p < (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.length →
      ({ (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList[p]! with
          val := secCode (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.toArray p }, k) ∈
        ((List.range L.grid).map fun k => (k, Disj.canonRun fm K L k LockSafe.b0)).flatMap
          (fun (k, r) => tagged r.2.trace.toList.toArray k) := by
    intro k hk p hp
    refine List.mem_flatMap.mpr ⟨(k, Disj.canonRun fm K L k LockSafe.b0), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
    simp only [tagged, List.mem_map, List.mem_range, List.size_toArray]
    exact ⟨p, hp, by rw [arr_get]⟩
  have := LockSafe.pairwise_of_mem (fun h => crossL_symm h) hcross (mem j hj p hp) (mem k hk q hq)
    (fun h' => hjk (congrArg Prod.snd h')) ha
  simp only [crossOKL, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with ((((h | h) | h) | h) | h)
  · exact absurd h hjk
  · rcases hw with hw | hw
    · rw [h.1] at hw; cases hw
    · rw [h.2] at hw; cases hw
  · rw [hn] at h; cases h
  · rw [← ha, hn] at h; cases h
  · obtain ⟨he, hne⟩ := h
    unfold secCode at he hne
    cases h1 : secOfB (Disj.canonRun fm K L j LockSafe.b0).2.trace.toList.toArray p with
    | none => rw [h1] at hne; exact absurd rfl hne
    | some l =>
      cases h2 : secOfB (Disj.canonRun fm K L k LockSafe.b0).2.trace.toList.toArray q with
      | none => rw [h1, h2] at he; cases he
      | some l' =>
        rw [h1, h2] at he
        simp only [Nat.add_right_cancel_iff] at he
        subst he
        exact ⟨l, secOf_sound hp h1, secOf_sound hq h2⟩


/-! ### The contract-level check -/

/-- Decidable full-model safety for kernels with contended spinlocks whose lock words are the clean
addresses of element type `E` and start at zero: the renaming check on the kernel, and the lock facts
on the canonical runs of every admitted argument list's zero launch. -/
def lockSafeR (c : Contract.Contract) (P : Op) (E : ElemTy) : Bool :=
  match elabKernel P with
  | none => false
  | some K =>
    boundedC c && (tchkR K.body (fun _ => false) (fun _ => false) (fun _ => none)).isSome &&
      (argCands c).all fun args => !(c.admitsLaunch (zeroLaunch c args)) ||
        lockFactsB execModel K (zeroLaunch c args) (LockSafe.cleanB E (layout (zeroLaunch c args).allocs))

/-- **Full-model safety with contended locks, from the check**: every launch the contract admits whose
lock words start at zero is defined in the full memory model, however many tile blocks share a lock. -/
theorem lock_safe_contended (c : Contract.Contract) (P : Op) (E : ElemTy) (h : lockSafeR c P E = true) :
    ∀ L, c.admitsLaunch L = true → (∀ a, DIA.Clean E (layout L.allocs) a → L.init a = 0) → DefinedF execModel P L := by
  intro L hL hz
  unfold lockSafeR at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true] at h
    obtain ⟨⟨hb, outs, ht⟩, hall⟩ := h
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
    refine lock_defined2 execModel execModel_mmaSize P (zeroLaunch c L.args) L K hK outs ht hsh rfl hg _
      (lockFactsB_sound _ _ _ _ hc) fun a ha => hz a ?_
    have := LockSafe.clean_of_cleanB ha
    unfold DIA.Clean at this ⊢
    rw [← access_congr (layout_shape_eq hsh)]
    exact this

end TIV.Meta.LD
