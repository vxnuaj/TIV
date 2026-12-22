import TIV.Meta.Safe

/-! # TIVSafe with unbounded integer arguments

`safe_of_safeB` enumerates every admitted argument list, so it needs bounded contracts. Here the
integer arguments a contract leaves unbounded are taint sources for the data-independence check:
if the kernel accepts them tainted (they reach only data, never control, addresses or failing
operations), then one canonical run per bounded argument list, with any value for the unbounded
ones, proves `Defined` for every value. The relational execution theorem `exec_rel` already allows
tainted values to differ between the two runs; what is new is that the two launches' arguments may
differ at the tainted positions (`runBlocks_relA`). -/

namespace TIV.Meta

open TIV TIV.Sem TIV.Contract

variable {o1 o2 : Oracle}

theorem runBlocks_relA (fm : FloatModel) (hm : MmaSize fm) (K : Kernel) (L L' : Launch) (T : Nat → Bool)
    (outs : List Bool) (ht : tchk K.body T = some outs) (hg : L.grid = L'.grid)
    (hν : ER T (bindN (fun _ => default) 0 (paramVals K L)) (bindN (fun _ => default) 0 (paramVals K L'))) :
    ∀ k, RelM o1 o2 (fun _ _ => True) (runBlocks fm K L k) (runBlocks fm K L' k) := by
  intro k
  induction k with
  | zero => exact relM_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relM_bind ih fun _ _ _ => relM_bind (relM_setBlk (relM_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    rw [← hg]
    refine relM_bind (exec_rel fm hm _ K.body T outs ht _ _ hν) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    obtain ⟨hc, -⟩ := hr
    simp only at hc
    subst hc
    cases c1 with
    | ret => exact relM_pure trivial
    | next => exact relM_pure trivial
    | _ => exact relM_ub

/-- **Data independence across arguments.** Two launches with the same allocation shapes and grid,
whose arguments differ only at positions the taint check treats as tainted: if the first's
canonical execution completes race-free, the second is `Defined`. -/
theorem defined_of_taint_args (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L L' : Launch) (K : Kernel)
    (hK : elabKernel P = some K) (T : Nat → Bool) (outs : List Bool) (ht : tchk K.body T = some outs)
    (hs : allocShapes L = allocShapes L') (hg : L.grid = L'.grid)
    (hν : ER T (bindN (fun _ => default) 0 (paramVals K L)) (bindN (fun _ => default) 0 (paramVals K L')))
    (s : HS) (hrun : handle Oracle.canonical (program fm P L) L.initState = (.ok (), s))
    (hrf : RaceFree s.trace.toList) : Defined fm P L' := by
  intro o _
  have hinit : HSR L.initState L'.initState :=
    ⟨layout_shape_eq hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrel : RelM Oracle.canonical o (fun _ _ => True) (program fm P L) (program fm P L') := by
    simp only [program, hK]
    rw [← hg]
    exact runBlocks_relA fm hm K L L' T outs ht hg hν _
  obtain ⟨a2, s2, h2, -, hs2⟩ := hrel L.initState L'.initState hinit () s hrun
  show (handle o (program fm P L') L'.initState).1 = _ ∧ RaceFree (handle o (program fm P L') L'.initState).2.trace.toList
  rw [h2]
  exact ⟨rfl, raceFree_strip hs2.tr hrf⟩

/-- An argument binding `boundedC` accepts: bounded integers, at most 8-bit integers, pointers. -/
def boundedArg : Binding → Bool
  | .integer _ (some _) (some _) => true
  | .integer w _ _ => decide (1 ≤ w ∧ w ≤ 8)
  | .pointer .. => true

theorem admits_arg_memI {i : Nat} {c : Contract} {L : Launch} (hb : ∀ p ∈ c.args, p.1 = i → boundedArg p.2 = true)
    (h : c.admitsLaunch L = true)
    (hi : i < L.args.length) : L.args[i] ∈ argOptions c i := by
  have h0 := h
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, hcov⟩, hbind⟩, _⟩, _⟩ := h0
  have hany := hcov i (List.mem_range.mpr hi)
  obtain ⟨x, hx, hxi⟩ := List.any_eq_true.mp hany
  cases hf : c.args.find? (·.1 == i) with
  | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simpa using hxi)
  | some y =>
    obtain ⟨j, b⟩ := y
    have hy := List.mem_of_find?_eq_some hf
    have hj : j = i := by have := List.find?_some hf; simpa using this
    subst hj
    have hbd := hb (j, b) hy rfl
    have hbi := hbind (j, b) hy
    simp only [argOptions, hf]
    simp only [List.getElem?_eq_getElem hi] at hbi
    cases b with
    | pointer a off =>
      cases hl : L.args[j] with
      | ptr k off' =>
        rw [hl] at hbi
        simp only [Bool.and_eq_true, beq_iff_eq] at hbi
        obtain ⟨ho, hk⟩ := hbi
        dsimp only
        rw [hk]; simp [ho]
      | int v => rw [hl] at hbi; simp at hbi
    | integer w lo hi' =>
      cases hl : L.args[j] with
      | ptr k off' => rw [hl] at hbi; simp at hbi
      | int v =>
        rw [hl] at hbi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
        obtain ⟨⟨hv, hlo⟩, hhi⟩ := hbi
        have hrng : (lo.isNone ∨ hi'.isNone) → 1 ≤ w ∧ w ≤ 8 := by
          intro hn
          cases lo <;> cases hi' <;> simp_all [boundedArg]
        have e1 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
        have hsr : -(2 ^ (w - 1) : Int) ≤ Contract.toSigned w v ∧ Contract.toSigned w v ≤ 2 ^ (w - 1) - 1 ∨ w = 0 := by
          rcases Nat.eq_zero_or_pos w with h0 | h0
          · exact Or.inr h0
          · left
            have e3 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
              rw [show w = (w - 1) + 1 by omega, Int.pow_succ]; simp [Int.mul_comm]
            have hv' : (v : Int) < (2 : Int) ^ w := by exact_mod_cast hv
            unfold Contract.toSigned
            have e4 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by norm_cast
            split
            · rename_i hc
              have : ((2 ^ (w - 1) : Nat) : Int) ≤ (v : Int) := by exact_mod_cast hc
              rw [e4] at this; omega
            · rename_i hc
              have : (v : Int) < ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast (Nat.lt_of_not_le hc)
              rw [e4] at this; omega
        have hL : lo.getD (-(2 ^ (w - 1) : Int)) ≤ Contract.toSigned w v := by
          cases lo with
          | some l => simpa using hlo
          | none => rcases hsr with h | h; · simpa using h.1
                    · exact absurd h (by have := hrng (Or.inl rfl); omega)
        have hH : Contract.toSigned w v ≤ hi'.getD (2 ^ (w - 1) - 1) := by
          cases hi' with
          | some hh => simpa using hhi
          | none => rcases hsr with h | h; · simpa using h.2
                    · exact absurd h (by have := hrng (Or.inr rfl); omega)
        simp only [List.mem_map, List.mem_range]
        refine ⟨(Contract.toSigned w v - lo.getD (-(2 ^ (w - 1) : Int))).toNat, by omega, ?_⟩
        rw [show lo.getD (-(2 ^ (w - 1) : Int)) + ((Contract.toSigned w v - lo.getD (-(2 ^ (w - 1) : Int))).toNat : Int)
          = Contract.toSigned w v by omega, Contract.ofInt_toSigned w v hv]


/-! ### The environment relation between two launches' parameters -/

theorem sim_scalar (e : ElemTy) (x y : Nat) : Sim (scalarTile e x) (scalarTile e y) :=
  Or.inr ⟨_, _, rfl, rfl, rfl, rfl, by simp [pat, Lane.isPoison]⟩

/-- Any two launches' values of one parameter are `Sim`: a scalar tile of the declared type, or the
default tile. -/
theorem pv_sim (K : Kernel) (L L' : Launch) (i : Nat) :
    Sim ((paramVals K L).getD i default) ((paramVals K L').getD i default) := by
  simp only [paramVals, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases ht : K.params[i]? with
  | none => exact Or.inl rfl
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    generalize L.args[i]?.getD (LArg.int 0) = x
    generalize L'.args[i]?.getD (LArg.int 0) = y
    cases t with
    | tile sh e => cases x <;> cases y <;> exact sim_scalar _ _ _
    | _ => cases x <;> cases y <;> exact Or.inl rfl

/-- Launches with the same allocation shapes and the same argument `i` give parameter `i` the same value. -/
theorem pv_eq (K : Kernel) {L L' : Launch} (hs : allocShapes L = allocShapes L') (i : Nat)
    (ha : L.args.getD i (.int 0) = L'.args.getD i (.int 0)) :
    (paramVals K L).getD i default = (paramVals K L').getD i default := by
  have hb := base_eq_of_shapes (layout_shape_eq hs)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at ha
  simp only [paramVals, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, ha, hb]

/-- The two launches' entry environments are related: equal at untainted positions, `Sim` at
tainted ones, provided the arguments agree wherever the taint is false. -/
theorem er_params (K : Kernel) {L L' : Launch} (hs : allocShapes L = allocShapes L') (T : Nat → Bool)
    (ha : ∀ i, T i = false → L.args.getD i (.int 0) = L'.args.getD i (.int 0)) :
    ER T (bindN (fun _ => default) 0 (paramVals K L)) (bindN (fun _ => default) 0 (paramVals K L')) := by
  intro a
  have hl : (paramVals K L).length = (paramVals K L').length := by simp [paramVals]
  rw [bindN_apply, bindN_apply, ← hl]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  by_cases hlt : a < (paramVals K L).length
  · rw [if_pos hlt, if_pos hlt]
    cases hT : T a
    · simp only [VR, hT]; exact pv_eq K hs a (ha a hT)
    · simp only [VR, hT, if_true]; exact pv_sim K L L' a
  · rw [if_neg hlt, if_neg hlt]
    cases T a
    · simp only [VR, Bool.false_eq_true, if_false]
    · simp only [VR, if_true]; exact Or.inl rfl

/-! ### The decidable check -/

/-- An integer argument wider than 8 bits that the contract leaves unbounded on both sides. Narrower
unbounded integers are enumerated instead. -/
def freeArg : Binding → Bool
  | .integer w none none => !decide (1 ≤ w ∧ w ≤ 8)
  | _ => false

def freeIdx (c : Contract) (i : Nat) : Bool := c.args.any fun p => p.1 == i && freeArg p.2

/-- The candidate values of argument `i`: one representative for an unbounded integer. -/
def argOptionsT (c : Contract) (i : Nat) : List LArg := if freeIdx c i then [.int 0] else argOptions c i

def argCandsT (c : Contract) : List (List LArg) := prodL ((List.range c.args.length).map (argOptionsT c))

/-- Every argument is unbounded, bounded, at most 8 bits wide, or a pointer. -/
def boundedT (c : Contract) : Bool := c.args.all fun p => freeArg p.2 || boundedArg p.2

/-- **Decidable `TIVSafe` with unbounded integer arguments.** The unbounded arguments are
tainted for the data-independence check; one canonical run per candidate of the others. -/
def safeTB (c : Contract) (P : Op) : Bool :=
  match elabKernel P with
  | none => false
  | some K =>
    boundedT c && c.relations.isEmpty && (tchk K.body (freeIdx c)).isSome &&
      (argCandsT c).all fun args =>
        match handle Oracle.canonical (program execModel P (zeroLaunch c args)) (zeroLaunch c args).initState with
        | (.ok (), s) => raceFreeFast s.trace.toList
        | _ => false

theorem admits_len {c : Contract} {L : Launch} (h : c.admitsLaunch L = true) : L.args.length = c.args.length := by
  have h0 := h
  simp only [Contract.admitsLaunch, Contract.admitsShape, Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, _⟩, _⟩, _⟩, _⟩ := h0
  exact hlen

/-- **TIVSafe with unbounded integer arguments, from the decidable check.** -/
theorem safe_of_safeTB (c : Contract) (P : Op) (h : safeTB c P = true) :
    TIVSafe P (fun L => c.admitsLaunch L = true) := by
  intro L hL
  unfold safeTB at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true] at h
    obtain ⟨⟨⟨hb, _⟩, outs, ht⟩, hall⟩ := h
    have hlen := admits_len hL
    let args' := L.args.mapIdx fun i a => if freeIdx c i then LArg.int 0 else a
    have hmem : args' ∈ argCandsT c := by
      apply mem_prodL _ _ (by simp [args', hlen])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, args', List.getElem_mapIdx]
      unfold argOptionsT
      cases hf : freeIdx c i
      · simp only [Bool.false_eq_true, if_false]
        refine admits_arg_memI (fun p hp hpi => ?_) hL (by simpa [args'] using h1)
        have h3 := List.all_eq_true.mp hb p hp
        have h4 : freeArg p.2 = false := by
          cases hq : freeArg p.2
          · rfl
          · have : freeIdx c i = true := List.any_eq_true.mpr ⟨p, hp, by simp [hpi, hq]⟩
            rw [hf] at this; cases this
        simpa [h4] using h3
      · simp
    have hc := hall args' hmem
    split at hc
    · rename_i s hs
      have hsh : allocShapes (zeroLaunch c args') = allocShapes L := by rw [zeroLaunch_shapes, admits_shapes hL]
      have hg : (zeroLaunch c args').grid = L.grid := (admits_grid hL).symm
      refine defined_of_taint_args execModel execModel_mmaSize P (zeroLaunch c args') L K hK (freeIdx c) outs ht hsh hg
        ?_ s hs (raceFreeFast_sound _ hc)
      refine er_params K hsh (freeIdx c) fun i hi => ?_
      simp only [zeroLaunch, args', List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hi]
      cases L.args[i]? <;> simp
    · cases hc

end TIV.Meta
