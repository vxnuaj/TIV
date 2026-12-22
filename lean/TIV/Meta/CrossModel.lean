import TIV.Meta.DataIndep
import TIV.Meta.CheckSound

/-! # Data independence across float models

`Meta.exec_rel` relates two runs of one kernel under one float model. Here the two runs use different
float models: model-free operations give equal results (`pureStep_indep`, `pureStep_x`), and float
operations give results of the same shape and poison pattern (`floatLanes_ts2`), which the taint
check `tchkX` marks tainted. Consequence (`defined_of_taintX`): a kernel that `tchkX` accepts and that
completes race-free under a cheap float model (constant results, evaluated concretely by `cbv`) is
`Defined` under `execModel`. Tier K witnesses for real kernels use it. `reduce` and the atomic float
updates are not covered yet. -/

namespace TIV.Meta

open TIV TIV.Sem

variable {o1 o2 : Oracle}

/-- Pure operations with model-free results (for equal `strictUB`). -/
def xIndep (op : Op) : Bool :=
  Check.indepNames.contains op.short || Check.arithNames.contains op.short || ["extract", "cat"].contains op.short

theorem pureStep_x (fm1 fm2 : FloatModel) (hs : fm1.strictUB = fm2.strictUB) (op : Op) (vs : List Val)
    (h : xIndep op = true) : pureStep fm1 op vs = pureStep fm2 op vs := by
  unfold xIndep at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  rotate_left
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp only [pureStep, h]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact pureStep_indep fm1 fm2 op vs h
  · simp only [Check.arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at h
    rcases h with h | h | h | h | h | h <;> simp only [pureStep, h, hs]

/-- Memory operations whose effects do not involve the float model. -/
def memIndep (op : Op) : Bool :=
  ["load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko", "atomic_cas_tko"].contains op.short

theorem memStep_x (fm1 fm2 : FloatModel) (op : Op) (vs : List Val) (h : memIndep op = true) :
    memStep fm1 op vs = memStep fm2 op vs := by
  simp only [memIndep, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h | h | h <;> simp only [memStep, h]

theorem floatLanes_ts2 (fm1 fm2 : FloatModel) (n : String) {ts1 ts2 : List Tile} (h : TSL ts1 ts2) :
    TS (floatLanes fm1 n ts1) (floatLanes fm2 n ts2) := by
  have h0 := tsl_head h
  refine ⟨h0.1, h0.2.1, ?_⟩
  simp only [floatLanes, pat, Array.toList_map, List.map_map]
  rw [ts_size h0]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [tsl_any h i]
  split <;> rfl

/-- A float model whose `mma` returns `m · n` lanes (as `execMma` does). -/
def MmaShape (fm : FloatModel) : Prop := ∀ ea ec m k n (A B C : Array Nat), (fm.mma ea ec m k n A B C).size = m * n

theorem execModel_mmaShape : MmaShape execModel := by
  intro ea ec m k n A B C; simp [execModel, execMma]

theorem pat_map_v (a : Array Nat) : pat (a.map Lane.v) = List.replicate a.size false := by
  rw [List.eq_replicate_iff]
  simp only [pat, Array.toList_map, List.length_map, Array.length_toList, List.mem_map, true_and]
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; rfl

theorem pat_map_poison (a : Array Lane) : pat (a.map fun _ => Lane.poison) = List.replicate a.size true := by
  rw [List.eq_replicate_iff]
  simp only [pat, Array.toList_map, List.length_map, Array.length_toList, List.mem_map, true_and]
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; rfl

theorem pat_append_v (out : Array Lane) (r : Array Nat) (h : pat out = List.replicate out.size false) :
    pat (out ++ r.map Lane.v) = List.replicate (out.size + r.size) false := by
  have e : pat (out ++ r.map Lane.v) = pat out ++ pat (r.map Lane.v) := by simp [pat]
  rw [e, h, pat_map_v, List.replicate_append_replicate]

/-- The batched `mma` output: all lanes values, `bt · (m · n)` of them. -/
theorem mma_batch_pat (fm : FloatModel) (hs : MmaShape fm) (ea ec : ElemTy) (m k nn : Nat) (A B C : Array Lane) :
    ∀ (qs : List Nat) (out : Array Lane), pat out = List.replicate out.size false →
      pat (qs.foldl (fun (out : Array Lane) q =>
        out ++ (fm.mma ea ec m k nn ((A.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((B.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((C.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)).map Lane.v) out) =
        List.replicate (out.size + qs.length * (m * nn)) false
  | [], out, h => by simpa using h
  | q :: qs, out, h => by
    simp only [List.foldl_cons]
    rw [mma_batch_pat fm hs ea ec m k nn A B C qs _ (by rw [pat_append_v out _ h]; simp)]
    rw [Array.size_append, Array.size_map, hs, List.length_cons, Nat.add_mul, Nat.one_mul]
    congr 1; omega

/-- **`ftof`/`itof` across two float models**: the result's type and poison pattern are the operand's. -/
theorem pureStep_conv2 (fm1 fm2 : FloatModel) (op : Op) (hop : op.short = "ftof" ∨ op.short = "itof")
    (vs1 vs2 : List Val) (hv : SimL vs1 vs2) (rs1 : List Val)
    (hr : pureStep fm1 op vs1 = .ok rs1) : ∃ rs2, pureStep fm2 op vs2 = .ok rs2 ∧ VRA [true] rs1 rs2 := by
  have ha := sim_ts (simL_get hv 0)
  rcases hop with hop | hop <;>
  · simp only [pureStep, hop, asTile, tyTile, pure_bind] at hr ⊢
    simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    refine ⟨_, rfl, lr_vra (lr_one (sim_tile ⟨rfl, rfl, ?_⟩))⟩
    have e1 : ∀ (t : Tile) (g : Lane → Lane), (∀ l, (g l).isPoison = l.isPoison) → pat (t.lanes.map g) = pat t.lanes := by
      intro t g hg
      simp only [pat, Array.toList_map, List.map_map]
      apply List.map_congr_left; intro l _; exact hg l
    simp only
    rw [e1 _ _ (fun l => by cases l <;> rfl), e1 _ _ (fun l => by cases l <;> rfl), ha.2.2]

theorem zip_lift2_pat (f g : Nat → Nat → Lane) (hf : ∀ a b, (f a b).isPoison = false)
    (hg : ∀ a b, (g a b).isPoison = false) :
    ∀ (l1 l2 k : List Lane), l1.map Lane.isPoison = l2.map Lane.isPoison →
      (l1.zip k).map (Lane.isPoison ∘ fun x => lift2 f x.1 x.2) = (l2.zip k).map (Lane.isPoison ∘ fun x => lift2 g x.1 x.2)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, [], _ => rfl
  | a :: as, b :: bs, c :: cs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, Function.comp, List.cons.injEq]
    refine ⟨?_, zip_lift2_pat f g hf hg as bs cs h.2⟩
    cases a <;> cases b <;> cases c <;> simp_all [lift2, Lane.isPoison]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- **`fpowi` across two float models** with the same exponent tile: the base's type and the poison
pattern of the lane pairs. -/
theorem pureStep_fpowi2 (fm1 fm2 : FloatModel) (op : Op) (hop : op.short = "fpowi")
    (vs1 vs2 : List Val) (hx : Sim vs1[0]! vs2[0]!) (hk : vs1[1]! = vs2[1]!) (rs1 : List Val)
    (hr : pureStep fm1 op vs1 = .ok rs1) : ∃ rs2, pureStep fm2 op vs2 = .ok rs2 ∧ VRA [true] rs1 rs2 := by
  have ha := sim_ts hx
  simp only [pureStep, hop, asTile, pure_bind] at hr ⊢
  simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
  refine ⟨_, rfl, lr_vra (lr_one (sim_tile ⟨ha.1, ha.2.1, ?_⟩))⟩
  rw [← hk]
  simp only [zipLanes, pat, Array.toList_map, List.map_map, Array.toList_zip]
  have hs := ts_size ha
  have hp : vs1[0]!.tileD.lanes.toList.map Lane.isPoison = vs2[0]!.tileD.lanes.toList.map Lane.isPoison := ha.2.2
  exact zip_lift2_pat _ _ (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ hp

/-- **`mmaf`/`mmai` across two float models** with `m · n`-lane `mma`: tiles with the same types and
poison patterns give results with the same type and poison pattern. -/
theorem pureStep_mma2 (fm1 fm2 : FloatModel) (h1 : MmaShape fm1) (h2 : MmaShape fm2) (op : Op)
    (hop : op.short = "mmaf" ∨ op.short = "mmai") (vs1 vs2 : List Val) (hv : SimL vs1 vs2) (rs1 : List Val)
    (hr : pureStep fm1 op vs1 = .ok rs1) : ∃ rs2, pureStep fm2 op vs2 = .ok rs2 ∧ VRA [true] rs1 rs2 := by
  have ha := sim_ts (simL_get hv 0)
  have hb := sim_ts (simL_get hv 1)
  have hc := sim_ts (simL_get hv 2)
  have hany : ∀ (t1 t2 : Tile), TS t1 t2 → t1.lanes.any Lane.isPoison = t2.lanes.any Lane.isPoison := by
    intro t1 t2 h
    have e : t1.lanes.any Lane.isPoison = (pat t1.lanes).any id := by simp [pat, Array.any_eq, List.any_map]
    have e2 : t2.lanes.any Lane.isPoison = (pat t2.lanes).any id := by simp [pat, Array.any_eq, List.any_map]
    rw [e, e2, h.2.2]
  rcases hop with hop | hop <;>
  · simp only [pureStep, hop, asTile, pure_bind, List.any_cons, List.any_nil, Bool.or_false] at hr ⊢
    rw [← hany _ _ ha, ← hany _ _ hb, ← hany _ _ hc, ← ha.1, ← hb.1]
    split at hr
    · next hp =>
      rw [if_pos hp]
      simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
      refine ⟨_, rfl, lr_vra (lr_one (sim_tile ⟨hc.1, hc.2.1, ?_⟩))⟩
      simp only [pat_map_poison, ts_size hc]
    · next hp =>
      rw [if_neg hp]
      split at hr
      · next m k x nn hsa hsb =>
        simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
        refine ⟨_, rfl, lr_vra (lr_one (sim_tile ⟨hc.1, hc.2.1, ?_⟩))⟩
        rw [pat_map_v, pat_map_v, h1, h2]
      · next bt m k x y nn hsa hsb =>
        simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
        refine ⟨_, rfl, lr_vra (lr_one (sim_tile ⟨hc.1, hc.2.1, ?_⟩))⟩
        rw [mma_batch_pat fm1 h1 _ _ _ _ _ _ _ _ _ #[] rfl, mma_batch_pat fm2 h2 _ _ _ _ _ _ _ _ _ #[] rfl]
      · cases hr

/-- **`reduce` across two float models** (as `reduceRun_rel`): the combiners may use different models. -/
theorem reduceRun_rel2 (fm1 fm2 : FloatModel) (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStep fm1 n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStep fm2 n acc [x]])) :
    RelM o1 o2 (VRA [true]) (reduceRun op [v1] comb1) (reduceRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relM_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb1 fm1 n hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_red comb2 fm2 n hc2 _ _ (hlen _ _))]
  refine relM_pure ⟨rfl, fun i h1 h2 => ?_⟩
  match i, h1 with
  | 0, _ =>
    simp only [List.getD_cons_zero, VR, if_true, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getElem_cons_zero, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, fold_lane, List.any_map]
    rw [p1.trans p2.symm |>.any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

/-- `tchk` for two float models: model-free operations on untainted operands stay untainted; float
operations and the `Sim`-preserving operations taint their result; `reduce` is not covered. -/
def tchkX : STree → (Nat → Bool) → Option (List Bool)
  | .done _ as, T => some (as.map T)
  | .bid _ res k, T => tchkX k (tbind T res 3 [false, false, false])
  | .pure s args res n k, T =>
    let ta := args.map T
    if ta.all (!·) && xIndep s.toOp then tchkX k (tbind T res n (List.replicate n false))
    else if floatOpNames.contains s.toOp.short && n == 1 then tchkX k (tbind T res 1 [true])
    else if (simOp s.toOp.short ta || simArith s.toOp ta) && xIndep s.toOp && n == 1 then tchkX k (tbind T res 1 [true])
    else if (s.toOp.short == "mmaf" || s.toOp.short == "mmai") && n == 1 then tchkX k (tbind T res 1 [true])
    else if (s.toOp.short == "ftof" || s.toOp.short == "itof") && n == 1 then tchkX k (tbind T res 1 [true])
    else if s.toOp.short == "fpowi" && ta.length == 2 && ta.getD 1 true == false && n == 1 then
      tchkX k (tbind T res 1 [true])
    else none
  | .mem s args res n k, T =>
    if memOK s (args.map T) && memIndep s.toOp then
      tchkX k (tbind T res n (if isLoadOp s.toOp.short then true :: List.replicate (n - 1) false else List.replicate n false))
    else none
  | .mov srcs res k, T => tchkX k (tbind T res srcs.length (srcs.map T))
  | .ite c t e, T =>
    if T c then none else
    match tchkX t T, tchkX e T with
    | some a, some b => some (tjoin a b)
    | _, _ => none
  | .loop _ lb ub st init iv body res n k, T =>
    if T lb || T ub || T st then none else
    match fixLoop (fun c => tchkX body (tbind T iv (init.length + 1) (false :: c))) (init.length + 1) (init.map T) with
    | some c => tchkX k (tbind T res n c)
    | none => none
  | .wloop init bargs body res n k, T =>
    match fixLoop (fun c => tchkX body (tbind T bargs init.length c)) (init.length + 1) (init.map T) with
    | some c => tchkX k (tbind T res n c)
    | none => none
  | .red s args bargs body res k, T =>
    if redOK s args bargs body then tchkX k (tbind T res s.outs.length (List.replicate s.outs.length true)) else none

theorem exec_relX (fm1 fm2 : FloatModel) (hm : MmaSize fm1) (hm1 : MmaShape fm1) (hm2 : MmaShape fm2)
    (hs : fm1.strictUB = fm2.strictUB) (cx : Ctx) :
    ∀ (t : STree) (T : Nat → Bool) (outs : List Bool), tchkX t T = some outs →
      ∀ ν1 ν2, ER T ν1 ν2 → RelM o1 o2 (OR outs) (exec fm1 cx t ν1) (exec fm2 cx t ν2) := by
  intro t
  induction t with
  | done c as =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX, Option.some.injEq] at h; subst h
    exact relM_pure ⟨rfl, vra_map hν as⟩
  | bid g res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res 3 (by cases g <;> rfl))
  | pure s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · rename_i hall
      simp only [Bool.and_eq_true] at hall
      have e := map_untainted hν hall.1
      simp only [exec]
      rw [← e, pureStep_x fm1 fm2 hs s.toOp _ hall.2]
      cases hp : pureStep fm2 s.toOp (args.map ν1.get) with
      | error err => exact relM_fail
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl]; exact ih _ _ h _ _ (er_bind hν (vra_refl _ _) res n hl)
        · rw [if_neg hl]; exact relM_fail
    · split at h
      · rename_i _ hfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hfl
        obtain ⟨hf, hn⟩ := hfl
        subst hn
        simp only [exec, pureStep_float fm1 s.toOp _ hf, pureStep_float fm2 s.toOp _ hf, List.length_singleton, if_true]
        exact ih _ _ h _ _ (er_bind hν (lr_vra (lr_one (sim_tile (floatLanes_ts2 fm1 fm2 _
          (simL_tsl (vra_simL (vra_map hν args))))))) res 1 rfl)
      · split at h
        · rename_i _ _ hsim
          simp only [Bool.and_eq_true, beq_iff_eq] at hsim
          obtain ⟨⟨hop, hx⟩, hn⟩ := hsim
          subst hn
          simp only [exec]
          rw [← pureStep_x fm1 fm2 hs s.toOp (args.map ν2.get) hx]
          cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
          | error err => exact relM_fail
          | ok rs1 =>
            obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm1 hm s.toOp (args.map T) _ _ (vra_map hν args) (by simp) hop rs1 hp
            rw [e2]
            simp only
            by_cases hl : rs1.length = 1
            · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
              exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
            · rw [if_neg hl]; exact relM_fail
        · split at h
          · rename_i _ _ _ hmm
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmm
            obtain ⟨hop, hn⟩ := hmm
            subst hn
            simp only [exec]
            cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
            | error err => exact relM_fail
            | ok rs1 =>
              obtain ⟨rs2, e2, hv⟩ := pureStep_mma2 fm1 fm2 hm1 hm2 s.toOp hop _ _ (vra_simL (vra_map hν args)) rs1 hp
              rw [e2]
              simp only
              by_cases hl : rs1.length = 1
              · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
              · rw [if_neg hl]; exact relM_fail
          · split at h
            · rename_i _ _ _ _ hcv
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcv
              obtain ⟨hop, hn⟩ := hcv
              subst hn
              simp only [exec]
              cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
              | error err => exact relM_fail
              | ok rs1 =>
                obtain ⟨rs2, e2, hv⟩ := pureStep_conv2 fm1 fm2 s.toOp hop _ _ (vra_simL (vra_map hν args)) rs1 hp
                rw [e2]
                simp only
                by_cases hl : rs1.length = 1
                · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                  exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
                · rw [if_neg hl]; exact relM_fail
            · split at h
              · rename_i _ _ _ _ _ hfp
                simp only [Bool.and_eq_true, beq_iff_eq] at hfp
                obtain ⟨⟨⟨hop, hlen⟩, ht1⟩, hn⟩ := hfp
                subst hn
                simp only [exec]
                have hva := vra_map hν args
                have hk : (args.map ν1.get)[1]! = (args.map ν2.get)[1]! :=
                  vra_eq_at hva ht1 (by simp at hlen ⊢; omega)
                cases hp : pureStep fm1 s.toOp (args.map ν1.get) with
                | error err => exact relM_fail
                | ok rs1 =>
                  obtain ⟨rs2, e2, hv⟩ := pureStep_fpowi2 fm1 fm2 s.toOp hop _ _ (simL_get (vra_simL hva) 0) hk rs1 hp
                  rw [e2]
                  simp only
                  by_cases hl : rs1.length = 1
                  · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
                    exact ih _ _ h _ _ (er_bind hν hv res 1 hl)
                  · rw [if_neg hl]; exact relM_fail
              · cases h
  | mem s args res n k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      simp only [exec]
      rw [← memStep_x fm1 fm2 s.toOp _ hok.2]
      refine relM_bind (memStep_rel fm1 s (args.map T) _ _ (vra_map hν args) (by simp) hok.1 n) fun rs1 rs2 hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1 ▸ hl)]
        exact ih _ _ h _ _ (er_bind hν hrs res n hl)
      · rw [if_neg hl]; exact relM_ub
    · cases h
  | mov srcs res k ih =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    simp only [exec]
    exact ih _ _ h _ _ (er_bind hν (vra_map hν srcs) res srcs.length (by simp))
  | ite c t e iht ihe =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · cases h
    · rename_i hc
      have e : ν1 c = ν2 c := er_untainted hν (by simpa using hc)
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relM_bind_eq relM_liftEq fun ct => relM_bind_eq relM_liftEq fun bb => ?_
        exact relM_bool_match _ (relM_mono (iht _ _ ha _ _ hν) fun _ _ hr => or_mono hr (tle_join_l a b))
          (relM_mono (ihe _ _ hb _ _ hν) fun _ _ hr => or_mono hr (tle_join_r a b))
      · cases h
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · cases h
    · rename_i hb
      simp only [Bool.or_eq_true, not_or] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      split at h
      · rename_i c hc
        obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
        have hge := fixLoop_ge _ _ _ _ hc
        have e1 := er_untainted hν (by simpa using h1)
        have e2 := er_untainted hν (by simpa using h2)
        have e3 := er_untainted hν (by simpa using h3)
        simp only [exec, AEnv.get, e1, e2, e3]
        refine relM_bind_eq relM_liftEq fun ⟨el, lo, hi, stp, maxv, bound⟩ => ?_
        refine relM_bind (loopIter_rel _ _ c stp hi maxv ?_ bound lo _ _ (vra_mono (vra_map hν init) hge))
          fun vs1 vs2 hvs => ?_
        · intro i cs1 cs2 hcs
          by_cases hl : cs1.length = init.length
          · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
            exact relM_mono (ihb _ _ hy _ _ (er_bind hν (vra_cons_false hcs _) iv (init.length + 1) (by simp [hl])))
              fun _ _ hr => or_mono hr hle
          · rw [if_neg hl]; exact relM_fail
        · by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relM_fail
      · cases h
  | wloop init bargs body res n k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · rename_i c hc
      obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
      have hge := fixLoop_ge _ _ _ _ hc
      simp only [exec]
      refine relM_bind (loopWhile_rel _ _ c ?_ loopBound _ _ (vra_mono (vra_map hν init) hge)) fun r1 r2 hr => ?_
      · intro cs1 cs2 hcs
        by_cases hl : cs1.length = init.length
        · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
          exact relM_mono (ihb _ _ hy _ _ (er_bind hν hcs bargs init.length hl)) fun _ _ hr => or_mono hr hle
        · rw [if_neg hl]; exact relM_fail
      · match r1, r2, hr with
        | none, none, _ => exact relM_pure ⟨rfl, vra_refl _ _⟩
        | some vs1, some vs2, hvs =>
          simp only
          by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]; exact ihk _ _ h _ _ (er_bind hν hvs res n hl)
          · rw [if_neg hl]; exact relM_fail
    · cases h
  | red s args bargs body res k ihb ihk =>
    intro T outs h ν1 ν2 hν
    simp only [tchkX] at h
    split at h
    · rename_i hok
      unfold redOK at hok
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
      obtain ⟨⟨⟨⟨⟨hns, ho⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
      have hred : ∀ v c, redRun s.toOp v c = reduceRun s.toOp v c := fun v c => by
        unfold redRun; split
        · rename_i hh; simp_all
        · rfl
      match body, hbody with
      | .pure s' [b0, b1] r 1 (.done .yld [r']), hbody =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
        obtain ⟨⟨⟨⟨hf, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
        subst b0 b1 r'
        obtain ⟨a, rfl⟩ := len1 ha
        have hc : ∀ (fm : FloatModel) (ν : AEnv), ∀ acc x, (fun xs => if xs.length = bargs.length then
            exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
            else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fm (floatKey s'.toOp) acc [x]]) := by
          intro fm ν acc x
          simp only [List.length_cons, List.length_nil, hb, ite_true]
          rw [comb_red fm cx s' _ r hf (by simp_all) ν acc x]
          rfl
        simp only [exec, hred, List.map_cons, List.map_nil]
        refine relM_bind (reduceRun_rel2 fm1 fm2 s.toOp (floatKey s'.toOp) hid _ _ (vr_sim (hν a)) _ _ (hc fm1 ν1) (hc fm2 ν2))
          fun vs1 vs2 hvs => ?_
        by_cases hl : vs1.length = s.outs.length
        · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
          exact ihk _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
        · rw [if_neg hl]; exact relM_fail
    · cases h

theorem runBlocks_relX (fm1 fm2 : FloatModel) (hm : MmaSize fm1) (hm1 : MmaShape fm1) (hm2 : MmaShape fm2) (hs : fm1.strictUB = fm2.strictUB) (K : Kernel)
    (L : Launch) (outs : List Bool) (ht : tchkX K.body (fun _ => false) = some outs) :
    ∀ k, RelM o1 o2 (fun _ _ => True) (runBlocks fm1 K L k) (runBlocks fm2 K L k) := by
  intro k
  induction k with
  | zero => exact relM_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relM_bind ih fun _ _ _ => relM_bind (relM_setBlk (relM_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    refine relM_bind (exec_relX fm1 fm2 hm hm1 hm2 hs _ K.body _ outs ht _ _ fun a => rfl) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    obtain ⟨hc, -⟩ := hr
    simp only at hc
    subst hc
    cases c1 with
    | ret => exact relM_pure trivial
    | next => exact relM_pure trivial
    | _ => exact relM_ub

/-- **Definedness transfers between float models.** If `tchkX` accepts the kernel and its canonical
run under `fm1` completes race-free, the kernel is `Defined` under `fm2`. -/
theorem defined_of_taintX (fm1 fm2 : FloatModel) (hm : MmaSize fm1) (hm1 : MmaShape fm1) (hm2 : MmaShape fm2) (hs : fm1.strictUB = fm2.strictUB) (P : Op)
    (L : Launch) (K : Kernel) (hK : elabKernel P = some K) (outs : List Bool)
    (ht : tchkX K.body (fun _ => false) = some outs)
    (s : HS) (hrun : handle Oracle.canonical (program fm1 P L) L.initState = (.ok (), s))
    (hrf : RaceFree s.trace.toList) : Defined fm2 P L := by
  intro o _
  have hrel : RelM Oracle.canonical o (fun _ _ => True) (program fm1 P L) (program fm2 P L) := by
    simp only [program, hK]
    exact runBlocks_relX fm1 fm2 hm hm1 hm2 hs K L outs ht _
  obtain ⟨a2, s2, h2, -, hs2⟩ := hrel L.initState L.initState (hsr_refl _) () s hrun
  show (handle o (program fm2 P L) L.initState).1 = _ ∧ RaceFree (handle o (program fm2 P L) L.initState).2.trace.toList
  rw [h2]
  exact ⟨rfl, raceFree_strip hs2.tr hrf⟩

end TIV.Meta
