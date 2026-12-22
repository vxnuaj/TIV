import TIV
import TIV.Meta.CrossModel
import TIV.Meta.MemTaint

/-! # Tier K witnesses for real kernels

`decide_cbv` evaluates a real kernel's non-vacuity witness too slowly at 1024 lanes. This module
only steers that evaluation; it changes no definition, so every result elsewhere is unaffected,
and it is imported by Tier K certificates only (not by `TIV`).

* `Array` operations are rewritten to `List` ones (`cbvA_*`): `cbv` evaluates `Array.push`-based
  loops quadratically.
* The float model's helpers are `cbv_opaque`: lane values stay symbolic, which the witness never
  inspects (its success depends on control, addresses and poison, `Meta.exec_rel`).
* The view store loop reads lane `i` by index; `cbvS_storeViewStep` replaces it by a one-pass loop
  over the zipped address and value lists (`svl_range`).
* The view load loop pushes onto an array; `cbvS_loadViewStep` replaces it by a loop that conses onto
  a list and reverses once (`lvl_rev`, from `eff_bind_assoc`).
* The pointer load and store loops read lane `i` of several tiles by index; `cbvS_loadPtrStep` and
  `cbvS_storeStep` replace them by one pass over the zipped lane lists (`trip_range`, `sl_range`).
* `definedTB_of_parts` splits the witness into the taint check and the run, two smaller proofs.

Certificates using it need `-DmaxRecDepth=100000000` on the command line (`set_option` in the file
does not reach `cbv`'s recursion limit). Measurements: `experiments/tier_k/pairs/tierk_witness/`. -/

theorem cbvA_range (n : Nat) : Array.range n = (List.range n).toArray := by apply Array.ext'; simp
theorem cbvA_map {α β} (f : α → β) (l : List α) : l.toArray.map f = (l.map f).toArray := by simp
theorem cbvA_all {α} (p : α → Bool) (l : List α) : l.toArray.all p = l.all p := by simp
theorem cbvA_any {α} (p : α → Bool) (l : List α) : l.toArray.any p = l.any p := by simp
theorem cbvA_size {α} (l : List α) : l.toArray.size = l.length := by simp
theorem cbvA_toList {α} (l : List α) : l.toArray.toList = l := by simp
theorem cbvA_push {α} (l : List α) (x : α) : l.toArray.push x = (l ++ [x]).toArray := by simp
theorem cbvA_foldl {α β} (f : β → α → β) (b : β) (l : List α) : l.toArray.foldl f b = l.foldl f b := by simp
theorem cbvA_zip {α β} (l : List α) (m : List β) : l.toArray.zip m.toArray = (l.zip m).toArray := by simp
theorem cbvA_getBang {α} [Inhabited α] (l : List α) (i : Nat) : l.toArray[i]! = l[i]! := by simp
attribute [cbv_eval] cbvA_range cbvA_map cbvA_all cbvA_any cbvA_size cbvA_toList cbvA_push cbvA_foldl cbvA_zip cbvA_getBang
/-- `Array.append` pushes element by element, quadratic on list-backed arrays: a load's 2,048 trace
events took 20 GB (4 Dec 2026). As one list append it is linear. -/
theorem cbvA_append {α} (l m : List α) : l.toArray ++ m.toArray = (l ++ m).toArray := by simp
attribute [cbv_eval] cbvA_append

/-- `Array.any` and `Array.all` carry `start`/`stop` arguments that `cbv` reduces to literals before a
rewrite can match `(List.toArray l).size`; these forms match any `stop`. -/
theorem cbvA_any0 {α} (p : α → Bool) (l : List α) (n : Nat) : (List.toArray l).any p 0 n = (l.take n).any p := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_iff_exists, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, -, hn, hp⟩
    refine ⟨l[i]'(by simpa using hi), List.mem_take_iff_getElem.mpr ⟨i, by simp at hi ⊢; omega, rfl⟩, by simpa using hp⟩
  · rintro ⟨x, hx, hp⟩
    obtain ⟨j, hm, rfl⟩ := List.mem_take_iff_getElem.mp hx
    exact ⟨j, by simp; omega, Nat.zero_le _, by omega, by simpa using hp⟩
theorem cbvA_all0 {α} (p : α → Bool) (l : List α) (n : Nat) : (List.toArray l).all p 0 n = (l.take n).all p := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_iff_forall, List.all_eq_true]
  constructor
  · intro h x hx
    obtain ⟨j, hm, rfl⟩ := List.mem_take_iff_getElem.mp hx
    have := h j (by simp; omega) ⟨Nat.zero_le _, by omega⟩
    simpa [List.getElem_toArray] using this
  · intro h i hi hr
    simpa using h (l[i]'(by simpa using hi)) (List.mem_take_iff_getElem.mpr ⟨i, by simp at hi ⊢; omega, rfl⟩)
attribute [cbv_eval] cbvA_any0 cbvA_all0

attribute [cbv_opaque] TIV.Sem.execArith TIV.Sem.execCmp TIV.Sem.execArithK TIV.Sem.execCmpK TIV.Sem.encode TIV.Sem.decode
  TIV.Sem.execToInt TIV.Sem.execMma

namespace TIV.Sem

/-- `zip`, padding the second list with `default`. -/
def zipPad {α β} [Inhabited β] : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, [] => (a, default) :: zipPad as []
  | a :: as, b :: bs => (a, b) :: zipPad as bs

/-- The store loop over (address, lane) pairs: one pass, no indexing. -/
def svlZ (e : ElemTy) (deps : List Nat) : List (Option Nat × Lane) → M Unit
  | [] => pure ()
  | (a, l) :: rest => do
    match a with
    | some ad =>
      match l with
      | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
      | .v x => wr ad e x deps
    | none => pure ()
    svlZ e deps rest

theorem svl_map (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat) :
    ∀ is : List Nat, storeViewLanes v addrs e deps is = svlZ e deps (is.map fun i => (addrs[i]!, v.lanes[i]!))
  | [] => rfl
  | i :: is => by
    simp only [storeViewLanes, svlZ, List.map_cons]
    rw [svl_map v addrs e deps is]
    cases addrs[i]! with
    | none => rfl
    | some ad => cases v.lanes[i]! <;> rfl

theorem zipPad_range {α β} [Inhabited α] [Inhabited β] :
    ∀ (l : List α) (m : List β), (List.range l.length).map (fun i => (l[i]!, m[i]!)) = zipPad l m
  | [], _ => rfl
  | a :: as, m => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases m with
    | nil =>
      simp only [zipPad, List.getElem!_cons_zero, List.cons.injEq]
      refine ⟨by simp, ?_⟩
      rw [← zipPad_range as []]
      apply List.map_congr_left; intro i _; simp [List.getElem!_cons_succ]
    | cons b bs =>
      simp only [zipPad, List.getElem!_cons_zero, List.cons.injEq, true_and]
      rw [← zipPad_range as bs]
      apply List.map_congr_left; intro i _; simp [List.getElem!_cons_succ]

theorem svl_range (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat) :
    storeViewLanes v addrs e deps (List.range addrs.size) = svlZ e deps (zipPad addrs.toList v.lanes.toList) := by
  rw [svl_map, ← zipPad_range, Array.length_toList]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Prod.mk.injEq]
  constructor <;> (first | rfl | simp [getElem!_def] | simp [Array.getElem!_eq_getD])

def storeViewStepZ (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps) ← liftM (storeViewPre inb vs idxs ds)
  liftM (viewValOk v addrs)
  let inst ← freshInst
  svlZ pv.tv.elem deps (zipPad addrs.toList v.lanes.toList)
  return [.token (inst :: deps)]

theorem cbvS_storeViewStep (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) :
    storeViewStep inb v vs idxs ds = storeViewStepZ inb v vs idxs ds := by
  simp only [storeViewStep, storeViewStepZ, svl_range]

end TIV.Sem
attribute [cbv_eval] TIV.Sem.cbvS_storeViewStep

namespace TIV.Sem

theorem eff_bind_assoc {α β γ : Type} : ∀ (t : Eff α) (f : α → Eff β) (g : β → Eff γ),
    (t.bind f).bind g = t.bind fun a => (f a).bind g
  | .ret a, f, g => rfl
  | .fail e, f, g => rfl
  | .fresh k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc (k n) f g
  | .read a e d k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc (k n) f g
  | .write a e v d k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc k f g
  | .unspec k, f, g => by simp only [Eff.bind]; congr 1; funext n; exact eff_bind_assoc (k n) f g
  | .order n k, f, g => by simp only [Eff.bind]; congr 1; funext l; exact eff_bind_assoc (k l) f g
  | .setBlk b k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc k f g
  | .tick k, f, g => by simp only [Eff.bind]; congr 1; funext u; exact eff_bind_assoc (k u) f g
  | .attr a k, f, g => by simp only [Eff.bind]; congr 1; exact eff_bind_assoc k f g

/-- One lane of `loadViewLanes`. -/
def lvlStep (e : ElemTy) (pad : Option Nat) (deps : List Nat) (a : Option Nat) : M Lane :=
  match a with
  | some ad => do let r ← rd ad e deps; pure (Lane.v (i1Read e r))
  | none => match pad with
    | some b => pure (Lane.v b)
    | none => do let u ← unspecValue; pure (Lane.v u)

/-- `loadViewLanes` accumulating a reversed list: linear under `cbv`. -/
def lvlR (e : ElemTy) (pad : Option Nat) (deps : List Nat) : List (Option Nat) → List Lane → M (List Lane)
  | [], racc => pure racc
  | a :: as, racc => (lvlStep e pad deps a).bind fun l => lvlR e pad deps as (l :: racc)

theorem lvl_cons (e : ElemTy) (pad : Option Nat) (deps : List Nat) (a : Option Nat) (as : List (Option Nat))
    (acc : Array Lane) :
    loadViewLanes e pad deps (a :: as) acc = (lvlStep e pad deps a).bind fun l => loadViewLanes e pad deps as (acc.push l) := by
  cases a <;> (try cases pad) <;> rfl

theorem lvl_rev (e : ElemTy) (pad : Option Nat) (deps : List Nat) :
    ∀ (as : List (Option Nat)) (racc : List Lane),
      loadViewLanes e pad deps as racc.reverse.toArray = (lvlR e pad deps as racc).bind fun r => pure r.reverse.toArray
  | [], racc => rfl
  | a :: as, racc => by
    rw [lvl_cons]
    simp only [lvlR, eff_bind_assoc]
    congr 1; funext l
    rw [show racc.reverse.toArray.push l = (l :: racc).reverse.toArray by simp]
    exact lvl_rev e pad deps as (l :: racc)

def loadViewStepR (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps, shape, e) ← liftM (loadViewPre oty inb vs idxs ds)
  let inst ← freshInst
  let lanes ← (lvlR pv.tv.elem (paddingBits pv.padding pv.tv.elem) deps addrs.toList []).bind fun r => pure r.reverse.toArray
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

theorem cbvS_loadViewStep (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) :
    loadViewStep oty inb vs idxs ds = loadViewStepR oty inb vs idxs ds := by
  simp only [loadViewStep, loadViewStepR, ← lvl_rev]
  rfl

end TIV.Sem
attribute [cbv_eval] TIV.Sem.cbvS_loadViewStep

namespace TIV.Sem

/-- One lane of `loadPtrLanes`, given the pointer lane, whether it is active, and its padding. -/
def lplStep (pe : ElemTy) (deps : List Nat) (pl : Lane) (act : Bool) (pd : Option Lane) : M Lane :=
  if act then do
    let raw ← rd pl.bits pe deps
    pure (Lane.v (if pe == .int 1 then (if raw != 0 then 1 else 0) else raw))
  else match pd with
    | some l => pure l
    | none => do let u ← unspecValue; pure (Lane.v u)

def lplR (pe : ElemTy) (deps : List Nat) : List (Lane × Bool × Option Lane) → List Lane → M (List Lane)
  | [], racc => pure racc
  | (pl, act, pd) :: xs, racc => (lplStep pe deps pl act pd).bind fun l => lplR pe deps xs (l :: racc)

def tripAt (p : Tile) (m pad : Option Tile) (i : Nat) : Lane × Bool × Option Lane :=
  (p.lanes[i]!, laneActive m i, pad.map (·.lanes[i]!))

theorem lpl_cons (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) (i : Nat) (is : List Nat)
    (acc : Array Lane) :
    loadPtrLanes p m pad pe deps (i :: is) acc =
      (lplStep pe deps p.lanes[i]! (laneActive m i) (pad.map (·.lanes[i]!))).bind
        fun l => loadPtrLanes p m pad pe deps is (acc.push l) := by
  simp only [loadPtrLanes, lplStep]
  cases laneActive m i <;> cases pad <;> rfl

theorem lpl_rev (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ (is : List Nat) (racc : List Lane),
      loadPtrLanes p m pad pe deps is racc.reverse.toArray =
        (lplR pe deps (is.map (tripAt p m pad)) racc).bind fun r => pure r.reverse.toArray
  | [], racc => rfl
  | i :: is, racc => by
    rw [lpl_cons]
    simp only [List.map_cons, tripAt, lplR, eff_bind_assoc]
    congr 1; funext l
    rw [show racc.reverse.toArray.push l = (l :: racc).reverse.toArray by simp]
    exact lpl_rev p m pad pe deps is (l :: racc)

/-- The triples as zipped lists (no indexing). -/
def actL (m : Option Tile) (n : Nat) : List Bool :=
  match m with
  | some t => (t.lanes.toList.map fun l => l.bits % 2 == 1) ++ List.replicate (n - t.lanes.size) false
  | none => List.replicate n true

def padL (pad : Option Tile) (n : Nat) : List (Option Lane) :=
  match pad with
  | some t => (t.lanes.toList.map some) ++ List.replicate (n - t.lanes.size) (some default)
  | none => List.replicate n none

def zip3 {α β γ} : List α → List β → List γ → List (α × β × γ)
  | a :: as, b :: bs, c :: cs => (a, b, c) :: zip3 as bs cs
  | _, _, _ => []

theorem zip3_length {α β γ} : ∀ (a : List α) (b : List β) (c : List γ),
    (zip3 a b c).length = min a.length (min b.length c.length)
  | _ :: as, _ :: bs, _ :: cs => by simp only [zip3, List.length_cons, zip3_length as bs cs]; omega
  | [], _, _ => by simp [zip3]
  | _ :: _, [], _ => by simp [zip3]
  | _ :: _, _ :: _, [] => by simp [zip3]

theorem zip3_getElem {α β γ} : ∀ (a : List α) (b : List β) (c : List γ) (i : Nat) (h : i < (zip3 a b c).length),
    (zip3 a b c)[i] = (a[i]'(by rw [zip3_length] at h; omega), b[i]'(by rw [zip3_length] at h; omega),
      c[i]'(by rw [zip3_length] at h; omega))
  | x :: as, y :: bs, z :: cs, 0, _ => rfl
  | x :: as, y :: bs, z :: cs, i + 1, h => by
    simp only [zip3, List.getElem_cons_succ]
    exact zip3_getElem as bs cs i (by simpa [zip3] using h)
  | [], _, _, _, h => by simp [zip3] at h
  | _ :: _, [], _, _, h => by simp [zip3] at h
  | _ :: _, _ :: _, [], _, h => by simp [zip3] at h

theorem actL_length (m : Option Tile) (n : Nat) : n ≤ (actL m n).length := by
  cases m <;> simp [actL]; omega

theorem padL_length (pad : Option Tile) (n : Nat) : n ≤ (padL pad n).length := by
  cases pad <;> simp [padL]; omega

theorem trip_range (p : Tile) (m pad : Option Tile) :
    (List.range p.lanes.size).map (tripAt p m pad) = zip3 p.lanes.toList (actL m p.lanes.size) (padL pad p.lanes.size) := by
  have ha := actL_length m p.lanes.size
  have hp := padL_length pad p.lanes.size
  apply List.ext_getElem
  · rw [zip3_length]; simp; omega
  · intro i h1 h2
    rw [zip3_getElem]
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, tripAt, Array.getElem_toList, Prod.mk.injEq]
    refine ⟨by simp [getElem!_pos p.lanes i h1], ?_, ?_⟩
    · cases m with
      | none => simp [laneActive, actL]
      | some t =>
        simp only [laneActive, actL]
        by_cases hi : i < t.lanes.size
        · rw [List.getElem_append_left (by simpa using hi)]; simp [getElem!_pos t.lanes i hi]
        · rw [List.getElem_append_right (by simpa using hi)]; simp [getElem!_neg t.lanes i hi]; rfl
    · cases pad with
      | none => simp [padL]
      | some t =>
        simp only [padL, Option.map_some]
        by_cases hi : i < t.lanes.size
        · rw [List.getElem_append_left (by simpa using hi)]; simp [getElem!_pos t.lanes i hi]
        · rw [List.getElem_append_right (by simpa using hi)]; simp [getElem!_neg t.lanes i hi]

theorem lpl_range (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) :
    loadPtrLanes p m pad pe deps (List.range p.lanes.size) #[] =
      (lplR pe deps (zip3 p.lanes.toList (actL m p.lanes.size) (padL pad p.lanes.size)) []).bind
        fun r => pure r.reverse.toArray := by
  rw [show (#[] : Array Lane) = ([] : List Lane).reverse.toArray from rfl, lpl_rev, trip_range]

def loadPtrStepR (oty : Ty) (p : Tile) (ms pads ds : List Val) : M (List Val) := do
  let (m, pad, pe, deps, shape, e) ← liftM (loadPtrPre oty p ms pads ds)
  let inst ← freshInst
  let lanes ← (lplR pe deps (zip3 p.lanes.toList (actL m p.lanes.size) (padL pad p.lanes.size)) []).bind
    fun r => pure r.reverse.toArray
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

theorem cbvS_loadPtrStep (oty : Ty) (p : Tile) (ms pads ds : List Val) :
    loadPtrStep oty p ms pads ds = loadPtrStepR oty p ms pads ds := by
  simp only [loadPtrStep, loadPtrStepR, lpl_range]

/-- One lane of `storeLanes`. -/
def slStep (pe : ElemTy) (deps : List Nat) (pl : Lane) (act : Bool) (vl : Lane) : M Unit :=
  if act then (match vl with
    | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
    | .v x => wr pl.bits pe (if pe == .int 1 then x % 2 else x) deps) else pure ()

def slZ (pe : ElemTy) (deps : List Nat) : List (Lane × Bool × Lane) → M Unit
  | [] => pure ()
  | (pl, act, vl) :: xs => (slStep pe deps pl act vl).bind fun _ => slZ pe deps xs

theorem sl_map (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) :
    ∀ is : List Nat, storeLanes p v m pe deps is =
      slZ pe deps (is.map fun i => (p.lanes[i]!, laneActive m i, v.lanes[i]!))
  | [] => rfl
  | i :: is => by
    simp only [storeLanes, slZ, List.map_cons, slStep, storeLane]
    rw [← sl_map p v m pe deps is]
    cases laneActive m i
    · rfl
    · cases v.lanes[i]! <;> rfl

def vL (v : Tile) (n : Nat) : List Lane := v.lanes.toList ++ List.replicate (n - v.lanes.size) default

theorem vL_length (v : Tile) (n : Nat) : n ≤ (vL v n).length := by simp [vL]; omega

theorem sl_range (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) :
    storeLanes p v m pe deps (List.range p.lanes.size) =
      slZ pe deps (zip3 p.lanes.toList (actL m p.lanes.size) (vL v p.lanes.size)) := by
  rw [sl_map]
  congr 1
  have ha := actL_length m p.lanes.size
  have hv := vL_length v p.lanes.size
  apply List.ext_getElem
  · rw [zip3_length]; simp; omega
  · intro i h1 h2
    rw [zip3_getElem]
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, Prod.mk.injEq]
    refine ⟨by simp [getElem!_pos p.lanes i h1], ?_, ?_⟩
    · cases m with
      | none => simp [laneActive, actL]
      | some t =>
        simp only [laneActive, actL]
        by_cases hi : i < t.lanes.size
        · rw [List.getElem_append_left (by simpa using hi)]; simp [getElem!_pos t.lanes i hi]
        · rw [List.getElem_append_right (by simpa using hi)]; simp [getElem!_neg t.lanes i hi]; rfl
    · simp only [vL]
      by_cases hi : i < v.lanes.size
      · rw [List.getElem_append_left (by simpa using hi)]; simp [getElem!_pos v.lanes i hi]
      · rw [List.getElem_append_right (by simpa using hi)]; simp [getElem!_neg v.lanes i hi]

def storeStepZ (p v : Tile) (ms ds : List Val) : M (List Val) := do
  let (m, pe, deps) ← liftM (storePre p ms ds)
  liftM (storeValOk p v m)
  let inst ← freshInst
  slZ pe deps (zip3 p.lanes.toList (actL m p.lanes.size) (vL v p.lanes.size))
  return [.token (inst :: deps)]

theorem cbvS_storeStep (p v : Tile) (ms ds : List Val) : storeStep p v ms ds = storeStepZ p v ms ds := by
  simp only [storeStep, storeStepZ, sl_range]

end TIV.Sem
attribute [cbv_eval] TIV.Sem.cbvS_loadPtrStep TIV.Sem.cbvS_storeStep


namespace TIV.Sem

/-- `pureStep` itself, under another name (the fallback of `pureStepH`). -/
def pureStepRest (fm : FloatModel) (op : Op) (vals : List Val) : PM (List Val) := do
  let n := op.short
  let outTy (k : Nat) : PM (List Nat × ElemTy) := tyTile (op.outs.getD k (.other "?"))
  match n with
  | "constant" => constStep op
  | "iota" =>
    let (shape, e) ← outTy 0
    return [.tile (mkTile shape e (fun i => .v (mask e.width i)))]
  | "broadcast" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      let src := (c.zip a.shape).map fun (x, d) => if d == 1 then 0 else x
      a.lanes[flatten a.shape src]!)]
  | "reshape" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes }]
  | "permute" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let perm := ((attrV op "permutation").getD "" |>.splitOn ":" |>.getD 1 "" |> numbersIn).map Int.toNat
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      let j := (List.range a.shape.length).map fun d => c[(perm.idxOf d)]!
      a.lanes[flatten a.shape j]!)]
  | "select" =>
    let c ← asTile vals[0]!
    let x ← asTile vals[1]!
    let y ← asTile vals[2]!
    -- select is pure: a poison condition lane yields a poison result lane (MD-2). A single-lane
    -- condition selects an operand whole, which equals the lane-wise result for well-typed programs.
    if c.lanes.size = 1 then
      match c.lanes[0]! with
      | .poison => return [.tile { x with lanes := x.lanes.map fun _ => .poison }]
      | .v b => return [if b % 2 == 1 then vals[1]! else vals[2]!]
    return [.tile { x with lanes := (Array.range x.lanes.size).map fun i =>
      match c.lanes[i]! with
      | .poison => .poison
      | .v b => if b % 2 == 1 then x.lanes[i]! else y.lanes[i]! }]
  | "addi" | "subi" | "muli" | "andi" | "ori" | "xori" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := zipLanes a b (lift2 (intBin n flag w))
    if fm.strictUB && flag != "none" then
      if flagViol lanes (zipLanes a b (lift2 (intBin n "none" w))) then ub s!"{n} overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "mini" | "maxi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x y =>
      let xi := interp sg w x
      let yi := interp sg w y
      .v (if (n == "mini") == (xi ≤ yi) then x else y)) }]
  | "divi" | "remi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    noPoison "a divisor" b
    let sg := isSigned op
    let w := a.elem.width
    let mode := (enumV op "rounding").getD "zero"
    let mut out : Array Lane := #[]
    for i in [0:a.lanes.size] do
      let q := interp sg w b.lanes[i]!.bits
      if q == 0 then ub s!"{n} by zero"
      match a.lanes[i]! with
      | .poison => out := out.push .poison
      | .v x =>
        let p := interp sg w x
        if n == "divi" && sg && p == -(2 ^ (w - 1) : Int) && q == -1 then ub "signed divi overflow"
        let r := if n == "divi" then divRound mode p q else p - p.tdiv q * q
        out := out.push (.v (ofInt w r))
    return [.tile { a with lanes := out }]
  | "cmpi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    let pred := (enumV op "comparison_predicate").getD ""
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := zipLanes a b (lift2 fun x y =>
      .v (if cmpPred pred (interp sg w x) (interp sg w y) then 1 else 0)) }]
  | "exti" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (ofInt e.width (interp sg a.elem.width x))
      | .poison => .poison }]
  | "trunci" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let flag := (enumV op "overflow").getD "none"
    let w := e.width
    let lanes := a.lanes.map (truncLane flag a.elem.width w)
    if fm.strictUB && flag != "none" then
      if flagViol lanes (a.lanes.map (truncLane "none" a.elem.width w)) then ub "trunci overflow (strict_ub)"
    return [.tile { shape, elem := e, lanes }]
  | "offset" =>
    let p ← asTile vals[0]!
    let off ← asTile vals[1]!
    let sz : Int := match p.elem with | .ptr q _ => q.size | _ => 1
    return [.tile { p with lanes := zipLanes p off (lift2 fun a d =>
      let disp := toSigned off.elem.width d * sz
      let r := (a : Int) + disp
      if r < 0 || r ≥ 2 ^ 64 || disp < -(2 ^ 63 : Int) || disp ≥ 2 ^ 63 then .poison else .v r.toNat) }]
  | "assume" =>
    assumeStep ((attrV op "predicate").getD "") vals[0]!
    return [vals[0]!]
  | "make_token" => return [.token []]
  | "join_tokens" => return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  | "make_tensor_view" =>
    let segs := splitSegs (segsOf op) vals
    let base ← asTile (segs.getD 0 [])[0]!
    let b ← scalarBits "a view base" base
    let .tensorView ty := op.outs[0]! | unsup "make_tensor_view type"
    let dyn ← ((segs.getD 1 []) ++ (segs.getD 2 [])).mapM fun v => do
      let t ← asTile v
      let x ← scalarBits "a view shape or stride" t
      pure (interp false t.elem.width x)
    let mut di := 0
    let mut shape : List Nat := []
    for d in ty.dims do
      match d with
      | some s => shape := shape ++ [s]
      | none => shape := shape ++ [(dyn.getD di 0).toNat]; di := di + 1
    let mut strides : List Nat := []
    for d in ty.strides.getD [] do
      match d with
      | some s => strides := strides ++ [s]
      | none => strides := strides ++ [(dyn.getD di 0).toNat]; di := di + 1
    if shape.any (· == 0) || strides.any (· == 0) then ub "tensor_view shape and strides must be strictly positive"
    match mcPack ty with
    | some none => unsup "multicast f16/bf16 tensor view without a unique static unit stride"
    | some (some p) =>
      if b % 4 != 0 || shape.getD p 0 % 2 != 0 ||
          (List.range strides.length).any (fun i => i != p && strides[i]! % 2 != 0) then
        ub "multicast f16/bf16 tensor view: base alignment or packing preconditions violated"
    | none => pure ()
    return [.tview { base := b, elem := ty.elem, shape, strides }]
  | "make_partition_view" | "make_strided_view" | "make_gather_scatter_view" =>
    let .tview tv := vals[0]! | ub "a view of a non-view"
    let .partitionView p := op.outs[0]! | unsup "view type"
    if (n == "make_strided_view") != p.steps.isSome || (n == "make_gather_scatter_view") != p.sparse.isSome then
      unsup "view kind does not match the operation"
    if (p.steps.getD []).any (· == 0) then unsup "zero traversal stride"
    if mcTileOdd p then ub "multicast f16/bf16 view: odd tile extent in the packing dimension"
    let pv : PartitionView := ⟨tv, p.tile, p.dimMap.getD (List.range p.tile.length), p.padding, p.steps.getD [], p.sparse⟩
    return [.pview pv]
  | "get_tensor_shape" =>
    let .tview tv := vals[0]! | ub "get_tensor_shape of a non-view"
    tensorShapeStep tv op.outs
  | "get_index_space_shape" =>
    let .pview pv := vals[0]! | ub "get_index_space_shape of a non-view"
    indexShapeStep pv op.outs
  | "ftof" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (fm.conv a.elem e x) | .poison => .poison }]
  | "itof" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (fm.ofInt e (interp sg a.elem.width x)) | .poison => .poison }]
  | "ftoi" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    let w := e.width
    let (lo, hi) : Int × Int := if sg then (-(2 ^ (w - 1) : Int), (2 ^ (w - 1) : Int) - 1) else (0, (2 ^ w : Int) - 1)
    -- MD-15: NaN, infinity or a value outside the target's range is immediate undefined behavior.
    -- NVIDIA makes using such a result undefined; failing at the conversion is sound for every reading
    -- of "use" (it can only make a kernel less often defined).
    let conv (x : Nat) : Option Nat := match fm.toInt a.elem x with
      | some i => if lo ≤ i && i ≤ hi then some (ofInt w i) else none
      | none => none
    if a.lanes.any (fun l => match l with | .v x => (conv x).isNone | .poison => false) then
      ub "ftoi of NaN, infinity or a value outside the target's range (MD-15)"
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .poison => .poison
      | .v x => .v ((conv x).getD 0) }]
  | "cmpf" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let (shape, e) ← outTy 0
    let pred := (enumV op "comparison_predicate").getD ""
    return [.tile { shape, elem := e, lanes := zipLanes a b (lift2 fun x y => .v (if fm.cmp (cmpKey op pred) a.elem x y then 1 else 0)) }]
  | "mmaf_scaled" =>
    -- MD-15: one more uninterpreted function of the operands, accumulator and block scales
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let c ← asTile vals[2]!
    let sa ← asTile vals[3]!
    let sb ← asTile vals[4]!
    if [a, b, c, sa, sb].any (fun t => t.lanes.any Lane.isPoison) then
      return [.tile { c with lanes := c.lanes.map fun _ => .poison }]
    match a.shape, b.shape, sa.shape with
    | [m, k], [_, nn], [_, ks] =>
      if ks == 0 || k % ks != 0 then unsup "mmaf_scaled scale shape"
      let r := fm.mmaS a.elem sa.elem m k nn ks (a.lanes.map Lane.bits) (b.lanes.map Lane.bits) (c.lanes.map Lane.bits)
        (sa.lanes.map Lane.bits) (sb.lanes.map Lane.bits)
      return [.tile { c with lanes := r.map Lane.v }]
    | _, _, _ => unsup "mmaf_scaled operand shapes"
  | "mmaf" | "mmai" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let c ← asTile vals[2]!
    if [a, b, c].any (fun t => t.lanes.any Lane.isPoison) then
      return [.tile { c with lanes := c.lanes.map fun _ => .poison }]
    match a.shape, b.shape with
    | [m, k], [_, nn] =>
      let r := fm.mma a.elem c.elem m k nn (a.lanes.map Lane.bits) (b.lanes.map Lane.bits) (c.lanes.map Lane.bits)
      return [.tile { c with lanes := r.map Lane.v }]
    | [bt, m, k], [_, _, nn] =>
      let out := (List.range bt).foldl (fun (out : Array Lane) q =>
        let r := fm.mma a.elem c.elem m k nn ((a.lanes.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b.lanes.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c.lanes.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)
        out ++ r.map Lane.v) #[]
      return [.tile { c with lanes := out }]
    | _, _ => unsup "mma operand shapes"
  | "shli" =>
    -- MD-4: a shift amount (read unsigned) at or above the bit width is poison; overflow flags as for muli
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := zipLanes a b (lift2 (shlLane flag w))
    if fm.strictUB && flag != "none" then
      if flagViol lanes (zipLanes a b (lift2 (shlLane "none" w))) then ub "shli overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "shri" =>
    -- MD-4: amount at or above the bit width is poison; `signed` fills with the sign bit
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x amt =>
      if amt ≥ w then .poison
      else if sg then .v (ofInt w (toSigned w x / (2 ^ amt : Int)))
      else .v (x / 2 ^ amt)) }]
  | "extract" =>
    -- subtile number `indices` of shape `outs[0]`; an out-of-range index makes the result poison (Pure op, MD-2)
    let src ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let idxT := (vals.drop 1).map Val.tileD
    let idx := idxT.map fun t => t.lanes[0]!
    let ok := idx.length == shape.length && !(idx.any Lane.isPoison) &&
      (List.range shape.length).all fun d => (idx[d]!.bits + 1) * shape[d]! ≤ src.shape.getD d 0
    return [.tile (mkTile shape e fun i =>
      if !ok then .poison else
      let c := unflatten shape i
      src.lanes[flatten src.shape ((List.range shape.length).map fun d => idx[d]!.bits * shape[d]! + c[d]!)]!)]
  | "insert" =>
    let sub ← asTile vals[0]!
    let dst ← asTile vals[1]!
    let idx := (vals.drop 2).map fun v => v.tileD.lanes[0]!
    let r := dst.shape.length
    let ok := idx.length == r && !(idx.any Lane.isPoison) &&
      (List.range r).all fun d => (idx[d]!.bits + 1) * sub.shape.getD d 0 ≤ dst.shape[d]!
    return [.tile { dst with lanes := (Array.range dst.lanes.size).map fun i =>
      if !ok then .poison else
      let c := unflatten dst.shape i
      let inside := (List.range r).all fun d =>
        idx[d]!.bits * sub.shape[d]! ≤ c[d]! && c[d]! < (idx[d]!.bits + 1) * sub.shape[d]!
      if inside then sub.lanes[flatten sub.shape ((List.range r).map fun d => c[d]! - idx[d]!.bits * sub.shape[d]!)]!
      else dst.lanes[i]! }]
  | "cat" =>
    let x ← asTile vals[0]!
    let y ← asTile vals[1]!
    let (shape, e) ← outTy 0
    let dim := ((attrV op "dim").map numbersIn |>.bind List.head?).getD 0 |>.toNat
    let dx := x.shape.getD dim 0
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      if c[dim]! < dx then x.lanes[flatten x.shape c]!
      else y.lanes[flatten y.shape (c.set dim (c[dim]! - dx))]!)]
  | "fpowi" =>
    let x ← asTile vals[0]!
    let k ← asTile vals[1]!
    return [.tile { x with lanes := zipLanes x k (lift2 fun a b =>
      .v (fm.arith (floatKey op) x.elem [a, ofInt 64 (toSigned k.elem.width b)])) }]
  | "addf" | "subf" | "mulf" | "divf" | "negf" | "absf" | "fma" | "maxf" | "minf" | "exp" | "exp2" | "log"
  | "log2" | "sqrt" | "rsqrt" | "tanh" | "tan" | "sin" | "cos" | "sinh" | "cosh" | "ceil" | "floor" | "atan2"
  | "fpowf" =>
    -- float arithmetic: an uninterpreted function of the operation and lane bits (MD-15)
    return [.tile (floatLanes fm (floatKey op) (vals.map Val.tileD))]
  -- MD-25: no memory events; the result token carries the input token's dependencies. Placed last:
  -- under `decide_cbv`, every case ahead of the view operations makes their dispatch costlier.
  | "memory_fence_alias_tko" | "gdc_wait_tko" | "gdc_launch_dependents_tko" =>
    return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  -- Operations added for the full semantics. Kept after every earlier case (see the note above).
  | "negi" =>
    let a ← asTile vals[0]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := a.lanes.map (negLane flag w)
    if fm.strictUB && flag != "none" then
      if flagViol lanes (a.lanes.map (negLane "none" w)) then ub "negi overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "absi" =>
    -- the input is signed, the result unsigned, so |INT_MIN| = 2^(w-1) fits
    let a ← asTile vals[0]!
    let w := a.elem.width
    return [.tile { a with lanes := a.lanes.map fun l => match l with
      | .v x => .v (toSigned w x).natAbs
      | .poison => .poison }]
  | "mulhii" =>
    -- unsigned only: the high w bits of the 2w-bit product
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x y => .v (x * y / 2 ^ w)) }]
  | "remf" => return [.tile (floatLanes fm (floatKey op) (vals.map Val.tileD))]
  | "bitcast" | "ptr_to_int" | "int_to_ptr" | "ptr_to_ptr" =>
    -- the bits are unchanged; only the element type changes (pointers are 64-bit addresses)
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes }]
  | "pack" =>
    -- MD-27: each element's bytes, least significant first; a poison element gives poison bytes
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let nb := a.elem.size
    return [.tile { shape, elem := e, lanes := a.lanes.toList.flatMap (fun l => (List.range nb).map fun k =>
      match l with
      | .v x => Lane.v (x / 2 ^ (8 * k) % 256)
      | .poison => .poison) |>.toArray }]
  | "unpack" =>
    -- MD-27: inverse of `pack`; an element with a poison byte is poison
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let nb := e.size
    let cnt := a.lanes.size / nb
    return [.tile { shape, elem := e, lanes := (List.range cnt).map (fun j =>
      let bs := (List.range nb).map fun k => a.lanes[j * nb + k]!
      if bs.any Lane.isPoison then Lane.poison
      else Lane.v ((List.range nb).foldl (fun acc k => acc + bs[k]!.bits * 2 ^ (8 * k)) 0)) |>.toArray }]
  | "assert" =>
    -- MD-27: a failed assertion signals the host and execution continues; the signal is outside
    -- the observation (final memory). A poison condition is a non-pure use (MD-2).
    let c ← asTile vals[0]!
    noPoison "an assert condition" c
    return []
  | "print_tko" =>
    -- MD-27: printed output is outside the observation; a token operation with no memory events.
    -- Printed operands are non-pure uses (MD-2).
    for v in vals do
      match v with
      | .tile t => noPoison "a printed operand" t
      | _ => pure ()
    return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  | _ => unsup s!"operation cuda_tile.{n} has no semantics in TIV-Core-13.5"

/-- `pureStep` with the frequent scalar operations dispatched first by `if` on literal equality,
which `cbv` decides directly; the string `match` of `pureStep` costs seconds per call under `cbv`.
The rest is `pureStep`'s own `match`. Equal to `pureStep` (`pureStepH_eq`). -/
def pureStepH (fm : FloatModel) (op : Op) (vals : List Val) : PM (List Val) := do
  let n := op.short
  let outTy (k : Nat) : PM (List Nat × ElemTy) := tyTile (op.outs.getD k (.other "?"))
  if (n == "broadcast") = true then
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      let src := (c.zip a.shape).map fun (x, d) => if d == 1 then 0 else x
      a.lanes[flatten a.shape src]!)]
  else if (n == "reshape") = true then
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes }]
  else if (n == "select") = true then
    let c ← asTile vals[0]!
    let x ← asTile vals[1]!
    let y ← asTile vals[2]!
    -- select is pure: a poison condition lane yields a poison result lane (MD-2). A single-lane
    -- condition selects an operand whole, which equals the lane-wise result for well-typed programs.
    if c.lanes.size = 1 then
      match c.lanes[0]! with
      | .poison => return [.tile { x with lanes := x.lanes.map fun _ => .poison }]
      | .v b => return [if b % 2 == 1 then vals[1]! else vals[2]!]
    return [.tile { x with lanes := (Array.range x.lanes.size).map fun i =>
      match c.lanes[i]! with
      | .poison => .poison
      | .v b => if b % 2 == 1 then x.lanes[i]! else y.lanes[i]! }]
  else if (n == "addi" || n == "subi" || n == "muli" || n == "andi" || n == "ori" || n == "xori") = true then
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := zipLanes a b (lift2 (intBin n flag w))
    if fm.strictUB && flag != "none" then
      if flagViol lanes (zipLanes a b (lift2 (intBin n "none" w))) then ub s!"{n} overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  else if (n == "mini" || n == "maxi") = true then
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x y =>
      let xi := interp sg w x
      let yi := interp sg w y
      .v (if (n == "mini") == (xi ≤ yi) then x else y)) }]
  else if (n == "divi" || n == "remi") = true then
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    noPoison "a divisor" b
    let sg := isSigned op
    let w := a.elem.width
    let mode := (enumV op "rounding").getD "zero"
    let mut out : Array Lane := #[]
    for i in [0:a.lanes.size] do
      let q := interp sg w b.lanes[i]!.bits
      if q == 0 then ub s!"{n} by zero"
      match a.lanes[i]! with
      | .poison => out := out.push .poison
      | .v x =>
        let p := interp sg w x
        if n == "divi" && sg && p == -(2 ^ (w - 1) : Int) && q == -1 then ub "signed divi overflow"
        let r := if n == "divi" then divRound mode p q else p - p.tdiv q * q
        out := out.push (.v (ofInt w r))
    return [.tile { a with lanes := out }]
  else if (n == "cmpi") = true then
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    let pred := (enumV op "comparison_predicate").getD ""
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := zipLanes a b (lift2 fun x y =>
      .v (if cmpPred pred (interp sg w x) (interp sg w y) then 1 else 0)) }]
  else if (n == "exti") = true then
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (ofInt e.width (interp sg a.elem.width x))
      | .poison => .poison }]
  else if (n == "trunci") = true then
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let flag := (enumV op "overflow").getD "none"
    let w := e.width
    let lanes := a.lanes.map (truncLane flag a.elem.width w)
    if fm.strictUB && flag != "none" then
      if flagViol lanes (a.lanes.map (truncLane "none" a.elem.width w)) then ub "trunci overflow (strict_ub)"
    return [.tile { shape, elem := e, lanes }]
  else if (n == "offset") = true then
    let p ← asTile vals[0]!
    let off ← asTile vals[1]!
    let sz : Int := match p.elem with | .ptr q _ => q.size | _ => 1
    return [.tile { p with lanes := zipLanes p off (lift2 fun a d =>
      let disp := toSigned off.elem.width d * sz
      let r := (a : Int) + disp
      if r < 0 || r ≥ 2 ^ 64 || disp < -(2 ^ 63 : Int) || disp ≥ 2 ^ 63 then .poison else .v r.toNat) }]
  else if (n == "assume") = true then
    assumeStep ((attrV op "predicate").getD "") vals[0]!
    return [vals[0]!]
  else if (n == "make_token") = true then
    return [.token []]
  else if (n == "join_tokens") = true then
    return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  else if (n == "make_tensor_view") = true then
    let segs := splitSegs (segsOf op) vals
    let base ← asTile (segs.getD 0 [])[0]!
    let b ← scalarBits "a view base" base
    let .tensorView ty := op.outs[0]! | unsup "make_tensor_view type"
    let dyn ← ((segs.getD 1 []) ++ (segs.getD 2 [])).mapM fun v => do
      let t ← asTile v
      let x ← scalarBits "a view shape or stride" t
      pure (interp false t.elem.width x)
    let mut di := 0
    let mut shape : List Nat := []
    for d in ty.dims do
      match d with
      | some s => shape := shape ++ [s]
      | none => shape := shape ++ [(dyn.getD di 0).toNat]; di := di + 1
    let mut strides : List Nat := []
    for d in ty.strides.getD [] do
      match d with
      | some s => strides := strides ++ [s]
      | none => strides := strides ++ [(dyn.getD di 0).toNat]; di := di + 1
    if shape.any (· == 0) || strides.any (· == 0) then ub "tensor_view shape and strides must be strictly positive"
    match mcPack ty with
    | some none => unsup "multicast f16/bf16 tensor view without a unique static unit stride"
    | some (some p) =>
      if b % 4 != 0 || shape.getD p 0 % 2 != 0 ||
          (List.range strides.length).any (fun i => i != p && strides[i]! % 2 != 0) then
        ub "multicast f16/bf16 tensor view: base alignment or packing preconditions violated"
    | none => pure ()
    return [.tview { base := b, elem := ty.elem, shape, strides }]
  else if (n == "make_partition_view" || n == "make_strided_view" || n == "make_gather_scatter_view") = true then
    let .tview tv := vals[0]! | ub "a view of a non-view"
    let .partitionView p := op.outs[0]! | unsup "view type"
    if (n == "make_strided_view") != p.steps.isSome || (n == "make_gather_scatter_view") != p.sparse.isSome then
      unsup "view kind does not match the operation"
    if (p.steps.getD []).any (· == 0) then unsup "zero traversal stride"
    if mcTileOdd p then ub "multicast f16/bf16 view: odd tile extent in the packing dimension"
    let pv : PartitionView := ⟨tv, p.tile, p.dimMap.getD (List.range p.tile.length), p.padding, p.steps.getD [], p.sparse⟩
    return [.pview pv]
  else if (n == "get_tensor_shape") = true then
    let .tview tv := vals[0]! | ub "get_tensor_shape of a non-view"
    tensorShapeStep tv op.outs
  else if (n == "get_index_space_shape") = true then
    let .pview pv := vals[0]! | ub "get_index_space_shape of a non-view"
    indexShapeStep pv op.outs
  else pureStepRest fm op vals

theorem pureStepH_eq (fm : FloatModel) (op : Op) (vals : List Val) : pureStep fm op vals = pureStepH fm op vals := by
  unfold pureStepH
  by_cases c0 : (op.short == "broadcast") = true
  · rw [if_pos c0]
    have e : op.short = "broadcast" := by simpa using c0
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c0]
  by_cases c1 : (op.short == "reshape") = true
  · rw [if_pos c1]
    have e : op.short = "reshape" := by simpa using c1
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c1]
  by_cases c2 : (op.short == "select") = true
  · rw [if_pos c2]
    have e : op.short = "select" := by simpa using c2
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c2]
  by_cases c3 : (op.short == "addi" || op.short == "subi" || op.short == "muli" || op.short == "andi" || op.short == "ori" || op.short == "xori") = true
  · rw [if_pos c3]
    have e : op.short = "addi" ∨ op.short = "subi" ∨ op.short = "muli" ∨ op.short = "andi" ∨ op.short = "ori" ∨ op.short = "xori" := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using c3
    rcases e with e | e | e | e | e | e <;> simp only [pureStep, e] <;> rfl
  rw [if_neg c3]
  by_cases c4 : (op.short == "mini" || op.short == "maxi") = true
  · rw [if_pos c4]
    have e : op.short = "mini" ∨ op.short = "maxi" := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using c4
    rcases e with e | e <;> simp only [pureStep, e] <;> (try rfl)
  rw [if_neg c4]
  by_cases c5 : (op.short == "divi" || op.short == "remi") = true
  · rw [if_pos c5]
    have e : op.short = "divi" ∨ op.short = "remi" := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using c5
    rcases e with e | e <;> simp only [pureStep, e] <;> (try rfl)
  rw [if_neg c5]
  by_cases c6 : (op.short == "cmpi") = true
  · rw [if_pos c6]
    have e : op.short = "cmpi" := by simpa using c6
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c6]
  by_cases c7 : (op.short == "exti") = true
  · rw [if_pos c7]
    have e : op.short = "exti" := by simpa using c7
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c7]
  by_cases c8 : (op.short == "trunci") = true
  · rw [if_pos c8]
    have e : op.short = "trunci" := by simpa using c8
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c8]
  by_cases c9 : (op.short == "offset") = true
  · rw [if_pos c9]
    have e : op.short = "offset" := by simpa using c9
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c9]
  by_cases c10 : (op.short == "assume") = true
  · rw [if_pos c10]
    have e : op.short = "assume" := by simpa using c10
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c10]
  by_cases c11 : (op.short == "make_token") = true
  · rw [if_pos c11]
    have e : op.short = "make_token" := by simpa using c11
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c11]
  by_cases c12 : (op.short == "join_tokens") = true
  · rw [if_pos c12]
    have e : op.short = "join_tokens" := by simpa using c12
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c12]
  by_cases c13 : (op.short == "make_tensor_view") = true
  · rw [if_pos c13]
    have e : op.short = "make_tensor_view" := by simpa using c13
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c13]
  by_cases c14 : (op.short == "make_partition_view" || op.short == "make_strided_view" || op.short == "make_gather_scatter_view") = true
  · rw [if_pos c14]
    have e : op.short = "make_partition_view" ∨ op.short = "make_strided_view" ∨ op.short = "make_gather_scatter_view" := by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using c14
    rcases e with e | e | e <;> simp only [pureStep, e] <;> (try rfl)
  rw [if_neg c14]
  by_cases c15 : (op.short == "get_tensor_shape") = true
  · rw [if_pos c15]
    have e : op.short = "get_tensor_shape" := by simpa using c15
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c15]
  by_cases c16 : (op.short == "get_index_space_shape") = true
  · rw [if_pos c16]
    have e : op.short = "get_index_space_shape" := by simpa using c16
    simp only [pureStep, e]
    all_goals (try rfl)
  rw [if_neg c16]
  rfl

attribute [cbv_eval] pureStepH_eq

end TIV.Sem

namespace TIV.Meta

open TIV TIV.Sem

/-- The witness in two parts: the taint check and the canonical run with its race check. -/
theorem definedTB_of_parts (fm : FloatModel) (P : Op) (L : Launch)
    (ht : (match elabKernel P with | some K => (tchk K.body (fun _ => false)).isSome | none => false) = true)
    (hr : (match handle Oracle.canonical (program fm P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true) :
    definedTB fm P L = true := by
  unfold definedTB
  split
  · rename_i h; rw [h] at ht; cases ht
  · rename_i K h
    rw [h] at ht
    simp only at ht
    rw [ht, Bool.true_and]
    exact hr

/-- `TIVVerified` with the witness in two parts (Tier K certificates for real kernels). -/
theorem verifiedTB (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (tchk K.body (fun _ => false)).isSome | none => false) = true)
    (hr : (match handle Oracle.canonical (program execModel P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true) :
    TIVVerified P Q C :=
  verifiedC P Q C h L hC (by unfold definedC; rw [definedTB_of_parts execModel P L ht hr, Bool.or_true])

/-- A float model with constant results, evaluated concretely by `cbv` (no `Float` terms). -/
def fmK : FloatModel where
  arith _ _ _ := 0
  cmp _ _ _ _ := false
  conv _ _ _ := 0
  ofInt _ _ := 0
  toInt _ _ := some 0
  mma _ _ m _ n _ _ _ := Array.replicate (m * n) 0

theorem fmK_mmaSize : MmaSize fmK := by
  intro ea ec m k n A B C A' B' C' _ _ _
  simp [fmK]

theorem fmK_mmaShape : MmaShape fmK := by
  intro ea ec m k n A B C
  simp [fmK]

/-- `TIVVerified` with the witness run under `fmK` and transferred to `execModel` by
`defined_of_taintX`: the run's float values are concrete constants, so `cbv` does no float work. -/
theorem verifiedK (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true)
    (hr : (match handle Oracle.canonical (program fmK P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true) :
    TIVVerified P Q C := by
  refine ⟨fun fm => check_refines P Q h fm C, L, hC, ?_⟩
  split at ht
  · rename_i K hK
    obtain ⟨outs, hout⟩ := Option.isSome_iff_exists.mp ht
    split at hr
    · rename_i s hs
      exact defined_of_taintX fmK execModel fmK_mmaSize fmK_mmaShape execModel_mmaShape rfl P L K hK outs hout s hs (raceFreeFast_sound _ hr)
    · cases hr
  · cases ht


/-- **The Tier K certificate with the symbolic witness**: refinement and the taint check by `cbv`, and
the witness run by the symbolic run (`symCheck`, sound by `symCheck_sound`). -/
theorem verifiedSym (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true)
    (hs : symCheck P L = true) : TIVVerified P Q C :=
  verifiedK P Q C h L hC ht (symCheck_sound P L hs)

/-- As `verifiedSym3`, with the elaborated kernel as a literal (`symCheck4_sound`). -/
theorem verifiedSym4 (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (K : Kernel) (hK : elabKernel P = some K) (ht : (tchkX K.body (fun _ => false)).isSome = true)
    (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS) (hg : (L.grid == 1 && decide (k ≤ nStraight K.body)) = true)
    (hA : symPreV Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) k K.body []
      { L.initState with blk := 0 } = some (E1, S1))
    (hB : ((symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
        (dropS k K.body) E1 S1).map fun p =>
          match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false = true) :
    TIVVerified P Q C :=
  verifiedK P Q C h L hC (by rw [hK]; exact ht) (symCheck4_sound P L K k F E1 S1 hK hg hA hB)

/-- As `verifiedSym2`, with the symbolic run split after `k` straight-line nodes (`symCheck3_sound`). -/
theorem verifiedSym3 (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true)
    (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS)
    (hA : (match elabKernel P with
      | some K => symPreV Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) k K.body []
          { L.initState with blk := 0 }
      | none => none) = some (E1, S1))
    (hB : (match elabKernel P with
      | some K =>
        if (L.grid == 1 && decide (k ≤ nStraight K.body)) = true then
          match symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
              (dropS k K.body) E1 S1 with
          | some (c, _, s) => (match c with | .ret | .next => raceFreeFast s.trace.toList | _ => false)
          | none => false
        else false
      | none => false) = true) : TIVVerified P Q C :=
  verifiedK P Q C h L hC ht (symCheck3_sound P L k F E1 S1 hA hB)

/-- As `verifiedSym`, with the symbolic run of the whole kernel body (`if`, `for`). -/
theorem verifiedSym2 (fuel : Nat) (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true)
    (hs : symCheck2 fuel P L = true) : TIVVerified P Q C :=
  verifiedK P Q C h L hC ht (symCheck2_sound fuel P L hs)


/-! ### Certificates with untainted loads (memory-level taint, `MT.defined_of_taintW`) -/

theorem run_of_execQ (Q : HS → Bool) (fm : FloatModel) (P : Op) (L : Launch) (K : Kernel) (hK : elabKernel P = some K)
    (hg : L.grid = 1)
    (h : (match handle Oracle.canonical (exec fm { blk := 0, grid := 1 } K.body
        (bindN (fun _ => default) 0 (paramVals K L))) { L.initState with blk := 0 } with
      | (.ok (c, _), s) => (match c with | .ret | .next => Q s | _ => false)
      | _ => false) = true) :
    (match handle Oracle.canonical (program fm P L) L.initState with
      | (.ok (), s) => Q s | _ => false) = true := by
  revert h
  cases hx : handle Oracle.canonical (exec fm { blk := 0, grid := 1 } K.body
      (bindN (fun _ => default) 0 (paramVals K L))) { L.initState with blk := 0 } with
  | mk r s =>
    cases r with
    | error e => intro h; cases h
    | ok a =>
      obtain ⟨c, vs⟩ := a
      intro h
      simp only [program, hK, hg, runBlocks, handle_bind]
      simp only [pure, handle]
      rw [hx]
      cases c <;> simp_all [handle, pure, liftM, handle_lift]

theorem symCheckQ_sound (Q : HS → Bool) (P : Op) (L : Launch) (K : Kernel) (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS)
    (hK : elabKernel P = some K) (hg : (L.grid == 1 && decide (k ≤ nStraight K.body)) = true)
    (hA : symPreV Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) k K.body []
      { L.initState with blk := 0 } = some (E1, S1))
    (hB : ((symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
        (dropS k K.body) E1 S1).map fun p =>
          match p.1 with | .ret | .next => Q p.2.2 | _ => false).getD false = true) :
    (match handle Oracle.canonical (program fmZ P L) L.initState with
      | (.ok (), s) => Q s | _ => false) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  cases hs : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
      (dropS k K.body) E1 S1 with
  | none => rw [hs] at hB; cases hB
  | some pr =>
    obtain ⟨c, vs, s'⟩ := pr
    rw [hs] at hB
    simp only [Option.map_some, Option.getD_some] at hB
    apply run_of_execQ Q fmZ P L K hK hg.1
    have hfull : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
        (F + k) K.body [] { L.initState with blk := 0 } = some (c, vs, s') := by
      rw [symExec_pre _ _ _ k K.body [] _ F hg.2, hA]; exact hs
    have := symExec_sound Oracle.canonical (fun _ => rfl) { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
      (F + k) K.body [] { L.initState with blk := 0 } c vs s' hfull
    rw [show envOf (bindN (fun _ => default) 0 (paramVals K L)) (denE []) =
      bindN (fun _ => default) 0 (paramVals K L) from rfl] at this
    rw [this]
    exact hB

/-- The final check of a witness run for `defined_of_taintW`: race-free, no read after a write to the
same address, no unspecified value, no reduction. -/
def finW (s : HS) : Bool :=
  raceFreeFast s.trace.toList && MT.noRAWB s.trace.toList [] && s.nunspec == 0 && s.nreduce == 0

theorem verifiedKW (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (ht : (match elabKernel P with | some K => (MT.tchkW K.body (fun _ => false)).isSome | none => false) = true)
    (hr : (match handle Oracle.canonical (program fmK P L) L.initState with
      | (.ok (), s) => finW s | _ => false) = true) :
    TIVVerified P Q C := by
  refine ⟨fun fm => check_refines P Q h fm C, L, hC, ?_⟩
  split at ht
  · rename_i K hK
    obtain ⟨outs, hout⟩ := Option.isSome_iff_exists.mp ht
    split at hr
    · rename_i s hs
      simp only [finW, Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨⟨⟨hrf, hraw⟩, hun⟩, hred⟩ := hr
      exact MT.defined_of_taintW fmK execModel fmK_mmaSize fmK_mmaShape execModel_mmaShape rfl P L K hK outs hout s hs
        ⟨hraw, hun, hred⟩ (raceFreeFast_sound _ hrf)
    · cases hr
  · cases ht

/-- As `verifiedSym4`, with loads untainted (`MT.tchkW`) and the witness run's final check `finW`. -/
theorem verifiedSymW (P Q : Op) (C : Launch → Prop) (h : Check.check P Q = true) (L : Launch) (hC : C L)
    (K : Kernel) (hK : elabKernel P = some K) (ht : (MT.tchkW K.body (fun _ => false)).isSome = true)
    (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS) (hg : (L.grid == 1 && decide (k ≤ nStraight K.body)) = true)
    (hA : symPreV Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) k K.body []
      { L.initState with blk := 0 } = some (E1, S1))
    (hB : ((symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
        (dropS k K.body) E1 S1).map fun p =>
          match p.1 with | .ret | .next => finW p.2.2 | _ => false).getD false = true) :
    TIVVerified P Q C :=
  verifiedKW P Q C h L hC (by rw [hK]; exact ht) (symCheckQ_sound finW P L K k F E1 S1 hK hg hA hB)

end TIV.Meta
