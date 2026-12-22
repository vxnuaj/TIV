import TIV.Meta.SymRun

/-! # Symbolic view accesses

A view tile's in-bounds lanes form a box in tile coordinates. These lemmas let the symbolic run visit
only that box, enumerated row-major (`box`), instead of every lane of the tile. -/

namespace TIV.Meta

open TIV TIV.Sem

theorem foldl_mul_eq (l : List Nat) (a : Nat) : l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih (a * x), ih (1 * x)]; simp [Nat.mul_assoc]

theorem numel_cons (d : Nat) (ds : List Nat) : numel (d :: ds) = d * numel ds := by
  simp only [numel, List.foldl_cons]; rw [foldl_mul_eq]; simp

/-- The second component of `unflatten`'s fold: the quotient by the size. -/
theorem unflatten_fold (ds : List Nat) (i : Nat) :
    (ds.foldr (fun d (acc : List Nat × Nat) => ((acc.2 % d) :: acc.1, acc.2 / d)) ([], i)) = (unflatten ds i, i / numel ds) := by
  induction ds with
  | nil => simp [unflatten, numel]
  | cons d ds ih =>
    simp only [List.foldr_cons, unflatten] at ih ⊢
    rw [ih, numel_cons, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem unflatten_cons' (d : Nat) (ds : List Nat) (i : Nat) :
    unflatten (d :: ds) i = (i / numel ds % d) :: unflatten ds i := by
  have := unflatten_fold ds i
  simp only [unflatten, List.foldr_cons] at this ⊢
  rw [this]

theorem unflatten_period : ∀ (ds : List Nat) (x q : Nat), unflatten ds (x + numel ds * q) = unflatten ds x
  | [], x, q => by simp [unflatten]
  | d :: ds, x, q => by
    rw [unflatten_cons', unflatten_cons', numel_cons,
      show d * numel ds * q = numel ds * (d * q) by rw [Nat.mul_comm d, Nat.mul_assoc], unflatten_period ds x (d * q)]
    congr 1
    rcases Nat.eq_zero_or_pos (numel ds) with h | h
    · simp [h]
    · rw [Nat.add_mul_div_left _ _ h, Nat.add_mul_mod_self_left]

/-- Row-major decomposition: lane `a * N + b` of `d :: ds` (with `N = numel ds`, `b < N`, `a < d`). -/
theorem unflatten_row (d : Nat) (ds : List Nat) (a b : Nat) (ha : a < d) (hb : b < numel ds) :
    unflatten (d :: ds) (a * numel ds + b) = a :: unflatten ds b := by
  rw [unflatten_cons', Nat.add_comm, Nat.mul_comm, unflatten_period]
  congr 1
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add, Nat.mod_eq_of_lt ha]

/-- Componentwise `<`. -/
def allLt : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, l :: ls => decide (c < l) && allLt cs ls
  | _, _ => false

/-- The lanes of a tile of shape `T` whose coordinates are below `L`, in row-major order. -/
def box : List Nat → List Nat → List Nat
  | [], _ => [0]
  | d :: ds, l :: ls => (List.range (min d l)).flatMap fun a => (box ds ls).map (a * numel ds + ·)
  | _ :: _, [] => []

theorem flatMap_congr' {α β} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons]; rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem range_mul (d N : Nat) : List.range (d * N) = (List.range d).flatMap fun a => (List.range N).map (a * N + ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp

theorem flatMap_prefix (d l : Nat) (X : Nat → List Nat) :
    (List.range d).flatMap (fun a => if a < l then X a else []) = (List.range (min d l)).flatMap X := by
  have hr : List.range d = List.range (min d l) ++ (List.range (d - min d l)).map (min d l + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hr, List.flatMap_append]
  have h2 : ((List.range (d - min d l)).map (min d l + ·)).flatMap (fun a => if a < l then X a else []) = [] := by
    simp only [List.flatMap_eq_nil_iff, List.mem_map, List.mem_range]
    rintro _ ⟨j, hj, rfl⟩
    rw [if_neg (by omega)]
  rw [h2, List.append_nil]
  apply flatMap_congr'
  intro a ha
  simp only [List.mem_range] at ha
  rw [if_pos (by omega)]

/-- **The in-box lanes of a tile, in order, are `box`.** -/
theorem filter_box : ∀ (T L : List Nat), L.length = T.length →
    (List.range (numel T)).filter (fun i => allLt (unflatten T i) L) = box T L
  | [], [], _ => by simp [numel, unflatten, allLt, box]
  | d :: ds, l :: ls, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [numel_cons, range_mul, List.filter_flatMap]
    simp only [box]
    rw [← flatMap_prefix d l]
    apply flatMap_congr'
    intro a ha
    simp only [List.mem_range] at ha
    rw [List.filter_map]
    have : ((fun i => allLt (unflatten (d :: ds) i) (l :: ls)) ∘ (a * numel ds + ·)) =
        fun b => if b < numel ds then decide (a < l) && allLt (unflatten ds b) ls
          else allLt (unflatten (d :: ds) (a * numel ds + b)) (l :: ls) := by
      funext b; simp only [Function.comp]; split
      · next hb => rw [unflatten_row d ds a b ha hb]; rfl
      · rfl
    rw [List.filter_congr (p := ((fun i => allLt (unflatten (d :: ds) i) (l :: ls)) ∘ (a * numel ds + ·)))
      (q := fun b => decide (a < l) && allLt (unflatten ds b) ls) (fun b hb => by
        simp only [List.mem_range] at hb; rw [this]; simp only [if_pos hb])]
    by_cases hal : a < l
    · simp only [hal, decide_true, Bool.true_and, if_true]
      rw [filter_box ds ls hl]
    · simp only [hal, decide_false, Bool.false_and, if_false]; simp
  | d :: ds, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl

theorem length_unflatten : ∀ (T : List Nat) (i : Nat), (unflatten T i).length = T.length
  | [], _ => by simp [unflatten]
  | d :: ds, i => by rw [unflatten_cons']; simp [length_unflatten ds i]

theorem allLt_iff : ∀ (c L : List Nat), allLt c L = true ↔ c.length = L.length ∧ ∀ k < c.length, c[k]! < L[k]!
  | [], [] => by simp [allLt]
  | [], _ :: _ => by simp [allLt]
  | _ :: _, [] => by simp [allLt]
  | x :: xs, l :: ls => by
    simp only [allLt, Bool.and_eq_true, decide_eq_true_eq, allLt_iff xs ls, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun k hk => ?_⟩
      cases k with
      | zero => simpa using h1
      | succ k => simpa using h3 k (by omega)
    · rintro ⟨h2, h3⟩
      refine ⟨by simpa using h3 0 (by omega), h2, fun k hk => by simpa using h3 (k + 1) (by omega)⟩

theorem find_congr {α} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.find?_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem find_range_eq (r k : Nat) (hk : k < r) : (List.range r).find? (fun d => d == k) = some k := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : k < r
    · rw [ih h]; rfl
    · have hkr : k = r := by omega
      subst hkr
      rw [List.find?_eq_none.mpr (fun x hx => by simp at hx; simp; omega)]
      simp

/-- The address of lane `i` of a (non-sparse) view tile, as `viewAddrs` computes it. -/
def vAddr (pv : PartitionView) (idx : List Nat) (i : Nat) : Option Nat :=
  let tv := pv.tv
  let r := pv.tile.length
  let c := unflatten pv.tile i
  let tcoord := (List.range tv.shape.length).map fun k =>
    match (List.range r).find? (fun d => pv.dimMap[d]! == k) with
    | some d => idx[d]! * viewStep pv d + c[d]!
    | none => 0
  if (tcoord.zip tv.shape).all (fun (x, s) => x < s) then
    some (tv.base + (tcoord.zip tv.strides).foldl (fun acc (x, st) => acc + x * st) 0 * tv.elem.size)
  else none

/-- The in-bounds extent of a view tile along each dimension. -/
def vLims (pv : PartitionView) (idx : List Nat) : List Nat :=
  (List.range pv.tile.length).map fun d => pv.tv.shape[pv.dimMap[d]!]! - idx[d]! * viewStep pv d

/-- `m` is a permutation of `0 .. r-1`: length `r`, onto, one-to-one (checked for the small ranks of views). -/
def permB (m : List Nat) (r : Nat) : Bool :=
  m.length == r && (List.range r).all (fun k => (List.range r).any fun d => m[d]! == k) &&
    (List.range r).all (fun d1 => (List.range r).all fun d2 => m[d1]! != m[d2]! || d1 == d2) &&
    (List.range r).all (fun d => decide (m[d]! < r))

theorem all_zip_range (r : Nat) (F : Nat → Nat) (S : List Nat) (hS : S.length = r) :
    (((List.range r).map F).zip S).all (fun (x, s) => decide (x < s)) = true ↔ ∀ k < r, F k < S[k]! := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have hm : (F k, S[k]!) ∈ ((List.range r).map F).zip S := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp [hS, hk], ?_⟩
      simp [List.getElem_zip, getElem!_pos S k (by omega)]
    simpa using h _ hm
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_map, List.length_range, hS, Nat.min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, decide_eq_true_eq]
    have := h k hk
    rwa [getElem!_pos S k (by omega)] at this

/-- **Which lanes of a view tile have an address** (the dimension map a permutation). -/
theorem vAddr_isSome (pv : PartitionView) (idx : List Nat) (i : Nat)
    (hd : permB pv.dimMap pv.tile.length = true) (hs : pv.tv.shape.length = pv.tile.length) :
    (vAddr pv idx i).isSome = allLt (unflatten pv.tile i) (vLims pv idx) := by
  simp only [permB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨⟨_, hon⟩, hinj⟩, hlt⟩ := hd
  have inj : ∀ d1 < pv.tile.length, ∀ d2 < pv.tile.length, pv.dimMap[d1]! = pv.dimMap[d2]! → d1 = d2 := by
    intro d1 h1 d2 h2 he
    rcases hinj d1 h1 d2 h2 with h | h
    · exact absurd he h
    · exact h
  -- the `find?` in `vAddr` returns the preimage of `k`
  have hfind : ∀ k < pv.tile.length, ∃ d, d < pv.tile.length ∧ pv.dimMap[d]! = k ∧
      (List.range pv.tile.length).find? (fun d => pv.dimMap[d]! == k) = some d := by
    intro k hk
    cases hf : (List.range pv.tile.length).find? (fun d => pv.dimMap[d]! == k) with
    | none =>
      obtain ⟨d, hd1, hd2⟩ := hon k hk
      have := List.find?_eq_none.mp hf d (List.mem_range.mpr hd1)
      simp [hd2] at this
    | some d =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      exact ⟨d, List.mem_range.mp hm, hp, rfl⟩
  let F : Nat → Nat := fun k =>
    match (List.range pv.tile.length).find? (fun d => pv.dimMap[d]! == k) with
    | some d => idx[d]! * viewStep pv d + (unflatten pv.tile i)[d]!
    | none => 0
  have hmap : ((List.range pv.tv.shape.length).map fun k =>
      match (List.range pv.tile.length).find? (fun d => pv.dimMap[d]! == k) with
      | some d => idx[d]! * viewStep pv d + (unflatten pv.tile i)[d]!
      | none => 0) = (List.range pv.tile.length).map F := by rw [hs]
  simp only [vAddr]
  rw [hmap]
  apply Bool.eq_iff_iff.mpr
  rw [allLt_iff, length_unflatten]
  simp only [vLims, List.length_map, List.length_range, true_and]
  have hiff : (∀ k < pv.tile.length, F k < pv.tv.shape[k]!) ↔
      ∀ d < pv.tile.length, idx[d]! * viewStep pv d + (unflatten pv.tile i)[d]! < pv.tv.shape[pv.dimMap[d]!]! := by
    constructor
    · intro h d hd
      have hk := hlt d hd
      obtain ⟨d', hd', he, hf⟩ := hfind _ hk
      have := h _ hk
      simp only [F, hf] at this
      rwa [inj d' hd' d hd he] at this
    · intro h k hk
      obtain ⟨d, hd', he, hf⟩ := hfind k hk
      simp only [F, hf]
      have := h d hd'
      rwa [he] at this
  split
  · next hc =>
    simp only [Option.isSome_some, true_iff]
    intro k hk
    have := hiff.mp ((all_zip_range _ _ pv.tv.shape hs).mp hc) k hk
    rw [getElem!_pos ((List.range pv.tile.length).map _) k (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    omega
  · next hc =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro h
    apply hc
    apply (all_zip_range _ _ pv.tv.shape hs).mpr
    apply hiff.mpr
    intro k hk
    have := h k hk
    rw [getElem!_pos ((List.range pv.tile.length).map _) k (by simpa using hk)] at this
    simp only [List.getElem_map, List.getElem_range] at this
    omega

/-- The bounds checks of `viewAddrs` (non-sparse views). -/
def viewChk (pv : PartitionView) (idx : List Nat) (inb : List Bool) : PM Unit := do
  let tv := pv.tv
  let r := pv.tile.length
  for d in [0:r] do
    let dim := tv.shape[pv.dimMap[d]!]!
    let space := (dim + viewStep pv d - 1) / viewStep pv d
    if idx[d]! ≥ space then ub "partition view index outside the index space"
    if inb.getD d false && idx[d]! * viewStep pv d + pv.tile[d]! > dim then ub "inbounds guarantee violated"

theorem viewAddrs_eq (pv : PartitionView) (idx : List Nat) (inb : List Bool) (h : pv.sparse = none) :
    viewAddrs pv idx inb = (viewChk pv idx inb >>= fun _ => pure ((Array.range (numel pv.tile)).map (vAddr pv idx))) := by
  simp only [viewAddrs, h, viewChk, vAddr, bind_assoc, pure_bind]
  rfl

/-- `storeViewLanes` with the value and address arrays given as functions. -/
def storeViewLanesF (vf : Nat → Lane) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: is => do
    match g i with
    | some ad =>
      match vf i with
      | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
      | .v x => wr ad e x deps
    | none => pure ()
    storeViewLanesF vf g e deps is

theorem svl_congr (v : Tile) (addrs : Array (Option Nat)) (vf : Nat → Lane) (g : Nat → Option Nat) (e : ElemTy)
    (deps : List Nat) : ∀ (L : List Nat), (∀ i ∈ L, v.lanes[i]! = vf i ∧ addrs[i]! = g i) →
      storeViewLanes v addrs e deps L = storeViewLanesF vf g e deps L
  | [], _ => rfl
  | i :: is, h => by
    obtain ⟨h1, h2⟩ := h i (by simp)
    simp only [storeViewLanes, storeViewLanesF, h1, h2]
    rw [svl_congr v addrs vf g e deps is (fun j hj => h j (by simp [hj]))]
    cases g i with
    | none => rfl
    | some ad => cases vf i <;> rfl

theorem svlF_filter (vf : Nat → Lane) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat), storeViewLanesF vf g e deps L = storeViewLanesF vf g e deps (L.filter fun i => (g i).isSome)
  | [] => rfl
  | i :: is => by
    cases hg : g i with
    | none =>
      simp only [storeViewLanesF, hg, List.filter_cons, Option.isSome_none, Bool.false_eq_true, if_false]
      exact svlF_filter vf g e deps is
    | some ad =>
      simp only [storeViewLanesF, hg, List.filter_cons, Option.isSome_some, if_true]
      rw [svlF_filter vf g e deps is]

theorem vaddrs_get (pv : PartitionView) (idx : List Nat) (i : Nat) (hi : i < numel pv.tile) :
    ((Array.range (numel pv.tile)).map (vAddr pv idx))[i]! = vAddr pv idx i := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp

/-- **A view store of a poison-free symbolic tile**: only the lanes of the in-bounds box are visited. -/
theorem storeViewStep_sym (o : Oracle) (inb : Nat → List Bool) (t : STile) (pv : PartitionView)
    (idxs ds : List Val) (idx : List Nat) (s : HS)
    (hsp : pv.sparse = none) (hd : permB pv.dimMap pv.tile.length = true) (hs : pv.tv.shape.length = pv.tile.length)
    (hn : numel t.shape = numel pv.tile) (hnp : t.f.noPoison = true)
    (hidx : viewIdx pv idxs = .ok idx) (hchk : viewChk pv idx (inb idx.length) = .ok ()) :
    handle o (storeViewStep inb t.den [.pview pv] idxs ds) s =
      match handle o (storeViewLanesF t.f.eval (vAddr pv idx) pv.tv.elem (tokenDeps ds) (box pv.tile (vLims pv idx)))
          s.fresh with
      | (.ok _, s') => (.ok [.token (s.next :: tokenDeps ds)], s')
      | (.error e, s') => (.error e, s') := by
  have hpre : storeViewPre inb [.pview pv] idxs ds =
      .ok (pv, (Array.range (numel pv.tile)).map (vAddr pv idx), tokenDeps ds) := by
    have hva : viewAddrs pv idx (inb idx.length) = .ok ((Array.range (numel pv.tile)).map (vAddr pv idx)) := by
      rw [viewAddrs_eq pv idx _ hsp, hchk]; rfl
    simp only [storeViewPre, List.getElem!_cons_zero, hidx]
    show (viewAddrs pv idx (inb idx.length) >>= fun addrs => pure (pv, addrs, tokenDeps ds)) = _
    rw [hva]; rfl
  have hok : viewValOk t.den ((Array.range (numel pv.tile)).map (vAddr pv idx)) = .ok () := by
    simp only [viewValOk]
    rw [if_neg]
    · rfl
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, not_exists, not_and, Array.size_map,
        Array.size_range]
      intro i hi _
      rw [den_get t i (by omega)]
      simp [eval_noPoison t.f hnp i]
  simp only [storeViewStep, handle_bind, hpre, handle_lift, hok]
  rw [show handle o freshInst s = (.ok s.next, s.fresh) from rfl]
  simp only [Array.size_map, Array.size_range]
  rw [svl_congr t.den _ t.f.eval (vAddr pv idx) pv.tv.elem (tokenDeps ds) (List.range (numel pv.tile)) (fun i hi => by
      simp only [List.mem_range] at hi
      exact ⟨den_get t i (by omega), vaddrs_get pv idx i hi⟩),
    svlF_filter]
  rw [List.filter_congr (q := fun i => allLt (unflatten pv.tile i) (vLims pv idx))
      (fun i _ => vAddr_isSome pv idx i hd hs),
    filter_box pv.tile (vLims pv idx) (by simp [vLims])]
  cases hr : handle o (storeViewLanesF t.f.eval (vAddr pv idx) pv.tv.elem (tokenDeps ds) (box pv.tile (vLims pv idx)))
      s.fresh with
  | mk r s1 => cases r <;> rfl

/-! ### View stores in the symbolic run -/

theorem splitSegs_11kd {α} (a b : α) (rest : List α) (k : Nat) :
    splitSegs [1, 1, k, (rest.drop k).length] (a :: b :: rest) = [[a], [b], rest.take k, rest.drop k] := by
  simp [splitSegs, List.foldl]
  exact List.take_of_length_le (by simp)

theorem memStep_storeView (fm : FloatModel) (op : Op) (vals : List Val) (h1 : op.short = "store_view_tko")
    (hw : isWeakOp op = true) :
    memStep fm op vals = storeViewStep (inboundsOf op) ((splitSegs (segsOf op) vals).getD 0 [])[0]!.tileD
      ((splitSegs (segsOf op) vals).getD 1 []) ((splitSegs (segsOf op) vals).getD 2 [])
      ((splitSegs (segsOf op) vals).getD 3 []) := by
  simp only [memStep, h1, hw, if_true]

def okB {ε α} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

theorem okB_unit {ε} (x : Except ε Unit) (h : okB x = true) : x = .ok () := by
  cases x with
  | ok u => rfl
  | error e => simp [okB] at h

/-- The shape of an allocation that `access` reads. -/
def allocShape (a : Alloc) : Nat × ElemTy × Nat × Bool := (a.base, a.elem, a.data.size, a.writable)

/-- `access` succeeds, decided on a table of allocation shapes (computed once per operation). -/
def okT (addr : Nat) (elem : ElemTy) (w : Bool) : List (Nat × ElemTy × Nat × Bool) → Bool
  | [] => false
  | (b, el, n, wr) :: t =>
    if b ≤ addr && addr < b + n * el.size then
      !(el != elem) && !((addr - b) % el.size != 0) && !(w && !wr)
    else okT addr elem w t

theorem okT_access (addr : Nat) (elem : ElemTy) (w : Bool) :
    ∀ (as : List Alloc), okT addr elem w (as.map allocShape) = true → accessL addr elem w as = none
  | [], h => by simp [okT] at h
  | a :: as, h => by
    simp only [List.map_cons, allocShape, okT] at h
    simp only [accessL]
    split
    · next hin =>
      rw [if_pos hin] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3])]
    · next hin => rw [if_neg hin] at h; exact okT_access addr elem w as h

/-! ### Batched writes -/

/-- A write event from its small parts. -/
def mkEvW (blk inst : Nat) (dps : List Nat) (a : MemAttr) (ad v : Nat) : Event :=
  { blk, inst, kind := .write, addr := ad, val := v, deps := dps, ord := a.ord, scope := a.scope, rmw := a.rmw }

/-- The (address, value) pairs that `storeViewLanesF` writes. -/
def wrPairs (vf : Nat → Lane) (g : Nat → Option Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | i :: is => match g i with
    | some ad => (ad, (vf i).bits) :: wrPairs vf g is
    | none => wrPairs vf g is

/-- The state after writing `ps` in order (as `pushWrite`, with no pending access attribute). -/
def wrState (s : HS) (ps : List (Nat × Nat)) (deps : List Nat) : HS :=
  { s with
    mem := ps.foldl (fun m p => m.insert p.1 p.2) s.mem
    trace := s.trace ++ (ps.map fun p => s.event .write p.1 p.2 deps).toArray }

/-- **Batched writes**: with no pending access attribute, accessible addresses (decided on the shape
table) and poison-free values, `storeViewLanesF` inserts its pairs and appends its events. -/
theorem svlF_batch (o : Oracle) (vf : Nat → Lane) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (s : HS), s.attr = {} →
      (L.all fun i => match g i with
        | some ad => okT ad e true (s.allocs.toList.map allocShape) && !(vf i).isPoison
        | none => true) = true →
      handle o (storeViewLanesF vf g e deps L) s =
        (.ok (), wrState s (wrPairs vf g L) deps)
  | [], s, _, _ => by simp [storeViewLanesF, wrPairs, wrState, pure, handle]
  | i :: is, s, ha, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hi, hrest⟩ := hok
    cases hg : g i with
    | none =>
      rw [hg] at hi
      simp only [storeViewLanesF, hg, wrPairs]
      exact svlF_batch o vf g e deps is s ha hrest
    | some ad =>
      rw [hg] at hi
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨hacc, hnp⟩ := hi
      cases hv : vf i with
      | poison => rw [hv] at hnp; cases hnp
      | v x =>
        simp only [storeViewLanesF, hg, hv, wr, wrPairs, Lane.bits]
        rw [show handle o (Eff.write ad e x deps (Eff.ret ()) >>= fun _ => storeViewLanesF vf g e deps is) s =
            match access s.allocs ad e true with
            | some err => (.error err, s)
            | none => handle o (storeViewLanesF vf g e deps is) (s.pushWrite ad x deps) from rfl]
        rw [show access s.allocs ad e true = none from okT_access ad e true _ hacc]
        simp only
        have hs' : s.pushWrite ad x deps = { s with mem := s.mem.insert ad x, trace := s.trace.push (s.event .write ad x deps) } := by
          simp only [HS.pushWrite, ha]
        rw [hs']
        have ih := svlF_batch o vf g e deps is { s with mem := s.mem.insert ad x, trace := s.trace.push (s.event .write ad x deps) }
          ha (by simpa using hrest)
        have hevs : ∀ a' v', ({ s with mem := s.mem.insert ad x, trace := s.trace.push (s.event .write ad x deps) } : HS).event .write a' v' deps =
            s.event .write a' v' deps := fun _ _ => rfl
        rw [ih]
        simp only [wrState, List.foldl_cons, List.map_cons, hevs]
        congr 2
        rw [← Array.toList_inj]; simp

/-- The batched-write conditions, with the shape table as an argument (evaluated once by `cbv`). -/
def wrOK (tbl : List (Nat × ElemTy × Nat × Bool)) (vf : Nat → Lane) (g : Nat → Option Nat) (e : ElemTy)
    (L : List Nat) : Bool :=
  L.all fun i => match g i with
    | some ad => okT ad e true tbl && !(vf i).isPoison
    | none => true

/-- A view store of a symbolic tile (operands: value, view, indices, tokens). -/
def symStoreView (o : Oracle) (op : Op) (args : List SVal) (s : HS) : Option (List SVal × HS) :=
  if (op.short == "store_view_tko" && isWeakOp op) = true then
    match segsOf op, args with
    | [1, 1, k, d], vv :: .conc (.pview pv) :: rest =>
      if d = (rest.drop k).length then
        match toSym vv with
        | some t =>
          match viewIdx pv ((rest.take k).map SVal.den) with
          | .ok idx =>
            if (pv.sparse == none && permB pv.dimMap pv.tile.length &&
                pv.tv.shape.length == pv.tile.length && numel t.shape == numel pv.tile && t.f.noPoison &&
                okB (viewChk pv idx (inboundsOf op idx.length))) = true then
              if (decide (s.attr = {}) && wrOK (s.allocs.toList.map allocShape) t.f.eval (vAddr pv idx) pv.tv.elem
                  (box pv.tile (vLims pv idx))) = true then
                some ([.conc (.token (s.next :: tokenDeps ((rest.drop k).map SVal.den)))],
                  wrState s.fresh (wrPairs t.f.eval (vAddr pv idx) (box pv.tile (vLims pv idx)))
                    (tokenDeps ((rest.drop k).map SVal.den)))
              else none
            else none
          | .error _ => none
        | none => none
      else none
    | _, _ => none
  else none

theorem symStoreView_sound (o : Oracle) (op : Op) (args rs : List SVal) (s s' : HS)
    (h : symStoreView o op args s = some (rs, s')) :
    handle o (memStep fmZ op (args.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symStoreView at h
  split at h
  · next hop =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hop
    split at h
    · next k d vv pv rest hsg =>
      split at h
      · next hd =>
        subst hd
        split at h
        · next t ht =>
          split at h
          · next idx hidx =>
            split at h
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨⟨⟨⟨hsp, hdm⟩, hsh⟩, hn⟩, hnp⟩, hchk⟩ := hc
              have hchk' := okB_unit _ hchk
              rw [memStep_storeView fmZ op _ hop.1 hop.2, hsg]
              simp only [List.map_cons]
              rw [show (rest.drop k).length = ((rest.map SVal.den).drop k).length by simp, splitSegs_11kd]
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.getElem!_cons_zero]
              rw [toSym_den vv t ht, show (Val.tile t.den).tileD = t.den from rfl, ← List.map_take, ← List.map_drop]
              show handle o (storeViewStep (inboundsOf op) t.den [Val.pview pv] _ _) s = _
              rw [storeViewStep_sym o (inboundsOf op) t pv _ _ idx s (by simpa using hsp) hdm hsh hn hnp hidx hchk']
              split at h
              · next hw =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
                simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                rw [svlF_batch o t.f.eval (vAddr pv idx) pv.tv.elem _ _ s.fresh hw.1 hw.2]
                rfl
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ### `reduce` under the zero float model -/

theorem redStep_Z (n : String) (e : ElemTy) (l : Lane) (x : Val) :
    redStep fmZ n (.tile ⟨[], e, #[l]⟩) [x] =
      .tile ⟨[], e, #[if l.isPoison || x.tileD.lanes[0]!.isPoison then .poison else .v 0]⟩ := by
  simp only [redStep, floatLanes, tileD_tile, List.getElem!_cons_zero, List.map_cons, List.map_nil, List.any_cons,
    List.any_nil, Bool.or_false]
  congr 2
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.size_map, Array.size_range, List.size_toArray, List.length_cons, List.length_nil] at h1
  have : i = 0 := by omega
  subst this
  simp [fmZ]

/-- A fold of the combiner under `fmZ` over poison-free elements from a poison-free scalar: 0 after
the first element. -/
theorem foldl_redStep_Z (n : String) (e : ElemTy) :
    ∀ (es : List (List Val)) (l : Lane), l.isPoison = false →
      (∀ x ∈ es, (x[0]!).tileD.lanes[0]!.isPoison = false) →
      es.foldl (redStep fmZ n) (.tile ⟨[], e, #[l]⟩) = .tile ⟨[], e, #[if es = [] then l else .v 0]⟩
  | [], l, _, _ => by simp
  | x :: xs, l, hl, hx => by
    simp only [List.foldl_cons]
    rw [show redStep fmZ n (.tile ⟨[], e, #[l]⟩) x = .tile ⟨[], e, #[.v 0]⟩ by
      simp only [redStep, floatLanes, tileD_tile, List.getElem!_cons_zero, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, Bool.or_false]
      congr 2
      apply Array.ext (by simp)
      intro i h1 _
      simp only [Array.size_map, Array.size_range, List.size_toArray, List.length_cons, List.length_nil] at h1
      have : i = 0 := by omega
      subst this
      have hx0 := hx x (by simp)
      simp [fmZ, hl]
      simpa using hx0]
    rw [foldl_redStep_Z n e xs (.v 0) rfl (fun y hy => hx y (by simp [hy]))]
    simp

theorem den_lane_np (t : STile) (h : t.f.noPoison = true) (j : Nat) : (t.den.lanes[j]!).isPoison = false := by
  by_cases hj : j < numel t.shape
  · rw [den_get t j hj]; exact eval_noPoison t.f h j
  · rw [getElem!_neg _ j (by simpa [STile.den, mkTile] using hj)]; rfl

/-- The reduced dimension of a `reduce`, as `reduceRun` reads it. -/
def redDim (op : Op) : Nat := ((attrV op "dim").map numbersIn |>.bind List.head?).getD 0 |>.toNat

/-- **`reduce` under `fmZ`** with a float-operation combiner, of a poison-free symbolic tile along a
nonempty dimension: uniformly 0, with one reduction-order choice. -/
theorem reduceRun_Z (o : Oracle) (op : Op) (n : String) (t : STile) (comb : List Val → M (SCtrl × List Val))
    (hc : ∀ acc x, comb [acc, x] = .ret (.yld, [redStep fmZ n acc [x]])) (hnp : t.f.noPoison = true)
    (hid : (reduceIds op).isEmpty = false) (hlen : 0 < t.shape[redDim op]!) (s : HS) :
    handle o (reduceRun op [.tile t.den] comb) s =
      (.ok [.tile (STile.mk (t.shape.eraseIdx (redDim op)) t.elem (.k (.v 0))).den],
        { s with nreduce := s.nreduce + 1 }) := by
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  have hsh : t.den.shape = t.shape := rfl
  have hel : t.den.elem = t.elem := rfl
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, List.getElem!_cons_zero, tileD_tile, hids, List.zip_cons_cons,
    List.zip_nil_left]
  rw [handle_bind]
  simp only [handle]
  rw [hsh, hel]
  simp only [redDim] at hlen ⊢
  have hperm := orderOf_perm o s.nreduce (t.shape[((Option.map numbersIn (attrV op "dim")).bind List.head? |>.getD 0).toNat]!)
  generalize o.orderOf s.nreduce (t.shape[((Option.map numbersIn (attrV op "dim")).bind List.head? |>.getD 0).toNat]!) = ord
    at hperm ⊢
  have hne : ord ≠ [] := by
    intro h; subst h
    have := hperm.length_eq
    simp only [List.length_nil, List.length_range] at this
    omega
  have hlen1 : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb fmZ n hc _ _ (hlen1 _ _))]
  rw [handle_bind]
  rw [show ∀ (x : List (List Val)) (s1 : HS), handle o (Eff.ret x) s1 = (.ok x, s1) from fun _ _ => rfl]
  simp only
  rw [show ∀ (x : List Val) (s1 : HS), handle o (pure x) s1 = (.ok x, s1) from fun _ _ => rfl]
  congr 2
  simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, reduceOut, List.getElem!_cons_zero, List.cons.injEq, and_true]
  simp only [STile.den, mkTile, LF.eval]
  congr 2
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_map, Array.getElem_range]
  rw [scalarTile, foldl_redStep_Z n _ _ _ rfl (fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    simp only [List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_zero]
    exact den_lane_np t hnp _)]
  simp [laneOf, hne]

/-! ### View loads: reads of the in-bounds lanes only -/

/-- `loadViewLanes` without padding, over lane indices with addresses `g`. -/
def loadF (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) : List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    let l ← match g i with
      | some ad => do let r ← rd ad e deps; pure (Lane.v (i1Read e r))
      | none => do let u ← unspecValue; pure (Lane.v u)
    loadF g e deps is (acc.push l)

/-- The reads of `loadF`: only lanes with an address. -/
def rdsF (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) : List Nat → Array Nat → M (Array Nat)
  | [], acc => pure acc
  | i :: is, acc =>
    match g i with
    | some ad => do let r ← rd ad e deps; rdsF g e deps is (acc.push r)
    | none => rdsF g e deps is acc

/-- Reads neither read nor change the count of unspecified values. -/
theorem rdsF_nunspec (o : Oracle) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Nat) (s : HS) (k : Nat) (r : Except Fail (Array Nat)) (s1 : HS),
      handle o (rdsF g e deps L acc) s = (r, s1) →
      handle o (rdsF g e deps L acc) { s with nunspec := k } = (r, { s1 with nunspec := k })
  | [], acc, s, k, r, s1, h => by
    simp only [rdsF, pure, handle, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | i :: is, acc, s, k, r, s1, h => by
    simp only [rdsF] at h ⊢
    cases hg : g i with
    | none => rw [hg] at h; simp only at h ⊢; exact rdsF_nunspec o g e deps is acc s k r s1 h
    | some ad =>
      rw [hg] at h; simp only [rd] at h ⊢
      have hh : ∀ (t : HS), handle o (Eff.bind (Eff.read ad e deps Eff.ret) fun v => rdsF g e deps is (acc.push v)) t =
          match access t.allocs ad e false with
          | some err => (.error err, t)
          | none => handle o (rdsF g e deps is (acc.push (o.answer t (t.readEv ad deps))))
              (t.pushRead (t.readEv ad deps) (o.answer t (t.readEv ad deps))) := fun _ => rfl
      rw [show ∀ (t : HS), handle o (Eff.read ad e deps Eff.ret >>= fun v => rdsF g e deps is (acc.push v)) t = _ from hh] at h ⊢
      have ha : access ({ s with nunspec := k } : HS).allocs ad e false = access s.allocs ad e false := rfl
      rw [ha]
      cases hac : access s.allocs ad e false with
      | some err =>
        rw [hac] at h; simp only [Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
      | none =>
        rw [hac] at h; simp only at h ⊢
        have h1 : ({ s with nunspec := k } : HS).readEv ad deps = s.readEv ad deps := rfl
        have h2 : o.answer { s with nunspec := k } (s.readEv ad deps) = o.answer s (s.readEv ad deps) := rfl
        have h3 : ∀ v, ({ s with nunspec := k } : HS).pushRead (s.readEv ad deps) v =
            { s.pushRead (s.readEv ad deps) v with nunspec := k } := fun _ => rfl
        rw [h1, h2, h3]
        exact rdsF_nunspec o g e deps is _ _ k r s1 h

theorem rdsF_size (o : Oracle) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Nat) (s : HS) (rs : Array Nat) (s1 : HS),
      handle o (rdsF g e deps L acc) s = (.ok rs, s1) → acc.size ≤ rs.size ∧ ∀ j < acc.size, rs[j]! = acc[j]!
  | [], acc, s, rs, s1, h => by
    simp only [rdsF, pure, handle, Prod.mk.injEq, Except.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | i :: is, acc, s, rs, s1, h => by
    simp only [rdsF] at h
    cases hg : g i with
    | none => rw [hg] at h; exact rdsF_size o g e deps is acc s rs s1 h
    | some ad =>
      rw [hg] at h
      simp only [rd] at h
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun v => rdsF g e deps is (acc.push v)) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (rdsF g e deps is (acc.push (o.answer s (s.readEv ad deps))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl] at h
      cases hac : access s.allocs ad e false with
      | some err => rw [hac] at h; simp at h
      | none =>
        rw [hac] at h; simp only at h
        obtain ⟨h1, h2⟩ := rdsF_size o g e deps is _ _ rs s1 h
        simp only [Array.size_push] at h1 h2
        refine ⟨by omega, fun j hj => ?_⟩
        rw [h2 j (by omega), getElem!_pos _ j (by simp; omega), getElem!_pos acc j hj]
        simp [Array.getElem_push_lt hj]

theorem push_rep (acc : Array Lane) (x : Lane) (n : Nat) :
    acc.push x ++ Array.replicate n x = acc ++ (x :: List.replicate n x).toArray := by
  rw [← Array.toList_inj]; simp

/-- **A view load whose in-bounds reads all return 0** (and whose oracle gives 0 for unspecified
values) loads 0 on every lane; the count of unspecified values grows by the lanes without address. -/
theorem loadF_zero (o : Oracle) (hu : ∀ k, o.unspec k = 0) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Lane) (accR : Array Nat) (s : HS) (rs : Array Nat) (s1 : HS),
      handle o (rdsF g e deps L accR) s = (.ok rs, s1) → (∀ j, accR.size ≤ j → j < rs.size → rs[j]! = 0) →
      handle o (loadF g e deps L acc) s =
        (.ok (acc ++ (List.replicate L.length (Lane.v 0)).toArray),
          { s1 with nunspec := s.nunspec + (L.filter fun i => (g i).isNone).length })
  | [], acc, accR, s, rs, s1, h, _ => by
    simp only [rdsF, pure, handle, Prod.mk.injEq, Except.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp [loadF, pure, handle]
  | i :: is, acc, accR, s, rs, s1, h, hz => by
    simp only [rdsF] at h
    cases hg : g i with
    | none =>
      rw [hg] at h
      simp only [loadF, hg, unspecValue]
      rw [show handle o (Eff.unspec Eff.ret >>= fun u => (pure (Lane.v u) >>= fun l => loadF g e deps is (acc.push l))) s =
          handle o (loadF g e deps is (acc.push (Lane.v (o.unspec s.nunspec)))) { s with nunspec := s.nunspec + 1 } from rfl,
        hu]
      rw [loadF_zero o hu g e deps is _ accR _ rs { s1 with nunspec := s.nunspec + 1 }
        (rdsF_nunspec o g e deps is accR s _ _ s1 h) hz]
      simp only [List.filter_cons, hg, Option.isNone_none, if_true, List.length_cons]
      congr 2
      · exact push_rep acc _ _
      · omega
    | some ad =>
      rw [hg] at h
      simp only [rd] at h
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun v => rdsF g e deps is (accR.push v)) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (rdsF g e deps is (accR.push (o.answer s (s.readEv ad deps))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl] at h
      simp only [loadF, hg, rd]
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun r => (pure (Lane.v (i1Read e r)) >>= fun l => loadF g e deps is (acc.push l))) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (loadF g e deps is (acc.push (Lane.v (i1Read e (o.answer s (s.readEv ad deps))))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl]
      cases hac : access s.allocs ad e false with
      | some err => rw [hac] at h; simp at h
      | none =>
        rw [hac] at h; simp only at h ⊢
        have hv : o.answer s (s.readEv ad deps) = 0 := by
          obtain ⟨h1, h2⟩ := rdsF_size o g e deps is _ _ rs s1 h
          simp only [Array.size_push] at h1 h2
          have := hz accR.size (Nat.le_refl _) (by omega)
          rw [h2 accR.size (by omega)] at this
          simpa using this
        rw [hv] at h ⊢; rw [i1Read_zero]
        rw [loadF_zero o hu g e deps is _ _ _ rs s1 h (fun j hj hj2 => hz j (by simp at hj; omega) hj2)]
        simp only [List.filter_cons, hg, Option.isNone_some, Bool.false_eq_true, if_false, List.length_cons]
        congr 2
        exact push_rep acc _ _

theorem lvl_congr (pad : Option Nat) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) (hp : pad = none) :
    ∀ (L : List Nat) (acc : Array Lane), loadViewLanes e pad deps (L.map g) acc = loadF g e deps L acc
  | [], acc => rfl
  | i :: is, acc => by
    subst hp
    have ih : ∀ a, loadViewLanes e none deps (is.map g) a = loadF g e deps is a := fun a => lvl_congr none g e deps rfl is a
    simp only [List.map_cons, loadViewLanes, loadF, ih]
    cases g i <;> rfl

theorem rdsF_filter (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Nat), rdsF g e deps L acc = rdsF g e deps (L.filter fun i => (g i).isSome) acc
  | [], acc => rfl
  | i :: is, acc => by
    cases hg : g i with
    | none => simp only [rdsF, hg, List.filter_cons, Option.isSome_none, Bool.false_eq_true, if_false]; exact rdsF_filter g e deps is acc
    | some ad =>
      simp only [rdsF, hg, List.filter_cons, Option.isSome_some, if_true]
      congr 1; funext r; exact rdsF_filter g e deps is _

theorem filter_none_len (g : Nat → Option Nat) : ∀ (L : List Nat),
    (L.filter fun i => (g i).isNone).length = L.length - (L.filter fun i => (g i).isSome).length
  | [] => rfl
  | i :: is => by
    have := filter_none_len g is
    have h2 := List.length_filter_le (fun i => (g i).isSome) is
    cases hg : g i <;> simp [List.filter_cons, hg, this] <;> omega

/-- `loadViewLanes` with padding `b`, over lane indices with addresses `g`. -/
def loadFP (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) (b : Nat) : List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    let l ← match g i with
      | some ad => do let r ← rd ad e deps; pure (Lane.v (i1Read e r))
      | none => pure (Lane.v b)
    loadFP g e deps b is (acc.push l)

theorem lvl_congrP (b : Nat) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Lane), loadViewLanes e (some b) deps (L.map g) acc = loadFP g e deps b L acc
  | [], acc => rfl
  | i :: is, acc => by
    have ih : ∀ a, loadViewLanes e (some b) deps (is.map g) a = loadFP g e deps b is a := fun a => lvl_congrP b g e deps is a
    simp only [List.map_cons, loadViewLanes, loadFP, ih]
    cases g i <;> rfl

/-- As `loadF_zero`, with zero padding: no unspecified values. -/
theorem loadFP_zero (o : Oracle) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Lane) (accR : Array Nat) (s : HS) (rs : Array Nat) (s1 : HS),
      handle o (rdsF g e deps L accR) s = (.ok rs, s1) → (∀ j, accR.size ≤ j → j < rs.size → rs[j]! = 0) →
      handle o (loadFP g e deps 0 L acc) s = (.ok (acc ++ (List.replicate L.length (Lane.v 0)).toArray), s1)
  | [], acc, accR, s, rs, s1, h, _ => by
    simp only [rdsF, pure, handle, Prod.mk.injEq, Except.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp [loadFP, pure, handle]
  | i :: is, acc, accR, s, rs, s1, h, hz => by
    simp only [rdsF] at h
    cases hg : g i with
    | none =>
      rw [hg] at h
      simp only [loadFP, hg]
      rw [show handle o (pure (Lane.v 0) >>= fun l => loadFP g e deps 0 is (acc.push l)) s =
          handle o (loadFP g e deps 0 is (acc.push (Lane.v 0))) s from rfl]
      rw [loadFP_zero o g e deps is _ accR s rs s1 h hz]
      simp only [List.length_cons]
      congr 2; exact push_rep acc _ _
    | some ad =>
      rw [hg] at h
      simp only [rd] at h
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun v => rdsF g e deps is (accR.push v)) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (rdsF g e deps is (accR.push (o.answer s (s.readEv ad deps))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl] at h
      simp only [loadFP, hg, rd]
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun r => (pure (Lane.v (i1Read e r)) >>= fun l => loadFP g e deps 0 is (acc.push l))) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (loadFP g e deps 0 is (acc.push (Lane.v (i1Read e (o.answer s (s.readEv ad deps))))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl]
      cases hac : access s.allocs ad e false with
      | some err => rw [hac] at h; simp at h
      | none =>
        rw [hac] at h; simp only at h ⊢
        have hv : o.answer s (s.readEv ad deps) = 0 := by
          obtain ⟨h1, h2⟩ := rdsF_size o g e deps is _ _ rs s1 h
          simp only [Array.size_push] at h1 h2
          have := hz accR.size (Nat.le_refl _) (by omega)
          rw [h2 accR.size (by omega)] at this
          simpa using this
        rw [hv] at h ⊢; rw [i1Read_zero]
        rw [loadFP_zero o g e deps is _ _ _ rs s1 h (fun j hj hj2 => hz j (by simp at hj; omega) hj2)]
        simp only [List.length_cons]
        congr 2; exact push_rep acc _ _

/-- **A zero-padded view load reading 0 on every in-bounds lane**: only the box lanes are read. -/
theorem loadViewStep_symP (o : Oracle) (oty : Ty) (inb : Nat → List Bool)
    (pv : PartitionView) (idxs ds : List Val) (idx : List Nat) (s : HS) (rs : Array Nat) (s1 : HS)
    (hsp : pv.sparse = none) (hd : permB pv.dimMap pv.tile.length = true) (hs : pv.tv.shape.length = pv.tile.length)
    (hpad : paddingBits pv.padding pv.tv.elem = some 0) (hidx : viewIdx pv idxs = .ok idx)
    (hchk : viewChk pv idx (inb idx.length) = .ok ())
    (hr : handle o (rdsF (vAddr pv idx) pv.tv.elem (tokenDeps ds) (box pv.tile (vLims pv idx)) #[]) s.fresh = (.ok rs, s1))
    (hz : ∀ j < rs.size, rs[j]! = 0) :
    handle o (loadViewStep oty inb [.pview pv] idxs ds) s =
      (.ok [.tile ⟨oty.tileD.1, oty.tileD.2, (List.replicate (numel pv.tile) (Lane.v 0)).toArray⟩,
        .token (s.next :: tokenDeps ds)], s1) := by
  have hva : viewAddrs pv idx (inb idx.length) = .ok ((Array.range (numel pv.tile)).map (vAddr pv idx)) := by
    rw [viewAddrs_eq pv idx _ hsp, hchk]; rfl
  have hpre : loadViewPre oty inb [.pview pv] idxs ds =
      .ok (pv, (Array.range (numel pv.tile)).map (vAddr pv idx), tokenDeps ds, oty.tileD.1, oty.tileD.2) := by
    simp only [loadViewPre, List.getElem!_cons_zero, hidx]
    show (viewAddrs pv idx (inb idx.length) >>= fun addrs => tyTile oty >>= fun x =>
      pure (pv, addrs, tokenDeps ds, x.1, x.2)) = _
    rw [hva]; rfl
  have hbox : ((List.range (numel pv.tile)).filter fun i => (vAddr pv idx i).isSome) = box pv.tile (vLims pv idx) := by
    rw [List.filter_congr (q := fun i => allLt (unflatten pv.tile i) (vLims pv idx))
      (fun i _ => vAddr_isSome pv idx i hd hs), filter_box pv.tile (vLims pv idx) (by simp [vLims])]
  simp only [loadViewStep, handle_bind, hpre, handle_lift]
  rw [show handle o freshInst s = (.ok s.next, s.fresh) from rfl]
  simp only [hpad]
  rw [show ((Array.range (numel pv.tile)).map (vAddr pv idx)).toList = (List.range (numel pv.tile)).map (vAddr pv idx) by
    simp, lvl_congrP 0 (vAddr pv idx) _ _]
  rw [loadFP_zero o (vAddr pv idx) pv.tv.elem (tokenDeps ds) (List.range (numel pv.tile)) #[] #[] s.fresh rs s1
    (by rw [rdsF_filter, hbox]; exact hr) (fun j _ hj => hz j hj)]
  simp [pure, handle]

/-- **A view load reading 0 on every in-bounds lane**: only the box lanes are read. -/
theorem loadViewStep_sym (o : Oracle) (hu : ∀ k, o.unspec k = 0) (oty : Ty) (inb : Nat → List Bool)
    (pv : PartitionView) (idxs ds : List Val) (idx : List Nat) (s : HS) (rs : Array Nat) (s1 : HS)
    (hsp : pv.sparse = none) (hd : permB pv.dimMap pv.tile.length = true) (hs : pv.tv.shape.length = pv.tile.length)
    (hpad : pv.padding = none) (hidx : viewIdx pv idxs = .ok idx) (hchk : viewChk pv idx (inb idx.length) = .ok ())
    (hr : handle o (rdsF (vAddr pv idx) pv.tv.elem (tokenDeps ds) (box pv.tile (vLims pv idx)) #[]) s.fresh = (.ok rs, s1))
    (hz : ∀ j < rs.size, rs[j]! = 0) :
    handle o (loadViewStep oty inb [.pview pv] idxs ds) s =
      (.ok [.tile ⟨oty.tileD.1, oty.tileD.2, (List.replicate (numel pv.tile) (Lane.v 0)).toArray⟩,
        .token (s.next :: tokenDeps ds)],
       { s1 with nunspec := s.nunspec + (numel pv.tile - (box pv.tile (vLims pv idx)).length) }) := by
  have hva : viewAddrs pv idx (inb idx.length) = .ok ((Array.range (numel pv.tile)).map (vAddr pv idx)) := by
    rw [viewAddrs_eq pv idx _ hsp, hchk]; rfl
  have hpre : loadViewPre oty inb [.pview pv] idxs ds =
      .ok (pv, (Array.range (numel pv.tile)).map (vAddr pv idx), tokenDeps ds, oty.tileD.1, oty.tileD.2) := by
    simp only [loadViewPre, List.getElem!_cons_zero, hidx]
    show (viewAddrs pv idx (inb idx.length) >>= fun addrs => tyTile oty >>= fun x =>
      pure (pv, addrs, tokenDeps ds, x.1, x.2)) = _
    rw [hva]; rfl
  have hbox : ((List.range (numel pv.tile)).filter fun i => (vAddr pv idx i).isSome) = box pv.tile (vLims pv idx) := by
    rw [List.filter_congr (q := fun i => allLt (unflatten pv.tile i) (vLims pv idx))
      (fun i _ => vAddr_isSome pv idx i hd hs), filter_box pv.tile (vLims pv idx) (by simp [vLims])]
  simp only [loadViewStep, handle_bind, hpre, handle_lift]
  rw [show handle o freshInst s = (.ok s.next, s.fresh) from rfl]
  simp only [hpad, paddingBits, paddingRaw, Option.map_none]
  rw [show ((Array.range (numel pv.tile)).map (vAddr pv idx)).toList = (List.range (numel pv.tile)).map (vAddr pv idx) by
    simp, lvl_congr none (vAddr pv idx) _ _ rfl]
  rw [loadF_zero o hu (vAddr pv idx) pv.tv.elem (tokenDeps ds) (List.range (numel pv.tile)) #[] #[] s.fresh rs s1
    (by rw [rdsF_filter, hbox]; exact hr) (fun j _ hj => hz j hj)]
  simp only [pure, handle, List.length_range, Array.empty_append]
  rw [filter_none_len, hbox]
  simp [HS.fresh]

theorem splitSegs_1kd {α} (a : α) (rest : List α) (k : Nat) :
    splitSegs [1, k, (rest.drop k).length] (a :: rest) = [[a], rest.take k, rest.drop k] := by
  simp [splitSegs, List.foldl]
  exact List.take_of_length_le (by simp)

theorem memStep_loadView (fm : FloatModel) (op : Op) (vals : List Val) (h1 : op.short = "load_view_tko")
    (hw : isWeakOp op = true) :
    memStep fm op vals = loadViewStep (op.outs.getD 0 (.other "?")) (inboundsOf op) ((splitSegs (segsOf op) vals).getD 0 [])
      ((splitSegs (segsOf op) vals).getD 1 []) ((splitSegs (segsOf op) vals).getD 2 []) := by
  simp only [memStep, h1, hw, if_true]

/-! ### Batched zero reads -/

/-- Every allocation's initial contents are 0. -/
def allZero (allocs : Array Alloc) : Bool := allocs.toList.all fun a => a.data.toList.all (· == 0)

theorem initAt_zero (allocs : Array Alloc) (h : allZero allocs = true) (addr : Nat) : initAt allocs addr = 0 := by
  unfold initAt
  split
  · next a ha =>
    have hm := Array.mem_of_find?_eq_some ha
    unfold allZero at h
    rw [List.all_eq_true] at h
    have := h a (by simpa using hm)
    rw [List.all_eq_true] at this
    by_cases hi : (addr - a.base) / a.elem.size < a.data.size
    · rw [getElem!_pos a.data _ hi]
      have := this a.data[(addr - a.base) / a.elem.size] (Array.getElem_mem_toList hi)
      simpa using this
    · rw [getElem!_neg a.data _ hi]; rfl
  · rfl

/-- **Batched zero reads**: with the canonical read oracle, untouched memory, zero initial contents and
no pending access attributes, the reads of `rdsF` return 0 and only append their events to the trace. -/
theorem rdsF_zero (o : Oracle) (hr : o.read = none) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) :
    ∀ (L : List Nat) (acc : Array Nat) (s : HS), allZero s.allocs = true → s.attr = {} →
      (L.all fun i => match g i with
        | some ad => okT ad e false (s.allocs.toList.map allocShape) && (s.mem.get? ad).isNone
        | none => true) = true →
      handle o (rdsF g e deps L acc) s =
        (.ok (acc ++ (List.replicate (L.filterMap g).length 0).toArray),
          { s with trace := s.trace ++ ((L.filterMap g).map fun ad => s.event .read ad 0 deps).toArray })
  | [], acc, s, _, _, _ => by simp [rdsF, pure, handle]
  | i :: is, acc, s, hz, ha, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hi, hrest⟩ := hok
    simp only [rdsF]
    cases hg : g i with
    | none =>
      rw [hg] at hi
      simp only [List.filterMap_cons, hg]
      exact rdsF_zero o hr g e deps is acc s hz ha hrest
    | some ad =>
      rw [hg] at hi
      simp only [Bool.and_eq_true] at hi
      obtain ⟨hi, hm⟩ := hi
      simp only [rd]
      rw [show handle o (Eff.read ad e deps Eff.ret >>= fun v => rdsF g e deps is (acc.push v)) s =
          match access s.allocs ad e false with
          | some err => (.error err, s)
          | none => handle o (rdsF g e deps is (acc.push (o.answer s (s.readEv ad deps))))
              (s.pushRead (s.readEv ad deps) (o.answer s (s.readEv ad deps))) from rfl]
      rw [show access s.allocs ad e false = none from okT_access ad e false _ hi]
      simp only
      have hev : s.readEv ad deps = s.event .read ad 0 deps := by
        simp only [HS.readEv]
        rw [Std.HashMap.getD_eq_getD_getElem?, show s.mem[ad]? = none by simpa using hm]
        simp only [Option.getD_none]
        simp only [HS.init]
        rw [initAt_zero s.allocs hz ad]
      have hans : o.answer s (s.event .read ad 0 deps) = 0 := by simp [Oracle.answer, hr, HS.event]
      rw [hev, hans]
      have hs' : s.pushRead (s.event .read ad 0 deps) 0 = { s with trace := s.trace.push (s.event .read ad 0 deps) } := by
        simp only [HS.pushRead, HS.event, ha]
      rw [hs']
      have ih := rdsF_zero o hr g e deps is (acc.push 0) { s with trace := s.trace.push (s.event .read ad 0 deps) }
        hz ha (by simpa using hrest)
      have hevs : ∀ ad', ({ s with trace := s.trace.push (s.event .read ad 0 deps) } : HS).event .read ad' 0 deps =
          s.event .read ad' 0 deps := fun _ => rfl
      simp only [hevs] at ih
      rw [ih]
      simp only [List.filterMap_cons, hg, List.length_cons, List.map_cons]
      congr 1
      · congr 1; rw [← Array.toList_inj]; simp [List.replicate_succ]
      · congr 1; rw [← Array.toList_inj]; simp

def allOkT (tbl : List (Nat × ElemTy × Nat × Bool)) (mem : Std.HashMap Nat Nat) (g : Nat → Option Nat) (e : ElemTy)
    (L : List Nat) : Bool :=
  L.all fun i => match g i with | some ad => okT ad e false tbl && (mem.get? ad).isNone | none => true

theorem allOkT_eq (tbl : List (Nat × ElemTy × Nat × Bool)) (mem : Std.HashMap Nat Nat) (g : Nat → Option Nat)
    (e : ElemTy) : ∀ (L : List Nat),
      allOkT tbl mem g e L = (L.filterMap g).all fun ad => okT ad e false tbl && (mem.get? ad).isNone
  | [] => rfl
  | i :: is => by
    have ih := allOkT_eq tbl mem g e is
    simp only [allOkT] at ih ⊢
    cases hg : g i
    · simp only [List.all_cons, hg, List.filterMap_cons, Bool.true_and]; exact ih
    · simp only [List.all_cons, hg, List.filterMap_cons]; rw [ih]

/-- A zero-valued read event from its small parts (so `cbv` does not copy the whole state per lane). -/
def mkEvR (blk inst : Nat) (dps : List Nat) (a : MemAttr) (ad : Nat) : Event :=
  { blk, inst, kind := .read, addr := ad, val := 0, deps := dps, ord := a.ord, scope := a.scope, rmw := a.rmw }

theorem mkEvR_eq (s : HS) (deps : List Nat) (ad : Nat) :
    s.event .read ad 0 deps = mkEvR s.blk s.cur (deps.filter (· < s.cur)) s.attr ad := rfl

/-- The per-address read conditions, closing over the memory only (not the whole state). -/
def adsOK (tbl : List (Nat × ElemTy × Nat × Bool)) (mem : Std.HashMap Nat Nat) (e : ElemTy) (ads : List Nat) : Bool :=
  ads.all fun ad => okT ad e false tbl && (mem.get? ad).isNone

/-- The closed form of zero reads at the addresses `ads` (each argument evaluated once by `cbv`). -/
def readsZA (o : Oracle) (tbl : List (Nat × ElemTy × Nat × Bool)) (ads : List Nat) (e : ElemTy) (deps : List Nat)
    (s : HS) : Option (Array Nat × HS) :=
  if (o.read.isNone && allZero s.allocs && decide (s.attr = {}) && adsOK tbl s.mem e ads) = true then
    some ((List.replicate ads.length 0).toArray,
      { s with trace := s.trace ++ (ads.map (mkEvR s.blk s.cur (deps.filter (· < s.cur)) s.attr)).toArray })
  else none

/-- The reads of a view load: in closed form when they all read 0 (`rdsF_zero`), else one by one. -/
def readsZ (o : Oracle) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) (L : List Nat) (s : HS) :
    Option (Array Nat × HS) :=
  readsZA o (s.allocs.toList.map allocShape) (L.filterMap g) e deps s

theorem readsZ_sound (o : Oracle) (g : Nat → Option Nat) (e : ElemTy) (deps : List Nat) (L : List Nat) (s : HS)
    (rs : Array Nat) (s1 : HS) (h : readsZ o g e deps L s = some (rs, s1)) :
    handle o (rdsF g e deps L #[]) s = (.ok rs, s1) := by
  unfold readsZ at h
  have hr0 := h
  · unfold readsZA at hr0
    split at hr0
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, adsOK] at hc
      obtain ⟨⟨⟨hr, hz⟩, ha⟩, hok⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hr0; obtain ⟨rfl, rfl⟩ := hr0
      have hok' : allOkT (s.allocs.toList.map allocShape) s.mem g e L = true := by
        rw [allOkT_eq]; simpa using hok
      rw [rdsF_zero o hr g e deps L #[] s hz ha (by simpa [allOkT] using hok')]
      simp only [mkEvR_eq]
      simp
    · cases hr0

/-- A view load whose in-bounds lanes all read 0 (operands: view, indices, tokens). -/
def symLoadView (o : Oracle) (op : Op) (args : List SVal) (s : HS) : Option (List SVal × HS) :=
  if (op.short == "load_view_tko" && isWeakOp op) = true then
    match segsOf op, args with
    | [1, k, d], .conc (.pview pv) :: rest =>
      if d = (rest.drop k).length then
        match viewIdx pv ((rest.take k).map SVal.den) with
        | .ok idx =>
          if (pv.sparse == none && permB pv.dimMap pv.tile.length &&
              pv.tv.shape.length == pv.tile.length &&
              (pv.padding == none || paddingBits pv.padding pv.tv.elem == some 0) &&
              numel (op.outs.getD 0 (.other "?")).tileD.1 == numel pv.tile &&
              okB (viewChk pv idx (inboundsOf op idx.length))) = true then
            (readsZ o (vAddr pv idx) pv.tv.elem (tokenDeps ((rest.drop k).map SVal.den))
                (box pv.tile (vLims pv idx)) s.fresh).bind fun p =>
              if p.1.toList.all (· == 0) then
                some ([.sym ⟨(op.outs.getD 0 (.other "?")).tileD.1, (op.outs.getD 0 (.other "?")).tileD.2, .k (.v 0)⟩,
                  .conc (.token (s.next :: tokenDeps ((rest.drop k).map SVal.den)))],
                  if pv.padding == none then
                    { p.2 with nunspec := s.nunspec + (numel pv.tile - (box pv.tile (vLims pv idx)).length) }
                  else p.2)
              else none
          else none
        | .error _ => none
      else none
    | _, _ => none
  else none

theorem symLoadView_sound (o : Oracle) (hu : ∀ k, o.unspec k = 0) (op : Op) (args rs : List SVal) (s s' : HS)
    (h : symLoadView o op args s = some (rs, s')) :
    handle o (memStep fmZ op (args.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symLoadView at h
  split at h
  · next hop =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hop
    split at h
    · next k d pv rest hsg =>
      split at h
      · next hd =>
        subst hd
        split at h
        · next idx hidx =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨⟨⟨hsp, hdm⟩, hsh⟩, hpad⟩, hn⟩, hchk⟩ := hc
            have hchk' := okB_unit _ hchk
            cases hrz : readsZ o (vAddr pv idx) pv.tv.elem (tokenDeps ((rest.drop k).map SVal.den))
                (box pv.tile (vLims pv idx)) s.fresh with
            | none => rw [hrz] at h; cases h
            | some pr =>
              obtain ⟨rsv, s1⟩ := pr
              rw [hrz] at h
              simp only [Option.bind_some] at h
              have hr := readsZ_sound o _ _ _ _ _ rsv s1 hrz
              split at h
              · next hz =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                rw [memStep_loadView fmZ op _ hop.1 hop.2, hsg]
                simp only [List.map_cons]
                rw [show (rest.drop k).length = ((rest.map SVal.den).drop k).length by simp, splitSegs_1kd]
                simp only [List.getD_cons_zero, List.getD_cons_succ, ← List.map_take, ← List.map_drop]
                show handle o (loadViewStep _ _ [Val.pview pv] _ _) s = _
                have hz' : ∀ j < rsv.size, rsv[j]! = 0 := fun j hj => by
                  simp only [List.all_eq_true, beq_iff_eq] at hz
                  rw [getElem!_pos rsv j hj]; exact hz _ (by simp)
                by_cases hp0 : pv.padding = none
                · rw [if_pos (by simp [hp0]), loadViewStep_sym o hu _ (inboundsOf op) pv _ _ idx s rsv s1 (by simpa using hsp)
                    hdm hsh hp0 hidx hchk' hr hz']
                  simp only [List.map_cons, List.map_nil, SVal.den, STile.den, mkTile, LF.eval]
                  congr 4
                  simp only [Tile.mk.injEq, true_and]
                  rw [← Array.toList_inj]
                  simp only [Array.toList_map, Array.toList_range, List.map_const', List.length_range,
                    List.toList_toArray]
                  rw [hn]
                rw [if_neg (by simp [hp0]), loadViewStep_symP o _ (inboundsOf op) pv _ _ idx s rsv s1 (by simpa using hsp)
                  hdm hsh (by simpa [hp0] using hpad) hidx hchk' hr hz']
                simp only [List.map_cons, List.map_nil, SVal.den, STile.den, mkTile, LF.eval]
                congr 4
                simp only [Tile.mk.injEq, true_and]
                rw [← Array.toList_inj]
                simp only [Array.toList_map, Array.toList_range, List.map_const', List.length_range,
                  List.toList_toArray]
                rw [hn]
              · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The memory step of the symbolic run: view stores of symbolic tiles, zero-valued view loads, else
`symMem` (uniform concrete results compacted). -/
def symMemV (o : Oracle) (op : Op) (args : List SVal) (s : HS) : Option (List SVal × HS) :=
  match symStoreView o op args s with
  | some r => some r
  | none =>
    match symLoadView o op args s with
    | some r => some r
    | none => (symMem o op args s).map fun p => (p.1.map compactV, p.2)

theorem symMemV_sound (o : Oracle) (hu : ∀ k, o.unspec k = 0) (op : Op) (args rs : List SVal) (s s' : HS)
    (h : symMemV o op args s = some (rs, s')) :
    handle o (memStep fmZ op (args.map SVal.den)) s = (.ok (rs.map SVal.den), s') := by
  unfold symMemV at h
  split at h
  · next r hr => simp only [Option.some.injEq] at h; subst h; exact symStoreView_sound o op args rs s s' hr
  · split at h
    · next r hr => simp only [Option.some.injEq] at h; subst h; exact symLoadView_sound o hu op args rs s s' hr
    · cases hm : symMem o op args s with
      | none => rw [hm] at h; cases h
      | some p =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.map_map, show SVal.den ∘ compactV = SVal.den from funext compactV_den]
        exact symMem_sound o op args p.1 s p.2 hm

end TIV.Meta
