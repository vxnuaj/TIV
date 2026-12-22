import TIV.Meta.SafeArgs
import TIV.Meta.Frame

/-! # Typed poison-freedom (tainted control)

To let an argument-dependent condition steer an `if` or a `select`, the two runs' results must be
related although they may come from different branches. `Sim` asks for equal shape, element type
and poison pattern; two poison-free tiles of the same shape, element type and lane count have
that. `PFT v κ` says `v` is such a tile of the static type `κ`. `tyOf` computes the static type
of a whitelisted operation's result from its operands' static types, and `tyOf_sound` shows the
operation then succeeds with a result of that type, under every float model. -/

namespace TIV.Meta

open TIV TIV.Sem

variable {o1 o2 : Oracle}

/-- A static tile type: shape, element type and lane count. -/
abbrev KTy := List Nat × ElemTy × Nat

/-- `v` is a poison-free tile of static type `κ`. -/
def PFT (v : Val) (κ : KTy) : Prop :=
  ∃ t, v = .tile t ∧ t.shape = κ.1 ∧ t.elem = κ.2.1 ∧ t.lanes.size = κ.2.2 ∧ t.lanes.any Lane.isPoison = false

/-- Two poison-free tiles of one static type are `Sim`. -/
theorem sim_of_pft {v1 v2 : Val} {κ : KTy} (h1 : PFT v1 κ) (h2 : PFT v2 κ) : Sim v1 v2 := by
  obtain ⟨t1, rfl, s1, e1, n1, p1⟩ := h1
  obtain ⟨t2, rfl, s2, e2, n2, p2⟩ := h2
  refine Or.inr ⟨t1, t2, rfl, rfl, by rw [s1, s2], by rw [e1, e2], ?_⟩
  have hp : ∀ (t : Tile), t.lanes.any Lane.isPoison = false → pat t.lanes = List.replicate t.lanes.size false := by
    intro t ht
    apply List.ext_getElem (by simp [pat])
    intro i h1 h2
    simp only [pat, List.getElem_map, Array.getElem_toList, List.getElem_replicate]
    cases hx : t.lanes[i]'(by simpa [pat] using h1) |>.isPoison
    · rfl
    · have : t.lanes.any Lane.isPoison = true := Array.any_eq_true.mpr ⟨i, by simpa [pat] using h1, hx⟩
      rw [ht] at this; cases this
  rw [hp t1 p1, hp t2 p2, n1, n2]

/-- The output tile type of result `k` of an op. -/
def outK (s : Sig) (k : Nat) : List Nat × ElemTy := (s.toOp.outs.getD k (.other "?")).tileD

/-- Static result type of a whitelisted two-operand operation. -/
def tyOf2 (s : Sig) (κa κb : KTy) : Option KTy :=
  if Check.arithNames.contains s.toOp.short && (enumV s.toOp "overflow").getD "none" == "none" then
    some (κa.1, κa.2.1, min κa.2.2 κb.2.2)
  else if s.toOp.short == "cmpi" then some ((outK s 0).1, (outK s 0).2, min κa.2.2 κb.2.2)
  else none

/-- Static result type of a whitelisted one-operand operation: extension, and truncation
without overflow flags. -/
def tyOf1 (s : Sig) (κa : KTy) : Option KTy :=
  if s.toOp.short == "exti" || (s.toOp.short == "trunci" && (enumV s.toOp "overflow").getD "none" == "none") then
    some ((outK s 0).1, (outK s 0).2, κa.2.2)
  else none

/-- A constant's static type, when its literal evaluates without poison. -/
def constK (op : Op) : Option KTy :=
  match constStep op with
  | .ok [.tile t] => if t.lanes.any Lane.isPoison = false then some (t.shape, t.elem, t.lanes.size) else none
  | _ => none

/-- Static result type of a whitelisted pure operation, from its operands' static types:
constants, integer arithmetic without overflow flags, comparisons, and `select` on a scalar. -/
def tyOf (s : Sig) : List (Option KTy) → Option KTy
  | [] => if s.toOp.short == "constant" then constK s.toOp else none
  | [some κa] => tyOf1 s κa
  | [some κa, some κb] => tyOf2 s κa κb
  | [some κc, some κx, some κy] => if s.toOp.short = "select" ∧ κc.2.2 = 1 ∧ κx = κy then some κx else none
  | _ => none

theorem anyP_false {a : Array Lane} : a.any Lane.isPoison = false ↔ ∀ i (h : i < a.size), a[i].isPoison = false := by
  constructor
  · intro ha i h
    cases hx : a[i].isPoison
    · rfl
    · have : a.any Lane.isPoison = true := Array.any_eq_true.mpr ⟨i, h, hx⟩
      rw [ha] at this; cases this
  · intro h
    cases hr : a.any Lane.isPoison
    · rfl
    · obtain ⟨i, hi, hp⟩ := Array.any_eq_true.mp hr
      rw [h i hi] at hp; cases hp

/-- Comparisons of poison-free tiles produce no poison. -/
theorem cmp_noPoison {a b : Tile} (f : Nat → Nat → Nat) (ha : a.lanes.any Lane.isPoison = false)
    (hb : b.lanes.any Lane.isPoison = false) :
    (zipLanes a b (lift2 fun x y => .v (f x y))).any Lane.isPoison = false := by
  rw [anyP_false] at ha hb ⊢
  intro i hi
  unfold zipLanes at hi ⊢
  simp only [Array.size_map, Array.size_zip] at hi ⊢
  simp only [Array.getElem_map, Array.getElem_zip]
  have h1 := ha i (by omega)
  have h2 := hb i (by omega)
  revert h1 h2
  cases a.lanes[i] <;> cases b.lanes[i] <;> simp [lift2, Lane.isPoison]

theorem tyOf2_sound (fm : FloatModel) (s : Sig) (a b : Val) (κa κb κ : KTy)
    (ha : PFT a κa) (hb : PFT b κb) (h : tyOf2 s κa κb = some κ) :
    ∃ r, pureStep fm s.toOp [a, b] = .ok [r] ∧ PFT r κ := by
  obtain ⟨ta, rfl, sa, ea, na, pa⟩ := ha
  obtain ⟨tb, rfl, sb, eb, nb, pb⟩ := hb
  unfold tyOf2 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hn, hf⟩ := hc
    obtain ⟨sa', ea', na'⟩ := κa
    obtain ⟨sb', eb', nb'⟩ := κb
    simp only [Option.some.injEq] at h; subst h
    simp only [Check.arithNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hn
    have key : ∀ nm, s.toOp.short = nm → nm ∈ ["addi", "subi", "muli", "andi", "ori", "xori"] →
        ∃ r, pureStep fm s.toOp [.tile ta, .tile tb] = .ok [r] ∧ PFT r (sa', ea', min na' nb') := by
      intro nm hnm hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have hl := lanes_noPoison (n := nm) (w := ta.elem.width) pa pb
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [pureStep, hnm, asTile, hf, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
        rw [if_neg (by simp [hl])]
        refine ⟨_, rfl, _, rfl, sa, ea, ?_, hl⟩
        simp [zipLanes, na, nb]
    rcases hn with h | h | h | h | h | h <;> exact key _ h (by simp)
  · split at h
    · rename_i _ hc
      simp only [beq_iff_eq] at hc
      obtain ⟨sa', ea', na'⟩ := κa
      obtain ⟨sb', eb', nb'⟩ := κb
      simp only [Option.some.injEq] at h; subst h
      simp only [pureStep, hc, asTile, tyTile, pure_bind, List.getElem!_cons_zero, List.getElem!_cons_succ, Val.tileD]
      refine ⟨_, rfl, _, rfl, rfl, rfl, ?_, cmp_noPoison _ pa pb⟩
      simp [zipLanes, na, nb]
    · cases h

/-! ### Static types of atoms -/

/-- Static types of atoms `res .. res+n-1` set from `ks`. -/
def kbind (K : Nat → Option KTy) (res n : Nat) (ks : List (Option KTy)) : Nat → Option KTy :=
  fun a => if res ≤ a ∧ a < res + n then ks.getD (a - res) none else K a

/-- The environment meets the static types. -/
def KE (K : Nat → Option KTy) (ν : AEnv) : Prop := ∀ a κ, K a = some κ → PFT (ν a) κ

theorem ke_bind {K : Nat → Option KTy} {ν : AEnv} (h : KE K ν) {ks : List (Option KTy)} {vs : List Val}
    (hv : ∀ i κ, ks.getD i none = some κ → PFT (vs.getD i default) κ) (res n : Nat) (hn : vs.length = n) :
    KE (kbind K res n ks) (bindN ν res vs) := by
  intro a κ hk
  unfold kbind at hk
  rw [bindN_apply, hn]
  split
  · next hr => rw [if_pos hr] at hk; exact hv _ _ hk
  · next hr => rw [if_neg hr] at hk; exact h a κ hk

theorem ke_bind_none {K : Nat → Option KTy} {ν : AEnv} (h : KE K ν) (vs : List Val) (res n : Nat)
    (hn : vs.length = n) : KE (kbind K res n (List.replicate n none)) (bindN ν res vs) :=
  ke_bind h (fun i κ hk => by
    have e : (List.replicate n (none : Option KTy)).getD i none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [e] at hk; cases hk) res n hn

theorem map_noPoison {a : Array Lane} (f : Lane → Lane) (ha : a.any Lane.isPoison = false)
    (hf : ∀ x, (f (.v x)).isPoison = false) : (a.map f).any Lane.isPoison = false := by
  rw [anyP_false] at ha ⊢
  intro i hi
  have hi' : i < a.size := by simpa using hi
  simp only [Array.getElem_map]
  have := ha i hi'
  revert this
  cases a[i]'hi' <;> simp_all [Lane.isPoison]

theorem tyOf1_sound (fm : FloatModel) (s : Sig) (a : Val) (κa κ : KTy) (ha : PFT a κa) (h : tyOf1 s κa = some κ) :
    ∃ r, pureStep fm s.toOp [a] = .ok [r] ∧ PFT r κ := by
  obtain ⟨ta, rfl, sa, ea, na, pa⟩ := ha
  unfold tyOf1 at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with hc | ⟨hc, hf⟩
    · simp only [pureStep, hc, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD]
      refine ⟨_, rfl, _, rfl, rfl, rfl, by simp [na], map_noPoison _ pa fun x => rfl⟩
    · simp only [pureStep, hc, asTile, tyTile, pure_bind, List.getElem!_cons_zero, Val.tileD, hf, strict_none,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, _, rfl, rfl, rfl, by simp [na], map_noPoison _ pa fun x => by simp [truncLane_none, Lane.isPoison]⟩
  · cases h

/-- **The static type rule is sound.** -/
theorem tyOf_soundA (fm : FloatModel) (s : Sig) (K : Nat → Option KTy) (ν : AEnv) (hk : KE K ν) {κ : KTy} :
    ∀ (args : List Nat), tyOf s (args.map K) = some κ → ∃ r, pureStep fm s.toOp (args.map ν.get) = .ok [r] ∧ PFT r κ
  | [], h => by
    simp only [List.map_nil, tyOf] at h
    split at h
    · rename_i hc
      simp only [beq_iff_eq] at hc
      unfold constK at h
      split at h
      · rename_i t hcs
        split at h
        · rename_i hp
          simp only [Option.some.injEq] at h; subst h
          refine ⟨.tile t, ?_, t, rfl, rfl, rfl, rfl, hp⟩
          simp only [List.map_nil, pureStep, hc]; exact hcs
        · cases h
      · cases h
    · cases h
  | [x, y], h => by
    cases hx : K x with
    | none => simp [tyOf, hx] at h
    | some κa =>
      cases hy : K y with
      | none => simp [tyOf, hx, hy] at h
      | some κb =>
        simp only [List.map_cons, List.map_nil, hx, hy, tyOf] at h
        exact tyOf2_sound fm s _ _ κa κb κ (hk x κa hx) (hk y κb hy) h
  | [c, x, y], h => by
    cases hc : K c with
    | none => simp [tyOf, hc] at h
    | some κc =>
      cases hx : K x with
      | none => simp [tyOf, hc, hx] at h
      | some κx =>
        cases hy : K y with
        | none => simp [tyOf, hc, hx, hy] at h
        | some κy =>
          simp only [List.map_cons, List.map_nil, hc, hx, hy, tyOf] at h
          split at h
          · rename_i hcond
            obtain ⟨hsel, h1, rfl⟩ := hcond
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨tc, hvc, -, -, hn, hpc⟩ := hk c κc hc
            have hn1 : tc.lanes.size = 1 := by rw [hn, h1]
            have h0 := anyP_false.mp hpc 0 (by omega)
            obtain ⟨b, hb⟩ : ∃ b, tc.lanes[0]! = .v b := by
              rw [getElem!_pos tc.lanes 0 (by omega)]
              revert h0
              cases tc.lanes[0] <;> simp [Lane.isPoison]
            simp only [List.map_cons, List.map_nil, AEnv.get, pureStep, hsel, asTile, Val.tileD, hvc, pure_bind,
              List.getElem!_cons_zero, List.getElem!_cons_succ]
            rw [if_pos hn1, hb]
            by_cases hbb : b % 2 = 1
            · exact ⟨ν x, by simp [hbb]; rfl, hk x _ hx⟩
            · exact ⟨ν y, by simp [hbb]; rfl, hk y _ hy⟩
          · cases h
  | [x], h => by
    cases hx : K x with
    | none => simp [tyOf, hx] at h
    | some κa =>
      simp only [List.map_cons, List.map_nil, hx, tyOf] at h
      exact tyOf1_sound fm s _ κa κ (hk x κa hx) h
  | _ :: _ :: _ :: _ :: _, h => by simp [tyOf] at h

/-! ### Pure chains: the branches of an argument-dependent `if` -/

/-- A branch as a chain of one-result pure operations ending in `mov srcs res k`. -/
def peel : STree → Option (List (Sig × List Nat × Nat) × List Nat × Nat × STree)
  | .pure s args res 1 k => (peel k).map fun p => ((s, args, res) :: p.1, p.2)
  | .mov srcs res k => some ([], srcs, res, k)
  | _ => none

def unpeel : List (Sig × List Nat × Nat) → STree → STree
  | [], t => t
  | (s, args, res) :: cs, t => .pure s args res 1 (unpeel cs t)

theorem peel_sound : ∀ (t : STree) cs srcs res k, peel t = some (cs, srcs, res, k) →
    t = unpeel cs (.mov srcs res k)
  | .pure s args res' 1 k', cs, srcs, res, k, h => by
    simp only [peel] at h
    cases hp : peel k' with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hp2⟩ := h
      obtain ⟨cs', rest⟩ := p
      simp only at hp2
      subst hp2
      simp only [unpeel]
      rw [peel_sound k' cs' srcs res k hp]
  | .mov srcs' res' k', cs, srcs, res, k, h => by
    simp only [peel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | .done .., _, _, _, _, h | .bid .., _, _, _, _, h | .mem .., _, _, _, _, h | .ite .., _, _, _, _, h
  | .loop .., _, _, _, _, h | .wloop .., _, _, _, _, h | .red .., _, _, _, _, h => by simp [peel] at h
  | .pure _ _ _ 0 _, _, _, _, _, h | .pure _ _ _ (_ + 2) _, _, _, _, _, h => by simp [peel] at h

theorem sizeOf_unpeel_lt (cs : List (Sig × List Nat × Nat)) (srcs : List Nat) (res : Nat) (k : STree) :
    sizeOf k < sizeOf (unpeel cs (.mov srcs res k)) := by
  induction cs with
  | nil => simp [unpeel]; omega
  | cons c cs ih => obtain ⟨s, args, r⟩ := c; simp [unpeel]; omega

/-- Static types along a chain (every operation typed by `tyOf`). -/
def chainK : List (Sig × List Nat × Nat) → (Nat → Option KTy) → Option (Nat → Option KTy)
  | [], K => some K
  | (s, args, res) :: cs, K =>
    match tyOf s (args.map K) with
    | some κ => chainK cs (kbind K res 1 [some κ])
    | none => none

/-- **A typed chain completes**, binding only its own result atoms, with typed results. -/
theorem chain_exec (fm : FloatModel) (cx : Ctx) (t0 : STree) :
    ∀ (cs : List (Sig × List Nat × Nat)) (K K' : Nat → Option KTy) (ν : AEnv), chainK cs K = some K' → KE K ν →
      ∃ ν', exec fm cx (unpeel cs t0) ν = exec fm cx t0 ν' ∧ KE K' ν' ∧
        ∀ a, (cs.all fun c => c.2.2 != a) = true → ν' a = ν a
  | [], K, K', ν, h, hk => by
    simp only [chainK, Option.some.injEq] at h; subst h
    exact ⟨ν, rfl, hk, fun _ _ => rfl⟩
  | (s, args, res) :: cs, K, K', ν, h, hk => by
    simp only [chainK] at h
    cases ht : tyOf s (args.map K) with
    | none => rw [ht] at h; cases h
    | some κ =>
      rw [ht] at h
      simp only at h
      obtain ⟨r, hr, hpr⟩ := tyOf_soundA fm s K ν hk args ht
      have hk1 : KE (kbind K res 1 [some κ]) (bindN ν res [r]) :=
        ke_bind hk (fun i κ' h' => by
          match i, h' with
          | 0, h' => simp at h'; subst h'; simpa using hpr) res 1 rfl
      obtain ⟨ν', he, hk', hfr⟩ := chain_exec fm cx t0 cs _ K' _ h hk1
      refine ⟨ν', ?_, hk', fun a ha => ?_⟩
      · simp only [unpeel, exec, hr, List.length_singleton, if_true]
        exact he
      · simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
        rw [hfr a ha.2, bindN_apply]
        simp only [List.length_singleton]
        rw [if_neg (by omega)]

/-! ### The checker with argument-dependent control -/

def kScalar32 : Option KTy := some ([], .int 32, 1)

/-- The static type of a loop's induction variable: a scalar of the lower bound's element type. -/
def ivK : Option KTy → Option KTy
  | some (_, e, _) => some ([], e, 1)
  | none => none

/-- `DataIndep.tchk` extended with static types `K`: typed pure operations (`tyOf`) may take
tainted operands, and an `if` on a tainted condition is accepted when both branches are typed
chains ending in the same continuation, with typed results that agree. -/
def tchkC (t : STree) (T : Nat → Bool) (K : Nat → Option KTy) : Option (List Bool) :=
  match t with
  | .done _ as => some (as.map T)
  | .bid _ res k => tchkC k (tbind T res 3 [false, false, false]) (kbind K res 3 [kScalar32, kScalar32, kScalar32])
  | .pure s args res n k =>
    match (if n = 1 then tyOf s (args.map K) else none) with
    | some κ => tchkC k (tbind T res 1 [(args.map T).any id]) (kbind K res 1 [some κ])
    | none =>
      if (args.map T).all (!·) then tchkC k (tbind T res n (List.replicate n false)) (kbind K res n (List.replicate n none))
      else if (simOp s.toOp.short (args.map T) || simArith s.toOp (args.map T)) && n == 1 then
        tchkC k (tbind T res 1 [true]) (kbind K res 1 (List.replicate 1 none))
      else none
  | .mem s args res n k =>
    if memOK s (args.map T) then
      tchkC k (tbind T res n (if isLoadOp s.toOp.short then true :: List.replicate (n - 1) false else List.replicate n false))
        (kbind K res n (List.replicate n none))
    else none
  | .mov srcs res k => tchkC k (tbind T res srcs.length (srcs.map T)) (kbind K res srcs.length (srcs.map K))
  | .ite c tt ee =>
    if T c then
      match h1 : peel tt, h2 : peel ee with
      | some (cs1, srcs1, r1, k1), some (cs2, srcs2, r2, k2) =>
        if (K c).map (·.2.2) = some 1 ∧ r1 = r2 ∧ k1 = k2 ∧ srcs1.length = srcs2.length then
          match chainK cs1 K, chainK cs2 K with
          | some K1, some K2 =>
            if srcs1.map K1 = srcs2.map K2 ∧ (srcs1.map K1).all Option.isSome = true ∧
                (cs1.all fun c => inR r1 srcs1.length c.2.2 || !fvB k1 c.2.2) = true ∧
                (cs2.all fun c => inR r1 srcs1.length c.2.2 || !fvB k1 c.2.2) = true then
              tchkC k1 (tbind T r1 srcs1.length (List.replicate srcs1.length true)) (kbind K r1 srcs1.length (srcs1.map K1))
            else none
          | _, _ => none
        else none
      | _, _ => none
    else
      match tchkC tt T K, tchkC ee T K with
      | some a, some b => some (tjoin a b)
      | _, _ => none
  | .loop _ lb ub st init iv body res n k =>
    if T lb || T ub || T st then none else
    match fixLoop (fun c => tchkC body (tbind T iv (init.length + 1) (false :: c))
        (kbind K iv (init.length + 1) (ivK (K lb) :: List.replicate init.length none))) (init.length + 1) (init.map T) with
    | some c => tchkC k (tbind T res n c) (kbind K res n (List.replicate n none))
    | none => none
  | .wloop init bargs body res n k =>
    match fixLoop (fun c => tchkC body (tbind T bargs init.length c) (kbind K bargs init.length (List.replicate init.length none)))
        (init.length + 1) (init.map T) with
    | some c => tchkC k (tbind T res n c) (kbind K res n (List.replicate n none))
    | none => none
  | .red s args bargs body res k =>
    if redOK s args bargs body then
      tchkC k (tbind T res s.outs.length (List.replicate s.outs.length true)) (kbind K res s.outs.length (List.replicate s.outs.length none))
    else none
termination_by sizeOf t
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (have := peel_sound _ _ _ _ _ h1; subst this; have := sizeOf_unpeel_lt cs1 srcs1 r1 k1; simp_wf; omega)

/-- **A typed branch is its continuation** with the branch's results bound: what the chain binds
is not read by the continuation (frame lemma). -/
theorem branch_cont (fm : FloatModel) (cx : Ctx) (cs : List (Sig × List Nat × Nat)) (srcs : List Nat) (r : Nat)
    (k1 : STree) (K Kx : Nat → Option KTy) (ν : AEnv) (hc : chainK cs K = some Kx) (hk : KE K ν)
    (hfr : (cs.all fun c => inR r srcs.length c.2.2 || !fvB k1 c.2.2) = true) :
    ∃ W : List Val, exec fm cx (unpeel cs (.mov srcs r k1)) ν = exec fm cx k1 (bindN ν r W) ∧ W.length = srcs.length ∧
      ∀ i κ, (srcs.map Kx).getD i none = some κ → PFT (W.getD i default) κ := by
  obtain ⟨ν', he, hk', hfr'⟩ := chain_exec fm cx (.mov srcs r k1) cs K Kx ν hc hk
  refine ⟨srcs.map ν'.get, ?_, by simp, ?_⟩
  · rw [he]
    simp only [exec]
    apply exec_frame
    intro a ha
    rw [bindN_apply, bindN_apply]
    split
    · rfl
    · rename_i hr
      apply hfr'
      rw [List.all_eq_true] at hfr ⊢
      intro c hcm
      have := hfr c hcm
      simp only [bne_iff_ne, ne_eq]
      intro hca
      rw [hca, ha] at this
      simp only [List.length_map] at hr
      simp [inR, hr] at this
  · intro i κ hκ
    by_cases hi : i < srcs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some] at hκ ⊢
      exact hk' _ κ hκ
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show srcs.length ≤ i by omega)] at hκ

/-! ### Soundness of `tchkC` -/

theorem pft_scalar (e : ElemTy) (b : Nat) : PFT (scalarTile e b) ([], e, 1) :=
  ⟨_, rfl, rfl, rfl, rfl, by simp [Lane.isPoison]⟩

theorem ke_map {K : Nat → Option KTy} {ν : AEnv} (hk : KE K ν) (xs : List Nat) :
    ∀ i κ, (xs.map K).getD i none = some κ → PFT ((xs.map ν.get).getD i default) κ := by
  intro i κ hκ
  by_cases hi : i < xs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some] at hκ ⊢
    exact hk _ κ hκ
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show xs.length ≤ i by omega)] at hκ

theorem vra_one {b : Bool} {x y : Val} (h0 : b = false → x = y) (h1 : b = true → Sim x y) : VRA [b] [x] [y] := by
  refine ⟨rfl, fun i h1' _ => ?_⟩
  simp only [List.length_singleton] at h1'
  obtain rfl : i = 0 := by omega
  cases b
  · simp only [List.getD_cons_zero, VR, Bool.false_eq_true, if_false, List.getElem_cons_zero]; exact h0 rfl
  · simp only [List.getD_cons_zero, VR, if_true, List.getElem_cons_zero]; exact h1 rfl

theorem vra_typed {W1 W2 : List Val} {ks : List (Option KTy)} (hl1 : W1.length = ks.length) (hl2 : W2.length = ks.length)
    (hs : ks.all Option.isSome = true)
    (h1 : ∀ i κ, ks.getD i none = some κ → PFT (W1.getD i default) κ)
    (h2 : ∀ i κ, ks.getD i none = some κ → PFT (W2.getD i default) κ) :
    VRA (List.replicate ks.length true) W1 W2 := by
  refine ⟨by rw [hl1, hl2], fun i hi1 hi2 => ?_⟩
  have hik : i < ks.length := hl1 ▸ hi1
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hik]
  simp only [Option.getD_some, VR, if_true]
  have hsome := List.all_eq_true.mp hs _ (List.getElem_mem hik)
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hsome
  have hg : ks.getD i none = some κ := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hik]; simpa using hκ
  have p1 := h1 i κ hg
  have p2 := h2 i κ hg
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at p1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at p2
  exact sim_of_pft p1 p2

theorem lift_pure_bind {α β : Type} (a : α) (f : α → Eff β) : (liftM (pure a : PM α) >>= f : Eff β) = f a := rfl

theorem exec_ite_pf (fm : FloatModel) (cx : Ctx) (c : Nat) (tt ee : STree) (ν : AEnv) (t : Tile) (hv : ν c = .tile t)
    (hs : t.lanes.size = 1) (hp : t.lanes.any Lane.isPoison = false) :
    exec fm cx (.ite c tt ee) ν = if t.lanes[0]!.bits % 2 = 1 then exec fm cx tt ν else exec fm cx ee ν := by
  simp only [exec, AEnv.get, hv, asTile, Val.tileD, lift_pure_bind]
  have hc : condBit t = pure t.lanes[0]!.bits := by
    simp only [condBit, if_pos hs, scalarBits, noPoison]
    rw [show (t.lanes.any fun a => a.isPoison) = false from hp]; rfl
  rw [hc, lift_pure_bind]
  by_cases hb : t.lanes[0]!.bits % 2 = 1
  · rw [if_pos hb, hb]; rfl
  · rw [if_neg hb, show (t.lanes[0]!.bits % 2 == 1) = false from by simpa using hb]

theorem forBounds_elem {uns : Bool} {lb ub st : Val} {r : ElemTy × Int × Int × Int × Int × Nat}
    (h : forBounds uns lb ub st = .ok r) : r.1 = lb.tileD.elem := by
  unfold forBounds asTile at h
  simp only [pure_bind] at h
  cases h1 : scalarBits "a for bound" lb.tileD <;> cases h2 : scalarBits "a for bound" ub.tileD <;>
    cases h3 : scalarBits "a for step" st.tileD <;> simp only [h1, h2, h3, bind, Except.bind] at h
  all_goals try cases h
  split at h
  · cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- **Relational execution with argument-dependent control.** Two runs from environments related
by the taints `T` and both meeting the static types `K` stay related. -/
theorem exec_relC (fm : FloatModel) (hm : MmaSize fm) (cx : Ctx) :
    (t : STree) → (T : Nat → Bool) → (K : Nat → Option KTy) → (outs : List Bool) → tchkC t T K = some outs →
      (ν1 ν2 : AEnv) → ER T ν1 ν2 → KE K ν1 → KE K ν2 → RelM o1 o2 (OR outs) (exec fm cx t ν1) (exec fm cx t ν2)
  | .done c as, T, K, outs, h, ν1, ν2, hν, _, _ => by
    simp only [tchkC, Option.some.injEq] at h; subst h
    exact relM_pure ⟨rfl, vra_map hν as⟩
  | .bid g res k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    simp only [exec]
    have hb : ∀ ν : AEnv, KE K ν → KE (kbind K res 3 [kScalar32, kScalar32, kScalar32]) (bindN ν res (bidVals cx g)) :=
      fun ν hk => ke_bind hk (fun i κ hκ => by
        match i, hκ with
        | 0, hκ | 1, hκ | 2, hκ =>
          simp only [kScalar32, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hκ; subst hκ
          cases g <;> exact pft_scalar _ _
        | _ + 3, hκ => simp at hκ) res 3 (by cases g <;> rfl)
    exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν (vra_refl _ _) res 3 (by cases g <;> rfl)) (hb _ hk1) (hb _ hk2)
  | .pure s args res n k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    cases hty : (if n = 1 then tyOf s (args.map K) else none) with
    | some κ =>
      rw [hty] at h
      have hn : n = 1 := by
        by_cases hn : n = 1
        · exact hn
        · rw [if_neg hn] at hty; cases hty
      subst hn
      rw [if_pos rfl] at hty
      obtain ⟨r1, hr1, hp1⟩ := tyOf_soundA fm s K ν1 hk1 args hty
      obtain ⟨r2, hr2, hp2⟩ := tyOf_soundA fm s K ν2 hk2 args hty
      have hr2' := hr2
      simp only [exec, hr1, hr2, List.length_singleton, if_true]
      refine exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν (vra_one (fun h0 => ?_) (fun _ => sim_of_pft hp1 hp2)) res 1 rfl)
        (ke_bind hk1 (fun i κ' h' => ?_) res 1 rfl) (ke_bind hk2 (fun i κ' h' => ?_) res 1 rfl)
      · have hall : (args.map T).all (!·) = true := by
          rw [List.all_eq_true]
          intro b hb
          have := List.any_eq_false.mp h0 b hb
          cases b
          · rfl
          · exact absurd rfl this
        rw [map_untainted hν hall, hr2'] at hr1
        simp only [Except.ok.injEq, List.cons.injEq, and_true] at hr1
        exact hr1.symm
      · match i, h' with | 0, h' => simp at h'; subst h'; simpa using hp1
      · match i, h' with | 0, h' => simp at h'; subst h'; simpa using hp2
    | none =>
      rw [hty] at h
      simp only at h
      split at h
      · rename_i hall
        have e := map_untainted hν hall
        simp only [exec]
        rw [← e]
        cases hp : pureStep fm s.toOp (args.map ν1.get) with
        | error err => exact relM_fail
        | ok rs =>
          simp only
          by_cases hl : rs.length = n
          · rw [if_pos hl, if_pos hl]
            exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν (vra_refl _ _) res n hl)
              (ke_bind_none hk1 _ res n hl) (ke_bind_none hk2 _ res n hl)
          · rw [if_neg hl]; exact relM_fail
      · split at h
        · rename_i _ hsim
          simp only [Bool.and_eq_true, beq_iff_eq] at hsim
          obtain ⟨hop, hn⟩ := hsim
          subst hn
          simp only [exec]
          cases hp : pureStep fm s.toOp (args.map ν1.get) with
          | error err => exact relM_fail
          | ok rs1 =>
            obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm hm s.toOp (args.map T) _ _ (vra_map hν args) (by simp) hop rs1 hp
            rw [e2]
            simp only
            by_cases hl : rs1.length = 1
            · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
              exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν hv res 1 hl)
                (ke_bind_none hk1 _ res 1 hl) (ke_bind_none hk2 _ res 1 (hv.1 ▸ hl))
            · rw [if_neg hl]; exact relM_fail
        · cases h
  | .mem s args res n k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    split at h
    · rename_i hok
      simp only [exec]
      refine relM_bind (memStep_rel fm s (args.map T) _ _ (vra_map hν args) (by simp) hok n) fun rs1 rs2 hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1 ▸ hl)]
        exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν hrs res n hl)
          (ke_bind_none hk1 _ res n hl) (ke_bind_none hk2 _ res n (hrs.1 ▸ hl))
      · rw [if_neg hl]; exact relM_ub
    · cases h
  | .mov srcs res k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    simp only [exec]
    exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν (vra_map hν srcs) res srcs.length (by simp))
      (ke_bind hk1 (ke_map hk1 srcs) res _ (by simp)) (ke_bind hk2 (ke_map hk2 srcs) res _ (by simp))
  | .ite c tt ee, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    split at h
    · split at h
      · rename_i cs1 srcs1 r1 k1 cs2 srcs2 r2 k2 hp1 hp2
        split at h
        · rename_i hcond
          obtain ⟨hcl, hr, hkk, hlen⟩ := hcond
          subst hr hkk
          split at h
          · rename_i K1 K2 hK1 hK2
            split at h
            · rename_i hc2
              obtain ⟨hsrc, hsome, hfr1, hfr2⟩ := hc2
              have hsz : sizeOf k1 < sizeOf tt := by
                rw [peel_sound _ _ _ _ _ hp1]; exact sizeOf_unpeel_lt _ _ _ _
              have main : ∀ W1 W2 : List Val, W1.length = srcs1.length → W2.length = srcs1.length →
                  (∀ i κ, (srcs1.map K1).getD i none = some κ → PFT (W1.getD i default) κ) →
                  (∀ i κ, (srcs1.map K1).getD i none = some κ → PFT (W2.getD i default) κ) →
                  RelM o1 o2 (OR outs) (exec fm cx k1 (bindN ν1 r1 W1)) (exec fm cx k1 (bindN ν2 r1 W2)) := by
                intro W1 W2 hl1 hl2 hw1 hw2
                have hv := vra_typed (ks := srcs1.map K1) (by simpa using hl1) (by simpa using hl2) hsome hw1 hw2
                simp only [List.length_map] at hv
                exact exec_relC fm hm cx k1 _ _ _ h _ _ (er_bind hν hv r1 _ hl1)
                  (ke_bind hk1 hw1 r1 _ hl1) (ke_bind hk2 hw2 r1 _ hl2)
              have red : ∀ ν : AEnv, KE K ν → ∃ W : List Val, exec fm cx (.ite c tt ee) ν = exec fm cx k1 (bindN ν r1 W) ∧
                  W.length = srcs1.length ∧ ∀ i κ, (srcs1.map K1).getD i none = some κ → PFT (W.getD i default) κ := by
                intro ν hk
                obtain ⟨κc, hκc, h1c⟩ : ∃ κc, K c = some κc ∧ κc.2.2 = 1 := by
                  cases hq : K c with
                  | none => rw [hq] at hcl; cases hcl
                  | some κc => rw [hq] at hcl; exact ⟨κc, rfl, by simpa using hcl⟩
                obtain ⟨tc, hvc, -, -, hsz1, hpc⟩ := hk c κc hκc
                rw [exec_ite_pf fm cx c tt ee ν tc hvc (by rw [hsz1, h1c]) hpc]
                split
                · obtain ⟨W, he, hl, hw⟩ := branch_cont fm cx cs1 srcs1 r1 k1 K K1 ν hK1 hk hfr1
                  rw [peel_sound _ _ _ _ _ hp1]; exact ⟨W, he, hl, hw⟩
                · obtain ⟨W, he, hl, hw⟩ := branch_cont fm cx cs2 srcs2 r1 k1 K K2 ν hK2 hk (by rw [← hlen]; exact hfr2)
                  rw [peel_sound _ _ _ _ _ hp2]
                  exact ⟨W, he, hl.trans hlen.symm, by rw [hsrc]; exact hw⟩
              obtain ⟨W1, e1, l1, w1⟩ := red ν1 hk1
              obtain ⟨W2, e2, l2, w2⟩ := red ν2 hk2
              rw [e1, e2]
              exact main W1 W2 l1 l2 w1 w2
            · cases h
          · cases h
        · cases h
      · cases h
    · rename_i hc
      have e : ν1 c = ν2 c := er_untainted hν (by simpa using hc)
      split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relM_bind_eq relM_liftEq fun ct => relM_bind_eq relM_liftEq fun bb => ?_
        exact relM_bool_match _
          (relM_mono (exec_relC fm hm cx tt _ _ _ ha _ _ hν hk1 hk2) fun _ _ hr => or_mono hr (tle_join_l a b))
          (relM_mono (exec_relC fm hm cx ee _ _ _ hb _ _ hν hk1 hk2) fun _ _ hr => or_mono hr (tle_join_r a b))
      · cases h
  | .loop uns lb ub st init iv body res n k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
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
        refine relM_bind (R := fun a b => a = b ∧ forBounds uns (ν2 lb) (ν2 ub) (ν2 st) = .ok a)
          (relM_lift fun a ha => ⟨a, ha, rfl, ha⟩) fun x x' hx => ?_
        obtain ⟨rfl, hfb⟩ := hx
        obtain ⟨el, lo, hi, stp, maxv, bound⟩ := x
        have hel : el = (ν2 lb).tileD.elem := forBounds_elem hfb
        have hkb : ∀ ν : AEnv, ν lb = ν2 lb → KE K ν → ∀ (i : Int) (cs : List Val), cs.length = init.length →
            KE (kbind K iv (init.length + 1) (ivK (K lb) :: List.replicate init.length none))
              (bindN ν iv (scalarTile el (ofInt el.width i) :: cs)) := by
          intro ν hνlb hk i cs hl
          refine ke_bind hk (fun j κ hj => ?_) iv _ (by simp [hl])
          match j, hj with
          | 0, hj =>
            simp only [List.getD_cons_zero] at hj
            cases hq : K lb with
            | none => rw [hq] at hj; cases hj
            | some κl =>
              obtain ⟨s', e', n'⟩ := κl
              rw [hq] at hj
              simp only [ivK, Option.some.injEq] at hj; subst hj
              obtain ⟨tl, htl, -, hte, -, -⟩ := hk lb _ hq
              have : el = e' := by rw [hel, ← hνlb, htl]; exact hte
              subst this; exact pft_scalar _ _
          | j + 1, hj =>
            simp only [List.getD_cons_succ] at hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hj; split at hj <;> cases hj
        refine relM_bind (loopIter_rel _ _ c stp hi maxv ?_ bound lo _ _ (vra_mono (vra_map hν init) hge))
          fun vs1 vs2 hvs => ?_
        · intro i cs1 cs2 hcs
          by_cases hl : cs1.length = init.length
          · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
            exact relM_mono (exec_relC fm hm cx body _ _ _ hy _ _
              (er_bind hν (vra_cons_false hcs _) iv (init.length + 1) (by simp [hl]))
              (hkb ν1 e1 hk1 i cs1 hl) (hkb ν2 rfl hk2 i cs2 (hcs.1 ▸ hl))) fun _ _ hr => or_mono hr hle
          · rw [if_neg hl]; exact relM_fail
        · by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
            exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν hvs res n hl)
              (ke_bind_none hk1 _ res n hl) (ke_bind_none hk2 _ res n (hvs.1 ▸ hl))
          · rw [if_neg hl]; exact relM_fail
      · cases h
  | .wloop init bargs body res n k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    split at h
    · rename_i c hc
      obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
      have hge := fixLoop_ge _ _ _ _ hc
      simp only [exec]
      refine relM_bind (loopWhile_rel _ _ c ?_ loopBound _ _ (vra_mono (vra_map hν init) hge)) fun r1 r2 hr => ?_
      · intro cs1 cs2 hcs
        by_cases hl : cs1.length = init.length
        · rw [if_pos hl, if_pos (hcs.1 ▸ hl)]
          exact relM_mono (exec_relC fm hm cx body _ _ _ hy _ _ (er_bind hν hcs bargs init.length hl)
            (ke_bind_none hk1 _ _ _ hl) (ke_bind_none hk2 _ _ _ (hcs.1 ▸ hl))) fun _ _ hr => or_mono hr hle
        · rw [if_neg hl]; exact relM_fail
      · match r1, r2, hr with
        | none, none, _ => exact relM_pure ⟨rfl, vra_refl _ _⟩
        | some vs1, some vs2, hvs =>
          simp only
          by_cases hl : vs1.length = n
          · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
            exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν hvs res n hl)
              (ke_bind_none hk1 _ _ _ hl) (ke_bind_none hk2 _ _ _ (hvs.1 ▸ hl))
          · rw [if_neg hl]; exact relM_fail
    · cases h
  | .red s args bargs body res k, T, K, outs, h, ν1, ν2, hν, hk1, hk2 => by
    simp only [tchkC] at h
    split at h
    · rename_i hok
      have hok' := hok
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
        have hc : ∀ ν : AEnv, ∀ acc x, (fun xs => if xs.length = bargs.length then
            exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
            else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fm (floatKey s'.toOp) acc [x]]) := by
          intro ν acc x
          simp only [List.length_cons, List.length_nil, hb, ite_true]
          rw [comb_red fm cx s' _ r hf (by simp_all) ν acc x]
          rfl
        simp only [exec, hred, List.map_cons, List.map_nil]
        refine relM_bind (reduceRun_rel fm s.toOp (floatKey s'.toOp) hid _ _ (vr_sim (hν a)) _ _ (hc ν1) (hc ν2))
          fun vs1 vs2 hvs => ?_
        by_cases hl : vs1.length = s.outs.length
        · rw [if_pos hl, if_pos (hvs.1 ▸ hl)]
          exact exec_relC fm hm cx k _ _ _ h _ _ (er_bind hν (by rw [ho]; exact hvs) res _ hl)
            (ke_bind_none hk1 _ _ _ hl) (ke_bind_none hk2 _ _ _ (hvs.1 ▸ hl))
        · rw [if_neg hl]; exact relM_fail
    · cases h
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)

end TIV.Meta

/-! ### Launch-level glue -/

namespace TIV.Meta

open TIV TIV.Sem TIV.Contract

variable {o1 o2 : Oracle}

/-- Static types of the parameters: every tile-typed parameter is a scalar of its element type. -/
def paramK (Kn : Kernel) (a : Nat) : Option KTy :=
  match Kn.params[a]? with
  | some (.tile _ e) => some ([], e, 1)
  | _ => none

theorem ke_params (Kn : Kernel) (L : Launch) : KE (paramK Kn) (bindN (fun _ => default) 0 (paramVals Kn L)) := by
  intro a κ hκ
  unfold paramK at hκ
  have hl : (paramVals Kn L).length = Kn.params.length := by simp [paramVals]
  rw [bindN_apply, hl]
  cases hp : Kn.params[a]? with
  | none => rw [hp] at hκ; cases hκ
  | some t =>
    rw [hp] at hκ
    have ha : a < Kn.params.length := by
      by_cases h : a < Kn.params.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hp; cases hp
    simp only [Nat.zero_le, true_and, Nat.zero_add, ha, if_true, Nat.sub_zero]
    simp only [paramVals, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hp, Option.map_some, Option.getD_some]
    cases t with
    | tile sh e =>
      simp only [Option.some.injEq] at hκ; subst hκ
      generalize L.args[a]?.getD (LArg.int 0) = x
      cases x <;> exact pft_scalar _ _
    | _ => cases hκ

theorem runBlocks_relC (fm : FloatModel) (hm : MmaSize fm) (Kn : Kernel) (L L' : Launch) (T : Nat → Bool)
    (outs : List Bool) (ht : tchkC Kn.body T (paramK Kn) = some outs) (hg : L.grid = L'.grid)
    (hν : ER T (bindN (fun _ => default) 0 (paramVals Kn L)) (bindN (fun _ => default) 0 (paramVals Kn L'))) :
    ∀ k, RelM o1 o2 (fun _ _ => True) (runBlocks fm Kn L k) (runBlocks fm Kn L' k) := by
  intro k
  induction k with
  | zero => exact relM_pure trivial
  | succ k ih =>
    simp only [runBlocks]
    refine relM_bind ih fun _ _ _ => relM_bind (relM_setBlk (relM_pure (R := fun _ _ : Unit => True) trivial)) fun _ _ _ => ?_
    rw [← hg]
    refine relM_bind (exec_relC fm hm _ Kn.body T _ outs ht _ _ hν (ke_params Kn L) (ke_params Kn L')) fun r1 r2 hr => ?_
    obtain ⟨c1, v1⟩ := r1
    obtain ⟨c2, v2⟩ := r2
    obtain ⟨hc, -⟩ := hr
    simp only at hc
    subst hc
    cases c1 with
    | ret => exact relM_pure trivial
    | next => exact relM_pure trivial
    | _ => exact relM_ub

theorem defined_of_taint_argsC (fm : FloatModel) (hm : MmaSize fm) (P : Op) (L L' : Launch) (Kn : Kernel)
    (hK : elabKernel P = some Kn) (T : Nat → Bool) (outs : List Bool) (ht : tchkC Kn.body T (paramK Kn) = some outs)
    (hs : allocShapes L = allocShapes L') (hg : L.grid = L'.grid)
    (hν : ER T (bindN (fun _ => default) 0 (paramVals Kn L)) (bindN (fun _ => default) 0 (paramVals Kn L')))
    (s : HS) (hrun : handle Oracle.canonical (program fm P L) L.initState = (.ok (), s))
    (hrf : RaceFree s.trace.toList) : Defined fm P L' := by
  intro o _
  have hinit : HSR L.initState L'.initState :=
    ⟨layout_shape_eq hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrel : RelM Oracle.canonical o (fun _ _ => True) (program fm P L) (program fm P L') := by
    simp only [program, hK]
    rw [← hg]
    exact runBlocks_relC fm hm Kn L L' T outs ht hg hν _
  obtain ⟨a2, s2, h2, -, hs2⟩ := hrel L.initState L'.initState hinit () s hrun
  show (handle o (program fm P L') L'.initState).1 = _ ∧ RaceFree (handle o (program fm P L') L'.initState).2.trace.toList
  rw [h2]
  exact ⟨rfl, raceFree_strip hs2.tr hrf⟩

/-- **Decidable `TIVSafe` with unbounded integer arguments that may steer control.** -/
def safeTC (c : Contract) (P : Op) : Bool :=
  match elabKernel P with
  | none => false
  | some Kn =>
    boundedT c && c.relations.isEmpty && (tchkC Kn.body (freeIdx c) (paramK Kn)).isSome &&
      (argCandsT c).all fun args =>
        match handle Oracle.canonical (program execModel P (zeroLaunch c args)) (zeroLaunch c args).initState with
        | (.ok (), s) => raceFreeFast s.trace.toList
        | _ => false

theorem safe_of_safeTC (c : Contract) (P : Op) (h : safeTC c P = true) :
    TIVSafe P (fun L => c.admitsLaunch L = true) := by
  intro L hL
  unfold safeTC at h
  split at h
  · cases h
  · rename_i Kn hK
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
      refine defined_of_taint_argsC execModel execModel_mmaSize P (zeroLaunch c args') L Kn hK (freeIdx c) outs ht hsh hg
        ?_ s hs (raceFreeFast_sound _ hc)
      refine er_params Kn hsh (freeIdx c) fun i hi => ?_
      simp only [zeroLaunch, args', List.getD_eq_getElem?_getD, List.getElem?_mapIdx, hi]
      cases L.args[i]? <;> simp
    · cases hc

end TIV.Meta
