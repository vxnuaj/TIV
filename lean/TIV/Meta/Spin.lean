/-
Spin loops (contended locks, step d). A lock acquire elaborates to a `loop` whose body
joins the carried tokens, makes a compare-and-swap, compares its result with a constant and
continues when they are equal, else breaks, carrying the compare-and-swap's token.

This file characterizes one run of such a loop under any oracle: every continuing iteration is a
failed compare-and-swap lane (it read a nonzero value and wrote it back), and the breaking iteration
is the loop's one matched compare-and-swap. `Rename` then relates two runs whose iteration counts
differ.
-/
import TIV.Meta.Rename

namespace TIV.Meta.Ren

open TIV TIV.Sem TIV.Meta

/-- The spin loop body of a lock acquire (as elaborated): join the carried tokens, compare-and-swap,
compare the result with a constant, continue when equal, else break, carrying the CAS token. -/
def spinBody (sj sc sk : Sig) (b j cr cc x p c v m one : Nat) : STree :=
  .pure sj [b, b + 1, b + 2] j 1 (.mem sc [p, c, v, m, j] cr 2 (.pure sk [cr, one] cc 1
    (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1])) (.done .brk [cr + 1, cr + 1, cr + 1]))))

/-- The lane function of an integer comparison. -/
def cmpF (op : Op) (w : Nat) (x y : Nat) : Lane :=
  .v (if cmpPred ((enumV op "comparison_predicate").getD "") (interp (isSigned op) w x) (interp (isSigned op) w y) then 1 else 0)

theorem pureStep_cmpi (fm : FloatModel) (op : Op) (h : op.short = "cmpi") (a b : Tile) :
    ∃ sh el, pureStep fm op [.tile a, .tile b] = .ok [.tile (Tile.mk sh el (zipLanes a b (lift2 (cmpF op a.elem.width))))] := by
  unfold pureStep; simp only [h]
  exact ⟨_, _, rfl⟩

/-- The two events of an active compare-and-swap lane `i` reading `x`. -/
def casRd (s : HS) (a : MemAttr) (i ad x : Nat) (D : List Nat) : Event := { s with attr := { a with rmw := some i } }.event .read ad x D
def casWr (s : HS) (a : MemAttr) (i ad w : Nat) (D : List Nat) : Event := { s with attr := { a with rmw := some i } }.event .write ad w D

/-- What a compare-and-swap's lanes do: no active lane leaves the trace alone; one active lane `i`
reads `x` and writes its compare-and-swap value. -/
structure CasRun (o : Oracle) (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (D : List Nat) (is : List Nat)
    (acc L : Array Lane) (s s' : HS) : Prop where
  next : s'.next = s.next
  cur : s'.cur = s.cur
  blk : s'.blk = s.blk
  allocs : s'.allocs = s.allocs
  nunspec : s'.nunspec = s.nunspec
  nreduce : s'.nreduce = s.nreduce
  attr : s'.attr = {}
  size : L.size = acc.size + is.length
  pre : ∀ k < acc.size, L[k]! = acc[k]!
  lanes : (is.filter (laneActive m) = [] ∧ s'.trace.toList = s.trace.toList ∧ ∀ k < is.length, L[acc.size + k]! = cmp.lanes[is[k]!]!) ∨
    ∃ k < is.length, is.filter (laneActive m) = [is[k]!] ∧ ∃ x,
      s'.trace.toList = s.trace.toList ++ [casRd s a is[k]! p.lanes[is[k]!]!.bits x D,
        casWr s a is[k]! p.lanes[is[k]!]!.bits (casW cmp.lanes[is[k]!]!.bits val.lanes[is[k]!]!.bits x) D] ∧
      x = o.answer { s with attr := { a with rmw := some is[k]! } } ({ s with attr := { a with rmw := some is[k]! } }.readEv p.lanes[is[k]!]!.bits D) ∧
      L[acc.size + k]! = .v x ∧ ∀ k' < is.length, k' ≠ k → L[acc.size + k']! = cmp.lanes[is[k']!]!

theorem push_get_lt {a : Array Lane} {x : Lane} {k : Nat} (hk : k < a.size) : (a.push x)[k]! = a[k]! := by
  rw [getElem!_pos (a.push x) k (by simp; omega), getElem!_pos a k hk, Array.getElem_push_lt]

theorem push_get_eq {a : Array Lane} {x : Lane} : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp)]; simp

theorem casLanes_run (o : Oracle) (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (D : List Nat) :
    ∀ (is : List Nat) (acc : Array Lane) (s : HS) (L : Array Lane) (s' : HS), s.attr = {} →
      (is.filter (laneActive m)).length ≤ 1 →
      handle o (casLanes a p cmp val m pe D is acc) s = (.ok L, s') → CasRun o a p cmp val m D is acc L s s' := by
  intro is
  induction is with
  | nil =>
    intro acc s L s' hat _ h
    simp only [casLanes, pure, handle] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hat, by simp, fun _ _ => rfl, Or.inl ⟨rfl, rfl, fun k hk => by simp at hk⟩⟩
  | cons i is ih =>
    intro acc s L s' hat hf h
    simp only [casLanes] at h
    by_cases hi : laneActive m i = true
    · rw [if_pos hi] at h
      have hf' : is.filter (laneActive m) = [] := by
        simp only [List.filter_cons, hi, ite_true, List.length_cons] at hf
        exact List.eq_nil_of_length_eq_zero (by omega)
      change handle o (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe D fun x =>
          .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (casW cmp.lanes[i]!.bits val.lanes[i]!.bits x) D
            (casLanes a p cmp val m pe D is (acc.push (.v x)))))) s = _ at h
      simp only [handle] at h
      split at h
      · cases h
      · rename_i hacc
        split at h
        · cases h
        · rename_i hacc2
          let t := { s with attr := { a with rmw := some i } }
          let x := o.answer t (t.readEv p.lanes[i]!.bits D)
          let u := t.pushRead (t.readEv p.lanes[i]!.bits D) x
          let w := casW cmp.lanes[i]!.bits val.lanes[i]!.bits x
          let u' := { u with attr := { a with rmw := some i } }.pushWrite p.lanes[i]!.bits w D
          have hu' : u'.attr = {} := rfl
          have ihr := ih (acc.push (.v x)) u' L s' hu' (by rw [hf']; simp) h
          obtain ⟨n1, c1, b1, a1, u1, r1, at1, sz, pr, ln⟩ := ihr
          refine ⟨n1, c1, b1, a1, u1, r1, at1, by rw [sz]; simp; omega, fun k hk => ?_, Or.inr ⟨0, by simp, ?_, x, ?_, rfl, ?_, ?_⟩⟩
          · rw [pr k (by simp; omega)]; exact push_get_lt hk
          · simp [List.filter_cons, hi, hf']
          · rcases ln with ⟨_, ht, _⟩ | ⟨k, hk, hk', _⟩
            · rw [ht]; simp [u', u, t, HS.pushWrite, HS.pushRead, casRd, casWr, HS.readEv, HS.event]; try rfl
            · rw [hf'] at hk'; simp at hk'
          · rw [Nat.add_zero, pr acc.size (by simp), push_get_eq]
          · intro k' hk' hne
            rcases ln with ⟨_, _, hl⟩ | ⟨k, hk, hk', _⟩
            · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
              have := hl k'' (by simp at hk'; omega)
              simp only [Array.size_push] at this
              rw [show acc.size + (k'' + 1) = acc.size + 1 + k'' by omega, this]; simp
            · rw [hf'] at hk'; simp at hk'
    · rw [if_neg hi] at h
      have hfeq : (i :: is).filter (laneActive m) = is.filter (laneActive m) := by simp [List.filter_cons, hi]
      have ihr := ih (acc.push cmp.lanes[i]!) s L s' hat (by rw [← hfeq]; exact hf) h
      obtain ⟨n1, c1, b1, a1, u1, r1, at1, sz, pr, ln⟩ := ihr
      refine ⟨n1, c1, b1, a1, u1, r1, at1, by rw [sz]; simp; omega, fun k hk => ?_, ?_⟩
      · rw [pr k (by simp; omega)]; exact push_get_lt hk
      · rcases ln with ⟨hn, ht, hl⟩ | ⟨k, hk, hk', x, ht, hx, hlk, hl⟩
        · refine Or.inl ⟨by rw [hfeq]; exact hn, ht, fun k hk => ?_⟩
          match k with
          | 0 => rw [Nat.add_zero, pr acc.size (by simp), push_get_eq]; rfl
          | k + 1 =>
            have := hl k (by simp at hk; omega)
            simp only [Array.size_push] at this
            rw [show acc.size + (k + 1) = acc.size + 1 + k by omega, this]; simp
        · refine Or.inr ⟨k + 1, by simp; omega, by rw [hfeq, hk']; simp, x, by simpa using ht, by simpa using hx, ?_, ?_⟩
          · simp only [Array.size_push] at hlk; rw [show acc.size + (k + 1) = acc.size + 1 + k by omega, hlk]
          · intro k' hk' hne
            match k' with
            | 0 => rw [Nat.add_zero, pr acc.size (by simp), push_get_eq]; rfl
            | k' + 1 =>
              have := hl k' (by simp at hk'; omega) (by omega)
              simp only [Array.size_push] at this
              rw [show acc.size + (k' + 1) = acc.size + 1 + k' by omega, this]; simp

theorem casStep_run (o : Oracle) (a : MemAttr) (p cmp val : Tile) (ms ds : List Val) (s : HS) (rs : List Val) (s' : HS)
    (hat : s.attr = {}) (h : handle o (casStep a p cmp val ms ds) s = (.ok rs, s')) :
    ∃ mm pe, atomicPre p [cmp, val] ms ds = .ok (mm, pe, tokenDeps ds) ∧ ∃ L,
      rs = [.tile { cmp with lanes := L }, .token (s.next :: tokenDeps ds)] ∧
      CasRun o a p cmp val mm (tokenDeps ds) (List.range p.lanes.size) #[] L s.fresh s' := by
  unfold casStep at h
  rw [handle_bind, handle_lift] at h
  cases hpre : atomicPre p [cmp, val] ms ds with
  | error e => rw [hpre] at h; cases h
  | ok t =>
    rw [hpre] at h
    obtain ⟨mm, pe, D⟩ := t
    have hD : D = tokenDeps ds := Tok.atomicPre_deps hpre
    have h1 : (activeAddrs p mm).length ≤ 1 := Tok.atomicPre_nodup hpre
    subst hD
    simp only at h
    change handle o (Eff.fresh fun i => casLanes a p cmp val mm pe (tokenDeps ds) (List.range p.lanes.size) #[] >>= fun lanes =>
      (pure [Val.tile { cmp with lanes }, Val.token (i :: tokenDeps ds)] : M (List Val))) s = _ at h
    simp only [handle] at h
    rw [handle_bind] at h
    split at h
    · rename_i L s2 hL
      simp only [pure, handle, Prod.mk.injEq] at h
      obtain ⟨h1', h2'⟩ := h
      cases h1'; subst h2'
      refine ⟨mm, pe, rfl, L, rfl, casLanes_run o a p cmp val mm pe _ _ _ _ _ _ (by simp [HS.fresh, hat]) ?_ hL⟩
      simpa [activeAddrs] using h1
    · cases h

/-- The static shape of a spin loop body: the operations, the compare's predicate, the operand
segments, and atoms that the body's bindings do not overwrite. -/
structure SpinShape (sj sc sk : Sig) (b j cr cc p c v m one : Nat) : Prop where
  hj : sj.toOp.short = "join_tokens"
  hc : sc.toOp.short = "atomic_cas_tko"
  hk : sk.toOp.short = "cmpi"
  segs : segsOf sc.toOp = [1, 1, 1, 1, 1]
  pred : (enumV sk.toOp "comparison_predicate").getD "" = "equal"
  outer : ∀ y ∈ [p, c, v, m, one], y ≠ b ∧ y ≠ b + 1 ∧ y ≠ b + 2 ∧ y ≠ j
  one_cr : one ≠ cr ∧ one ≠ cr + 1
  cc_cr : cc ≠ cr + 1

theorem bindN3 (ν : AEnv) (b : Nat) (x0 x1 x2 : Val) :
    [b, b + 1, b + 2].map (bindN ν b [x0, x1, x2]).get = [x0, x1, x2] := by
  simp only [AEnv.get, bindN, AEnv.set, List.map_cons, List.map_nil]
  simp (config := { decide := true }) [show b + 2 ≠ b by omega, show b + 2 ≠ b + 1 by omega, show b + 1 ≠ b by omega,
    show b ≠ b + 1 + 1 by omega, show b + 1 ≠ b + 1 + 1 by omega]

theorem bindN_out (ν : AEnv) (res : Nat) (vs : List Val) (y : Nat) (h : ¬ (res ≤ y ∧ y < res + vs.length)) :
    bindN ν res vs y = ν y := by
  rw [bindN_apply, if_neg h]

/-- The spin body runs its compare-and-swap, then a pure tail. -/
theorem spin_body_eq (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (ν : AEnv) (x0 x1 x2 : Val) :
    let ν1 := bindN ν b [x0, x1, x2]
    let D := tokU [x0, x1, x2]
    let ν2 := bindN ν1 j [.token D]
    exec fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν1 =
      (casStep (memAttrOf sc.toOp) (ν p).tileD (ν c).tileD (ν v).tileD [ν m] [.token D] >>= fun rs =>
        if rs.length = 2 then exec fm cx (.pure sk [cr, one] cc 1
          (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1])) (.done .brk [cr + 1, cr + 1, cr + 1]))) (bindN ν2 cr rs)
        else liftM (ub "result count" : PM (SCtrl × List Val))) := by
  intro ν1 D ν2
  have hout : ∀ y ∈ [p, c, v, m, one], ν2 y = ν y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hs.outer y hy
    simp only [ν2, ν1]
    rw [bindN_out _ _ _ _ (by simp; omega), bindN_out _ _ _ _ (by simp; omega)]
  simp only [spinBody, exec]
  rw [bindN3, pureStep_join fm _ hs.hj]
  simp only [List.length_cons, List.length_nil, ite_true]
  show (memStep fm sc.toOp ([p, c, v, m, j].map ν2.get) >>= _) = _
  have hv : [p, c, v, m, j].map ν2.get = [ν p, ν c, ν v, ν m, .token D] := by
    simp only [List.map_cons, List.map_nil, AEnv.get]
    rw [hout p (by simp), hout c (by simp), hout v (by simp), hout m (by simp)]
    simp [ν2, bindN, AEnv.set]
  rw [hv]
  unfold memStep
  simp only [hs.hc, hs.segs]
  rfl

/-- The tail of an iteration: compare the compare-and-swap result `R` with the constant `One`, then
continue or break carrying the token `tk`. -/
theorem spin_tail (o : Oracle) (fm : FloatModel) (cx : Ctx) {sk : Sig} {cr cc x one : Nat} (hk : sk.toOp.short = "cmpi")
    (hcr : one ≠ cr ∧ one ≠ cr + 1) (hcc : cc ≠ cr + 1) (ν : AEnv) (R One : Tile) (hone : ν one = .tile One) (tk : Val)
    (s : HS) (res : SCtrl × List Val) (s' : HS)
    (h : handle o (exec fm cx (.pure sk [cr, one] cc 1 (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1]))
      (.done .brk [cr + 1, cr + 1, cr + 1]))) (bindN ν cr [.tile R, tk])) s = (.ok res, s')) :
    s' = s ∧ ∃ sh el bit, condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) = .ok bit ∧
      res = (if bit % 2 == 1 then .cont else .brk, [tk, tk, tk]) := by
  obtain ⟨sh, el, hp⟩ := pureStep_cmpi fm sk.toOp hk R One
  have g0 : [cr, one].map (bindN ν cr [.tile R, tk]).get = [.tile R, .tile One] := by
    simp only [List.map_cons, List.map_nil, AEnv.get]
    rw [bindN_out _ _ _ one (by simp; omega), hone]
    simp [bindN, AEnv.set]
  simp only [exec] at h
  rw [g0, hp] at h
  simp only [List.length_cons, List.length_nil, ite_true] at h
  let ν4 := bindN (bindN ν cr [.tile R, tk]) cc [.tile (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width))))]
  have hcc4 : ν4.get cc = .tile (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) := by
    simp [ν4, AEnv.get, bindN, AEnv.set]
  have htk : ν4 (cr + 1) = tk := by
    simp only [ν4]
    rw [bindN_out _ _ _ (cr + 1) (by simp; omega)]
    simp [bindN, AEnv.set]
  change handle o (exec fm cx (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1])) (.done .brk [cr + 1, cr + 1, cr + 1])) ν4) s = _ at h
  simp only [exec] at h
  rw [hcc4] at h
  rw [handle_bind, handle_lift] at h
  simp only [asTile, pure, Except.pure] at h
  rw [handle_bind, handle_lift] at h
  simp only [tileD_tile] at h
  cases hb : condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) with
  | error e => rw [hb] at h; cases h
  | ok bit =>
    rw [hb] at h
    simp only at h
    refine ⟨?_, sh, el, bit, hb, ?_⟩
    all_goals cases hbit : (bit % 2 == 1) <;> rw [hbit] at h <;>
      simp only [exec, bindN, pure, handle, List.map_cons, List.map_nil, AEnv.get, htk, Prod.mk.injEq] at h <;>
      first | exact h.2.symm | (simp only [Except.ok.injEq] at h; rw [← h.1]; simp)

theorem interp_ne_zero {sg : Bool} {w x : Nat} (hw : 1 ≤ w) (h : interp sg w x = interp sg w 1) : x ≠ 0 := by
  intro hx; subst hx
  unfold interp toSigned at h
  cases sg
  · simp at h
  · simp only [ite_true] at h
    have h1 : ¬ (0 ≥ 2 ^ (w - 1)) := by have := Nat.one_le_two_pow (n := w - 1); omega
    rw [if_neg h1] at h
    by_cases h2 : 1 ≥ 2 ^ (w - 1)
    · rw [if_pos h2] at h
      have : 2 ^ (w - 1) = 1 := by have := Nat.one_le_two_pow (n := w - 1); omega
      have hw1 : w - 1 = 0 := by
        rcases Nat.lt_or_ge 0 (w - 1) with hlt | hge
        · have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hlt; simp at this; omega
        · omega
      have : w = 1 := by omega
      subst this; simp at h
    · rw [if_neg h2] at h; simp at h

/-- A continuing comparison against the one-lane constant `One = [1]`: the result's lane 0 is a
value that is not 0. -/
theorem cont_lane0 {op : Op} (hp : (enumV op "comparison_predicate").getD "" = "equal") {R One : Tile}
    (hone : One.lanes = #[.v 1]) (hw : 1 ≤ R.elem.width) {sh : List Nat} {el : ElemTy} {bit : Nat}
    (hb : condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF op R.elem.width)))) = .ok bit) (hodd : (bit % 2 == 1) = true) :
    ∃ x, R.lanes[0]! = .v x ∧ x ≠ 0 := by
  unfold condBit at hb
  split at hb
  · rename_i hsz
    simp only [scalarBits, noPoison, bind, Except.bind, pure, Except.pure] at hb
    split at hb
    · cases hb
    · rename_i hnp
      simp only [Except.ok.injEq] at hb
      have hR : 0 < R.lanes.size := by
        simp only [zipLanes, Array.size_map, Array.size_zip, hone] at hsz; simp at hsz; omega
      have hl0 : (zipLanes R One (lift2 (cmpF op R.elem.width)))[0]! = lift2 (cmpF op R.elem.width) R.lanes[0]! (.v 1) := by
        simp only [zipLanes]
        rw [getElem!_pos _ 0 (by simp [hone]; omega), getElem!_pos R.lanes 0 hR]
        simp [hone]
      cases hr : R.lanes[0]! with
      | poison =>
        exfalso
        have hany : (zipLanes R One (lift2 (cmpF op R.elem.width))).any Lane.isPoison = true := by
          simp only [Array.any_eq_true]
          refine ⟨0, by rw [hsz]; omega, ?_⟩
          have := hl0; rw [hr] at this
          rw [getElem!_pos _ 0 (by rw [hsz]; omega)] at this
          simp [this, lift2, Lane.isPoison]
        rw [if_pos hany] at hnp
        simp [ub] at hnp
      | v x =>
        refine ⟨x, rfl, fun hx0 => ?_⟩
        rw [hr] at hl0
        simp only [lift2, cmpF, hp, cmpPred] at hl0
        rw [← hb] at hodd
        rw [hl0] at hodd
        have hne : ¬ (interp (isSigned op) R.elem.width x = interp (isSigned op) R.elem.width 1) := by
          subst hx0; intro h; exact interp_ne_zero hw h rfl
        simp [hne, Lane.bits] at hodd
  · cases hb

/-- A breaking comparison against `One = [1]`: lane 0 of the result is not a 1. -/
theorem brk_lane0 {op : Op} (hp : (enumV op "comparison_predicate").getD "" = "equal") {R One : Tile}
    (hone : One.lanes = #[.v 1]) {sh : List Nat} {el : ElemTy} {bit : Nat}
    (hb : condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF op R.elem.width)))) = .ok bit) (heven : (bit % 2 == 1) = false) :
    ∀ y, R.lanes[0]! = .v y → y ≠ 1 := by
  intro y hy hy1
  subst hy1
  unfold condBit at hb
  split at hb
  · rename_i hsz
    simp only [scalarBits, noPoison, bind, Except.bind, pure, Except.pure] at hb
    split at hb
    · cases hb
    · simp only [Except.ok.injEq] at hb
      have hR : 0 < R.lanes.size := by
        simp only [zipLanes, Array.size_map, Array.size_zip, hone] at hsz; simp at hsz; omega
      have hl0 : (zipLanes R One (lift2 (cmpF op R.elem.width)))[0]! = lift2 (cmpF op R.elem.width) R.lanes[0]! (.v 1) := by
        simp only [zipLanes]
        rw [getElem!_pos _ 0 (by simp [hone]; omega), getElem!_pos R.lanes 0 hR]
        simp [hone]
      rw [hy] at hl0
      simp only [lift2, cmpF, hp, cmpPred] at hl0
      rw [← hb, hl0] at heven
      simp [Lane.bits] at heven
  · cases hb

theorem zero_lane {C : Tile} (hcz : ∀ l ∈ C.lanes.toList, l = .v 0) (i : Nat) : C.lanes[i]! = .v 0 := by
  by_cases hi : i < C.lanes.size
  · rw [getElem!_pos C.lanes i hi]; exact hcz _ (by simp)
  · rw [getElem!_neg C.lanes i hi]; rfl

/-- **One iteration of a spin loop**, under any oracle: its compare-and-swap step, its result (the
step's token, three times), and a continuing iteration is a failed lane-0 compare-and-swap. -/
theorem spin_iter (o : Oracle) (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (ν : AEnv) (C One : Tile) (hc : ν c = .tile C)
    (hcz : ∀ l ∈ C.lanes.toList, l = .v 0) (hone : ν one = .tile One) (hone1 : One.lanes = #[.v 1]) (hw : 1 ≤ C.elem.width)
    (x0 x1 x2 : Val) (s : HS) (hat : s.attr = {}) (res : SCtrl × List Val) (s' : HS)
    (h : handle o (exec fm cx (spinBody sj sc sk b j cr cc x p c v m one) (bindN ν b [x0, x1, x2])) s = (.ok res, s')) :
    ∃ mm pe L, atomicPre (ν p).tileD [C, (ν v).tileD] [ν m] [.token (tokU [x0, x1, x2])] = .ok (mm, pe, tokU [x0, x1, x2]) ∧
      CasRun o (memAttrOf sc.toOp) (ν p).tileD C (ν v).tileD mm (tokU [x0, x1, x2]) (List.range (ν p).tileD.lanes.size) #[] L s.fresh s' ∧
      res.2 = [.token (s.next :: tokU [x0, x1, x2]), .token (s.next :: tokU [x0, x1, x2]), .token (s.next :: tokU [x0, x1, x2])] ∧
      (res.1 = .cont ∨ res.1 = .brk) ∧
      (res.1 = .brk → ∀ y, L[0]! = .v y → y ≠ 1) ∧
      (res.1 = .cont → ∃ x, x ≠ 0 ∧ L[0]! = .v x ∧ (List.range (ν p).tileD.lanes.size).filter (laneActive mm) = [0] ∧
        s'.trace.toList = s.trace.toList ++ [casRd s.fresh (memAttrOf sc.toOp) 0 (ν p).tileD.lanes[0]!.bits x (tokU [x0, x1, x2]),
          casWr s.fresh (memAttrOf sc.toOp) 0 (ν p).tileD.lanes[0]!.bits x (tokU [x0, x1, x2])]) := by
  rw [spin_body_eq fm cx hs ν x0 x1 x2, handle_bind] at h
  rw [hc] at h
  simp only [tileD_tile] at h
  split at h
  · rename_i rs s2 hcas
    obtain ⟨mm, pe, hpre, L, hrs, hrun⟩ := casStep_run o _ _ _ _ _ _ s rs s2 hat hcas
    simp only [tokenDeps] at hpre hrs hrun
    subst hrs
    simp only [List.length_cons, List.length_nil, ite_true] at h
    have hone' : (bindN (bindN ν b [x0, x1, x2]) j [.token (tokU [x0, x1, x2])]) one = .tile One := by
      obtain ⟨h1, h2, h3, h4⟩ := hs.outer one (by simp)
      rw [bindN_out _ _ _ _ (by simp; omega), bindN_out _ _ _ _ (by simp; omega), hone]
    obtain ⟨hst, sh, el, bit, hb, hres⟩ := spin_tail o fm cx hs.hk hs.one_cr hs.cc_cr _ { C with lanes := L } One hone' _ s2 res s' h
    subst hst
    refine ⟨mm, pe, L, hpre, hrun, by rw [hres], by rw [hres]; cases (bit % 2 == 1) <;> simp, fun hbrk => ?_, fun hcont => ?_⟩
    · have heven : (bit % 2 == 1) = false := by
        rw [hres] at hbrk; cases hh : (bit % 2 == 1) <;> rw [hh] at hbrk <;> simp_all
      exact brk_lane0 hs.pred hone1 hb heven
    have hodd : (bit % 2 == 1) = true := by
      rw [hres] at hcont; cases hh : (bit % 2 == 1) <;> rw [hh] at hcont <;> simp_all
    obtain ⟨y, hy, hy0⟩ := cont_lane0 hs.pred hone1 (by simpa using hw) hb hodd
    simp only at hy
    have hrg : ∀ k < (ν p).tileD.lanes.size, (List.range (ν p).tileD.lanes.size)[k]! = k := by
      intro k hk; simp [List.getElem!_eq_getElem?_getD, hk]
    have hn : 0 < (ν p).tileD.lanes.size := by
      apply Nat.pos_of_ne_zero; intro hz
      have hL : L.size = 0 := by have := hrun.size; simp at this; omega
      rw [getElem!_neg L 0 (by omega)] at hy
      cases hy; exact hy0 rfl
    rcases hrun.lanes with ⟨_, _, hl⟩ | ⟨k, hk, hk', z, ht, _, hlk, hl⟩
    · exfalso
      have := hl 0 (by simpa using hn)
      simp only [List.size_toArray, List.length_nil, Array.size_empty, Nat.add_zero, Nat.zero_add] at this
      rw [hy, hrg 0 hn, zero_lane hcz] at this
      cases this; exact hy0 rfl
    · have hk0 : k = 0 := by
        apply Classical.byContradiction; intro hne
        have := hl 0 (by simpa using hn) (Ne.symm hne)
        simp only [List.size_toArray, List.length_nil, Array.size_empty, Nat.add_zero, Nat.zero_add] at this
        rw [hy, hrg 0 hn, zero_lane hcz] at this
        cases this; exact hy0 rfl
      subst hk0
      simp only [Array.size_empty, Nat.add_zero, Nat.zero_add] at hlk
      rw [hy] at hlk
      cases hlk
      refine ⟨y, hy0, hy, by rw [hk', hrg 0 hn], ?_⟩
      rw [ht, hrg 0 hn]
      have hcw : casW (C.lanes[0]!.bits) ((ν v).tileD.lanes[0]!.bits) y = y := by
        rw [zero_lane hcz 0]; simp [casW, Lane.bits, hy0]
      rw [hcw]; rfl
  · simp at h

/-- Success of compare-and-swap lanes does not depend on the oracle, the trace, ids or tokens: only
on the allocations (through the access checks). The two runs' lanes have one poison pattern. -/
theorem casLanes_ok_transfer (o1 o2 : Oracle) (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (D1 D2 : List Nat) :
    ∀ (is : List Nat) (acc1 acc2 : Array Lane) (s1 s2 : HS) (L1 : Array Lane) (s1' : HS),
      s1.allocs.toList.map Alloc.shape = s2.allocs.toList.map Alloc.shape → pat acc1 = pat acc2 →
      handle o1 (casLanes a p cmp val m pe D1 is acc1) s1 = (.ok L1, s1') →
      ∃ L2 s2', handle o2 (casLanes a p cmp val m pe D2 is acc2) s2 = (.ok L2, s2') ∧ pat L1 = pat L2 ∧
        s2'.allocs = s2.allocs := by
  intro is
  induction is with
  | nil =>
    intro acc1 acc2 s1 s2 L1 s1' _ hp h
    simp only [casLanes, pure, handle] at h ⊢
    cases h
    exact ⟨acc2, s2, rfl, hp, rfl⟩
  | cons i is ih =>
    intro acc1 acc2 s1 s2 L1 s1' ha hp h
    simp only [casLanes] at h ⊢
    by_cases hi : laneActive m i = true
    · rw [if_pos hi] at h ⊢
      change handle o1 (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe D1 fun x =>
          .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (casW cmp.lanes[i]!.bits val.lanes[i]!.bits x) D1
            (casLanes a p cmp val m pe D1 is (acc1.push (.v x)))))) s1 = _ at h
      change ∃ L2 s2', handle o2 (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe D2 fun x =>
          .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (casW cmp.lanes[i]!.bits val.lanes[i]!.bits x) D2
            (casLanes a p cmp val m pe D2 is (acc2.push (.v x)))))) s2 = _ ∧ _ ∧ _
      simp only [handle] at h ⊢
      have e1 : access s2.allocs p.lanes[i]!.bits pe false = access s1.allocs p.lanes[i]!.bits pe false := (access_congr ha _ _ _).symm
      have e2 : access s2.allocs p.lanes[i]!.bits pe true = access s1.allocs p.lanes[i]!.bits pe true := (access_congr ha _ _ _).symm
      cases hacc : access s1.allocs p.lanes[i]!.bits pe false with
      | some err => simp only [hacc] at h; cases h
      | none =>
        simp only [hacc] at h
        simp only [e1, hacc]
        cases hacc2 : access s1.allocs p.lanes[i]!.bits pe true with
        | some err => simp only [HS.pushRead, hacc2] at h; cases h
        | none =>
          simp only [HS.pushRead, hacc2] at h
          simp only [HS.pushRead, e2, hacc2]
          exact ih _ _ _ _ L1 s1' (by simpa [HS.pushWrite] using ha) (by rw [pat_push, pat_push, hp]; rfl) h
    · rw [if_neg hi] at h ⊢
      exact ih _ _ _ _ L1 s1' ha (by rw [pat_push, pat_push, hp]) h

/-- The tail of an iteration, as an equation. -/
theorem spin_tail_eq (o : Oracle) (fm : FloatModel) (cx : Ctx) {sk : Sig} {cr cc x one : Nat} (hk : sk.toOp.short = "cmpi")
    (hcr : one ≠ cr ∧ one ≠ cr + 1) (hcc : cc ≠ cr + 1) (ν : AEnv) (R One : Tile) (hone : ν one = .tile One) (tk : Val) (s : HS) :
    ∃ sh el, handle o (exec fm cx (.pure sk [cr, one] cc 1 (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1]))
      (.done .brk [cr + 1, cr + 1, cr + 1]))) (bindN ν cr [.tile R, tk])) s =
      match condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) with
      | .ok bit => (.ok (if bit % 2 == 1 then .cont else .brk, [tk, tk, tk]), s)
      | .error e => (.error e.pure, s) := by
  obtain ⟨sh, el, hp⟩ := pureStep_cmpi fm sk.toOp hk R One
  refine ⟨sh, el, ?_⟩
  have g0 : [cr, one].map (bindN ν cr [.tile R, tk]).get = [.tile R, .tile One] := by
    simp only [List.map_cons, List.map_nil, AEnv.get]
    rw [bindN_out _ _ _ one (by simp; omega), hone]
    simp [bindN, AEnv.set]
  simp only [exec]
  rw [g0, hp]
  simp only [List.length_cons, List.length_nil, ite_true]
  let ν4 := bindN (bindN ν cr [.tile R, tk]) cc [.tile (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width))))]
  have hcc4 : ν4.get cc = .tile (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) := by
    simp [ν4, AEnv.get, bindN, AEnv.set]
  have htk : ν4 (cr + 1) = tk := by
    simp only [ν4]
    rw [bindN_out _ _ _ (cr + 1) (by simp; omega)]
    simp [bindN, AEnv.set]
  change handle o (exec fm cx (.ite cc (.mov [] x (.done .cont [cr + 1, cr + 1, cr + 1])) (.done .brk [cr + 1, cr + 1, cr + 1])) ν4) s = _
  simp only [exec]
  rw [hcc4, handle_bind, handle_lift]
  simp only [asTile, pure, Except.pure, tileD_tile]
  rw [handle_bind, handle_lift]
  cases hb : condBit (Tile.mk sh el (zipLanes R One (lift2 (cmpF sk.toOp R.elem.width)))) with
  | error e => rfl
  | ok bit =>
    cases hbit : (bit % 2 == 1) <;>
      simp [exec, bindN, pure, handle, AEnv.get, htk, hbit]

theorem condBit_ok_iff (t : Tile) :
    (∃ b, condBit t = .ok b) ↔ (t.lanes.size = 1 ∧ t.lanes.any Lane.isPoison = false) := by
  unfold condBit scalarBits noPoison
  by_cases h1 : t.lanes.size = 1
  · rw [if_pos h1]
    cases h2 : t.lanes.any Lane.isPoison
    · constructor
      · intro _; exact ⟨h1, rfl⟩
      · intro _; exact ⟨_, rfl⟩
    · constructor
      · rintro ⟨b, hb⟩; cases hb
      · rintro ⟨_, h⟩; cases h
  · rw [if_neg h1]; constructor
    · rintro ⟨b, hb⟩; simp [ub] at hb
    · rintro ⟨h, _⟩; exact absurd h h1

theorem any_poison_of_pat {a b : Array Lane} (hp : pat a = pat b) : a.any Lane.isPoison = b.any Lane.isPoison := by
  have h : a.toList.map Lane.isPoison = b.toList.map Lane.isPoison := hp
  have := congrArg (fun l => l.any id) h
  simp only [List.any_map] at this
  rw [← Array.any_toList, ← Array.any_toList]
  simpa using this

theorem condBit_isOk_of_pat {t1 t2 : Tile} (hs : t1.lanes.size = t2.lanes.size) (hp : pat t1.lanes = pat t2.lanes)
    {b1 : Nat} (h : condBit t1 = .ok b1) : ∃ b2, condBit t2 = .ok b2 := by
  obtain ⟨h1, h2⟩ := (condBit_ok_iff t1).mp ⟨b1, h⟩
  exact (condBit_ok_iff t2).mpr ⟨by rw [← hs]; exact h1, by rw [← any_poison_of_pat hp]; exact h2⟩

theorem lift2_poison {f : Nat → Nat → Lane} (hf : ∀ x y, (f x y).isPoison = false) (a b : Lane) :
    (lift2 f a b).isPoison = (a.isPoison || b.isPoison) := by
  cases a <;> cases b
  · simp only [lift2]; rw [hf]; rfl
  all_goals rfl

theorem zipmap_pat : ∀ (l1 l2 l3 : List Lane), l1.map Lane.isPoison = l2.map Lane.isPoison →
    (l1.zip l3).map (fun p => p.1.isPoison || p.2.isPoison) = (l2.zip l3).map (fun p => p.1.isPoison || p.2.isPoison)
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | a :: as, b :: bs, c :: cs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons, h.1, zipmap_pat as bs cs h.2]

theorem zip_pat {R1 R2 One : Tile} (f : Nat → Nat → Lane) (hf : ∀ x y, (f x y).isPoison = false)
    (hp : pat R1.lanes = pat R2.lanes) :
    pat (zipLanes R1 One (lift2 f)) = pat (zipLanes R2 One (lift2 f)) ∧
      (zipLanes R1 One (lift2 f)).size = (zipLanes R2 One (lift2 f)).size := by
  have hl : R1.lanes.size = R2.lanes.size := by have := congrArg List.length hp; simpa [pat] using this
  refine ⟨?_, by simp [zipLanes, hl]⟩
  have e : ∀ R : Tile, pat (zipLanes R One (lift2 f)) = (R.lanes.toList.zip One.lanes.toList).map (fun p => p.1.isPoison || p.2.isPoison) := by
    intro R; simp [pat, zipLanes, lift2_poison hf, Function.comp_def]
  rw [e, e]
  exact zipmap_pat _ _ _ hp

theorem cmpF_np (op : Op) (w x y : Nat) : (cmpF op w x y).isPoison = false := by simp [cmpF, Lane.isPoison]

theorem handle_fresh_bind (o : Oracle) (f : Nat → M α) (s : HS) : handle o (freshInst >>= f) s = handle o (f s.next) s.fresh := rfl

/-- **Progress of an iteration**: success of one run's iteration gives success of the other's, from
any state with the same allocations and empty attribute register, any carried values. -/
theorem spin_iter_progress (o1 o2 : Oracle) (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (ν1 ν2 : AEnv) (heq : ∀ y ∈ [p, c, v, m, one], ν1 y = ν2 y)
    (C One : Tile) (hc : ν1 c = .tile C) (hone : ν1 one = .tile One)
    (a0 a1 a2 b0 b1 b2 : Val) (s1 s2 : HS) (ha : s1.allocs.toList.map Alloc.shape = s2.allocs.toList.map Alloc.shape)
    (hat2 : s2.attr = {}) (res1 : SCtrl × List Val) (s1' : HS)
    (h1 : handle o1 (exec fm cx (spinBody sj sc sk b j cr cc x p c v m one) (bindN ν1 b [a0, a1, a2])) s1 = (.ok res1, s1')) :
    ∃ res2 s2', handle o2 (exec fm cx (spinBody sj sc sk b j cr cc x p c v m one) (bindN ν2 b [b0, b1, b2])) s2 = (.ok res2, s2') := by
  have hc2 : ν2 c = .tile C := by rw [← heq c (by simp)]; exact hc
  have hone2 : ν2 one = .tile One := by rw [← heq one (by simp)]; exact hone
  rw [spin_body_eq fm cx hs ν1 a0 a1 a2, handle_bind] at h1
  rw [spin_body_eq fm cx hs ν2 b0 b1 b2, handle_bind]
  rw [← heq p (by simp), ← heq v (by simp), ← heq m (by simp), hc2]
  rw [hc] at h1
  split at h1
  · rename_i rs1 t1 hcas1
    -- the compare-and-swap step on both sides
    unfold casStep at hcas1 ⊢
    rw [handle_bind, handle_lift] at hcas1 ⊢
    rw [atomicPre_deps (ν1 p).tileD [(Val.tile C).tileD, (ν1 v).tileD] [ν1 m] [.token (tokU [a0, a1, a2])]] at hcas1
    rw [atomicPre_deps (ν1 p).tileD [(Val.tile C).tileD, (ν1 v).tileD] [ν1 m] [.token (tokU [b0, b1, b2])]]
    cases hpre : atomicPre (ν1 p).tileD [(Val.tile C).tileD, (ν1 v).tileD] [ν1 m] [] with
    | error e => rw [hpre] at hcas1; cases hcas1
    | ok t =>
      obtain ⟨mm, pe, D0⟩ := t
      rw [hpre] at hcas1
      simp only [Functor.map, Except.map] at hcas1 ⊢
      rw [handle_fresh_bind] at hcas1 ⊢
      rw [handle_bind] at hcas1 ⊢
      split at hcas1
      · rename_i L1 u1 hl1
        obtain ⟨L2, u2, hl2, hpat, hal2⟩ := casLanes_ok_transfer o1 o2 _ _ _ _ _ _ _ _ _ #[] #[] _ s2.fresh L1 u1
          (by simpa [HS.fresh] using ha) rfl hl1
        rw [hl2]
        simp only [pure, handle, Prod.mk.injEq] at hcas1 ⊢
        obtain ⟨e1, e2⟩ := hcas1
        cases e1; subst e2
        simp only [List.length_cons, List.length_nil, ite_true] at h1 ⊢
        -- the tails
        have hone1' : (bindN (bindN ν1 b [a0, a1, a2]) j [.token (tokU [a0, a1, a2])]) one = .tile One := by
          obtain ⟨h1, h2, h3, h4⟩ := hs.outer one (by simp)
          rw [bindN_out _ _ _ _ (by simp; omega), bindN_out _ _ _ _ (by simp; omega), hone]
        have hone2' : (bindN (bindN ν2 b [b0, b1, b2]) j [.token (tokU [b0, b1, b2])]) one = .tile One := by
          obtain ⟨h1, h2, h3, h4⟩ := hs.outer one (by simp)
          rw [bindN_out _ _ _ _ (by simp; omega), bindN_out _ _ _ _ (by simp; omega), hone2]
        obtain ⟨sh1, el1, eq1⟩ := spin_tail_eq (x := x) o1 fm cx hs.hk hs.one_cr hs.cc_cr _ { C with lanes := L1 } One hone1' _ u1
        obtain ⟨sh2, el2, eq2⟩ := spin_tail_eq (x := x) o2 fm cx hs.hk hs.one_cr hs.cc_cr _ { C with lanes := L2 } One hone2' (.token (s2.next :: tokU [b0, b1, b2])) u2
        simp only [tileD_tile, tokenDeps] at h1 eq1 eq2 ⊢
        rw [eq1] at h1
        rw [eq2]
        cases hb1 : condBit (Tile.mk sh1 el1 (zipLanes { C with lanes := L1 } One (lift2 (cmpF sk.toOp C.elem.width)))) with
        | error e => rw [hb1] at h1; cases h1
        | ok bit1 =>
          have hz := zip_pat (R1 := { C with lanes := L1 }) (R2 := { C with lanes := L2 }) (One := One) _ (cmpF_np sk.toOp C.elem.width) hpat
          obtain ⟨bit2, hb2⟩ := condBit_isOk_of_pat (t1 := Tile.mk sh1 el1 (zipLanes { C with lanes := L1 } One (lift2 (cmpF sk.toOp C.elem.width))))
            (t2 := Tile.mk sh2 el2 (zipLanes { C with lanes := L2 } One (lift2 (cmpF sk.toOp C.elem.width)))) hz.2 hz.1 hb1
          rw [hb2]
          exact ⟨_, _, rfl⟩
      · cases hcas1
  · cases h1

/-- `k` continuing iterations of a loop body `f`. -/
inductive Iters (o : Oracle) (f : List Val → M (SCtrl × List Val)) : Nat → HS → List Val → HS → List Val → Prop
  | zero {s cs} : Iters o f 0 s cs s cs
  | succ {k s cs s' cs' s'' cs''} : handle o (f cs) s = (.ok (.cont, cs'), s') → Iters o f k s' cs' s'' cs'' →
      Iters o f (k + 1) s cs s'' cs''

/-- A loop that exits by `break`: some continuing iterations, then a breaking one. -/
theorem loopWhile_some (o : Oracle) (f : List Val → M (SCtrl × List Val)) :
    ∀ (n : Nat) (cs : List Val) (s : HS) (vs : List Val) (s' : HS),
      handle o (loopWhile f n cs) s = (.ok (some vs), s') →
      ∃ k s1 cs1, k < n ∧ Iters o f k s cs s1 cs1 ∧ handle o (f cs1) s1 = (.ok (.brk, vs), s') := by
  intro n
  induction n with
  | zero => intro cs s vs s' h; simp [loopWhile, handle] at h
  | succ n ih =>
    intro cs s vs s' h
    simp only [loopWhile] at h
    change handle o (f cs >>= _) s = _ at h
    rw [handle_bind] at h
    split at h
    · rename_i r s2 hr
      obtain ⟨c, cs'⟩ := r
      cases c with
      | cont =>
        obtain ⟨k, s1, cs1, hk, hit, hb⟩ := ih cs' s2 vs s' h
        exact ⟨k + 1, s1, cs1, by omega, .succ hr hit, hb⟩
      | brk =>
        simp only [pure, handle, Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, s, cs, by omega, .zero, hr⟩
      | ret => simp [pure, handle] at h
      | next => simp only [handle_lift, ub] at h; cases h
      | yld => simp only [handle_lift, ub] at h; cases h
    · cases h

/-- Building a loop run from iterations that never fail: either it exits by `break` or it runs out
of fuel (divergence, MD-26). -/
theorem loopWhile_build (o : Oracle) (f : List Val → M (SCtrl × List Val)) (Inv : HS → List Val → Prop)
    (hstep : ∀ s cs, Inv s cs → ∃ c cs' s', handle o (f cs) s = (.ok (c, cs'), s') ∧ (c = .cont ∨ c = .brk) ∧
      (c = .cont → Inv s' cs')) :
    ∀ (n : Nat) (cs : List Val) (s : HS), Inv s cs →
      (∃ s' cs', Iters o f n s cs s' cs' ∧ handle o (loopWhile f n cs) s = (.error .diverge, s')) ∨
      ∃ k s1 cs1 vs s', Iters o f k s cs s1 cs1 ∧ handle o (f cs1) s1 = (.ok (.brk, vs), s') ∧
        handle o (loopWhile f n cs) s = (.ok (some vs), s') := by
  intro n
  induction n with
  | zero => intro cs s _; left; exact ⟨s, cs, .zero, by simp [loopWhile, handle]⟩
  | succ n ih =>
    intro cs s hi
    obtain ⟨c, cs', s', hr, hc, hinv⟩ := hstep s cs hi
    simp only [loopWhile]
    change (∃ s'' cs'', _ ∧ handle o (f cs >>= _) s = _) ∨ ∃ k s1 cs1 vs s'', _ ∧ _ ∧ handle o (f cs >>= _) s = _
    rw [handle_bind, hr]
    rcases hc with rfl | rfl
    · rcases ih cs' s' (hinv rfl) with ⟨s'', cs'', hit, hd⟩ | ⟨k, s1, cs1, vs, s'', hit, hb, hl⟩
      · exact Or.inl ⟨s'', cs'', .succ hr hit, hd⟩
      · exact Or.inr ⟨k + 1, s1, cs1, vs, s'', .succ hr hit, hb, hl⟩
    · exact Or.inr ⟨0, s, cs, cs', s', .zero, hr, rfl⟩

/-- The body of a spin loop as the loop runs it. -/
def spinF (fm : FloatModel) (cx : Ctx) (B : STree) (ν : AEnv) (b : Nat) : List Val → M (SCtrl × List Val) :=
  fun carried => if carried.length = 3 then exec fm cx B (bindN ν b carried) else .fail (.ub "loop arity")

/-- A failed lane-0 compare-and-swap pair of an extra iteration, at an id in `[lo, hi)`. -/
def XPair (blk : Nat) (a : MemAttr) (ad lo hi : Nat) (q : Event × Event) : Prop :=
  q.2.inst = q.1.inst ∧ lo ≤ q.1.inst ∧ q.1.inst < hi ∧ q.1.kind = .read ∧ q.2.kind = .write ∧ q.1.val ≠ 0 ∧
    q.2.val = q.1.val ∧ q.1.addr = ad ∧ q.2.addr = ad ∧ q.1.blk = blk ∧ q.2.blk = blk ∧ q.1.ord = a.ord ∧ q.2.ord = a.ord ∧
    q.1.scope = a.scope ∧ q.2.scope = a.scope ∧ q.1.rmw = some 0 ∧ q.2.rmw = some 0 ∧
    (∀ d ∈ q.1.deps, d < q.1.inst) ∧ (∀ d ∈ q.2.deps, d < q.2.inst)

theorem tokU_three (t : Val) : tokU [t, t, t] = tokOf t ++ tokOf t ++ tokOf t := by simp [tokU, List.flatMap]

/-- **Continuing iterations of a spin loop**: each is a failed lane-0 compare-and-swap at a fresh id;
the carried tokens gain exactly those ids. -/
theorem spin_iters (o : Oracle) (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (ν : AEnv) (C One : Tile) (hc : ν c = .tile C)
    (hcz : ∀ l ∈ C.lanes.toList, l = .v 0) (hone : ν one = .tile One) (hone1 : One.lanes = #[.v 1]) (hw : 1 ≤ C.elem.width) :
    ∀ (k : Nat) (s : HS) (cs : List Val) (s' : HS) (cs' : List Val),
      Iters o (spinF fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν b) k s cs s' cs' → s.attr = {} → cs.length = 3 →
      s'.next = s.next + k ∧ s'.allocs = s.allocs ∧ s'.blk = s.blk ∧ s'.nunspec = s.nunspec ∧ s'.nreduce = s.nreduce ∧
      s'.attr = {} ∧ cs'.length = 3 ∧ (0 < k → s'.cur = s.next + k - 1) ∧ (k = 0 → s'.cur = s.cur) ∧
      (∀ y, y ∈ tokU cs' ↔ y ∈ tokU cs ∨ (s.next ≤ y ∧ y < s.next + k)) ∧
      ∃ ps : List (Event × Event), ps.length = k ∧
        s'.trace.toList = s.trace.toList ++ ps.flatMap (fun q => [q.1, q.2]) ∧
        (∀ q ∈ ps, XPair s.blk (memAttrOf sc.toOp) (ν p).tileD.lanes[0]!.bits s.next (s.next + k) q) ∧
        ps.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst) ∧
        (0 < k → ∃ mm pe D0, atomicPre (ν p).tileD [C, (ν v).tileD] [ν m] [] = .ok (mm, pe, D0) ∧
          (List.range (ν p).tileD.lanes.size).filter (laneActive mm) = [0]) := by
  intro k
  induction k with
  | zero =>
    intro s cs s' cs' hit _ hl
    cases hit
    exact ⟨rfl, rfl, rfl, rfl, rfl, by assumption, hl, fun h => absurd h (by omega), fun _ => rfl, fun y => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.2 (by omega))⟩,
      [], rfl, by simp, by simp, .nil, fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro s cs s'' cs'' hit hat hl
    cases hit with
    | succ hr hit' =>
      rename_i s' cs'
      match cs, hl with
      | [a0, a1, a2], _ =>
        simp only [spinF, List.length_cons, List.length_nil, ite_true] at hr
        obtain ⟨mm, pe, L, hpre, hrun, hres, _, _, hcont⟩ := spin_iter o fm cx hs ν C One hc hcz hone hone1 hw a0 a1 a2 s hat _ _ hr
        obtain ⟨x0, hx0, _, hact, htr⟩ := hcont rfl
        simp only at hres
        subst hres
        have hat' : s'.attr = {} := hrun.attr
        obtain ⟨n1, al1, bl1, un1, rd1, at1, l1, cur1, _, mem1, ps, hpl, htr', hps, hpd, _⟩ := ih s' _ s'' cs'' hit' hat' (by simp)
        have hn' : s'.next = s.next + 1 := by rw [hrun.next]; rfl
        have hcur' : s'.cur = s.next := by rw [hrun.cur]; rfl
        have hbl' : s'.blk = s.blk := by rw [hrun.blk]; rfl
        refine ⟨by rw [n1, hn']; omega, by rw [al1, hrun.allocs]; rfl, by rw [bl1, hbl'], by rw [un1, hrun.nunspec]; rfl,
          by rw [rd1, hrun.nreduce]; rfl, at1, l1, fun _ => ?_, fun h => absurd h (by omega), fun y => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk; cases hit'; rw [hcur']; omega
          · rw [cur1 hk, hn']; omega
        · rw [mem1 y, tokU_three]
          simp only [tokOf, List.mem_append, List.mem_cons, hn']
          constructor
          · rintro ((((h | h) | h | h) | h | h) | h) <;> first | (left; exact h) | (right; omega)
          · rintro (h | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · by_cases he : y = s.next
              · exact Or.inl (Or.inl (Or.inl (Or.inl he)))
              · right; omega
        · refine ⟨(casRd s.fresh (memAttrOf sc.toOp) 0 (ν p).tileD.lanes[0]!.bits x0 (tokU [a0, a1, a2]),
              casWr s.fresh (memAttrOf sc.toOp) 0 (ν p).tileD.lanes[0]!.bits x0 (tokU [a0, a1, a2])) :: ps, by simp [hpl], ?_, ?_,
              List.Pairwise.cons (fun q hq => ?_) hpd, fun _ => ?_⟩
          · rw [htr', htr]; simp
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · refine ⟨rfl, by simp [casRd, HS.event, HS.fresh], by simp [casRd, HS.event, HS.fresh], rfl, rfl, hx0, rfl, rfl, rfl,
                by simp [casRd, HS.event, HS.fresh], by simp [casWr, HS.event, HS.fresh], rfl, rfl, rfl, rfl, rfl, rfl,
                event_deps _ _ _ _ _, event_deps _ _ _ _ _⟩
            · obtain ⟨a, b', c', d, e, f, g, h, i, j', k', l, m', n, o', p', q', r', t'⟩ := hps q hq
              exact ⟨a, by rw [hn'] at b'; omega, by rw [hn'] at c'; omega, d, e, f, g, h, i, by rw [j', hbl'], by rw [k', hbl'],
                l, m', n, o', p', q', r', t'⟩
          · obtain ⟨_, hb', _⟩ := hps q hq
            simp only [casRd, HS.event, HS.fresh]
            rw [hn'] at hb'; omega
          · rw [atomicPre_deps] at hpre
            cases h0 : atomicPre (ν p).tileD [C, (ν v).tileD] [ν m] [] with
            | error e => rw [h0] at hpre; cases hpre
            | ok t =>
              rw [h0] at hpre
              simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at hpre
              obtain ⟨e1, e2, _⟩ := hpre
              exact ⟨t.1, t.2.1, t.2.2, rfl, by rw [e1]; exact hact⟩

/-- The renaming after a spin loop: run 1's extras `[n1, n1 + k1)` and run 2's `[n2, n2 + k2)`, and
the final compare-and-swap ids `n1 + k1 ↦ n2 + k2`. -/
def Ren.spin (r : Ren) (n1 k1 n2 k2 : Nat) : Ren where
  ρ := fun i => if i = n1 + k1 then n2 + k2 else r.ρ i
  F1 := fun i => r.F1 i ∨ (n1 ≤ i ∧ i < n1 + k1)
  F2 := fun i => r.F2 i ∨ (n2 ≤ i ∧ i < n2 + k2)
  N1 := n1 + k1 + 1
  N2 := n2 + k2 + 1

theorem renExt_spin (r : Ren) (n1 k1 n2 k2 : Nat) (h1 : r.N1 = n1) (h2 : r.N2 = n2) : RenExt r (r.spin n1 k1 n2 k2) :=
  ⟨by simp [Ren.spin]; omega, by simp [Ren.spin]; omega, fun i hi => by simp [Ren.spin]; intro; omega,
    fun _ h => Or.inl h, fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega),
    fun _ h => Or.inl h, fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (by omega)⟩

/-- Related carried tokens, extended by each run's extras, stay related after the loop. -/
theorem tokR_spin {r : Ren} (ro : RenOK r) {n1 k1 n2 k2 : Nat} (h1 : r.N1 = n1) (h2 : r.N2 = n2) {d1 d2 e1 e2 : List Nat}
    (hd : TokR r d1 d2) (he1 : ∀ y, y ∈ e1 ↔ y ∈ d1 ∨ (n1 ≤ y ∧ y < n1 + k1))
    (he2 : ∀ y, y ∈ e2 ↔ y ∈ d2 ∨ (n2 ≤ y ∧ y < n2 + k2)) : TokR (r.spin n1 k1 n2 k2) e1 e2 := by
  obtain ⟨⟨b1, b2⟩, c1, c2⟩ := hd
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, fun y hy hf => ?_, fun y hy hf => ?_⟩
  · rcases (he1 y).mp hy with h | h
    · have := b1 y h; simp [Ren.spin]; omega
    · simp [Ren.spin]; omega
  · rcases (he2 y).mp hy with h | h
    · have := b2 y h; simp [Ren.spin]; omega
    · simp [Ren.spin]; omega
  · simp only [Ren.spin, not_or] at hf
    rcases (he1 y).mp hy with h | h
    · have hb := b1 y h
      have : y ≠ n1 + k1 := by omega
      simp only [Ren.spin, this, ite_false]
      exact (he2 _).mpr (Or.inl (c1 y h hf.1))
    · exact absurd h hf.2
  · simp only [Ren.spin, not_or] at hf
    rcases (he2 y).mp hy with h | h
    · obtain ⟨z, hz, hn, hze⟩ := c2 y h hf.1
      have hb := b1 z hz
      refine ⟨z, (he1 z).mpr (Or.inl hz), ?_, ?_⟩
      · simp only [Ren.spin, not_or]; exact ⟨hn, by omega⟩
      · have : z ≠ n1 + k1 := by omega
        simp only [Ren.spin, this, ite_false]; exact hze
    · exact absurd h hf.2

/-- A spin loop never exits by `return`. -/
theorem spin_not_none (o : Oracle) (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (ν : AEnv) (C One : Tile) (hc : ν c = .tile C)
    (hcz : ∀ l ∈ C.lanes.toList, l = .v 0) (hone : ν one = .tile One) (hone1 : One.lanes = #[.v 1]) (hw : 1 ≤ C.elem.width) :
    ∀ (n : Nat) (cs : List Val) (s s' : HS), s.attr = {} → cs.length = 3 →
      handle o (loopWhile (spinF fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν b) n cs) s ≠ (.ok none, s') := by
  intro n
  induction n with
  | zero => intro cs s s' _ _ h; simp [loopWhile, handle] at h
  | succ n ih =>
    intro cs s s' hat hl h
    simp only [loopWhile] at h
    change handle o (spinF fm cx _ ν b cs >>= _) s = _ at h
    rw [handle_bind] at h
    split at h
    · rename_i rs s2 hr
      match cs, hl with
      | [a0, a1, a2], _ =>
        simp only [spinF, List.length_cons, List.length_nil, ite_true] at hr
        obtain ⟨mm, pe, L, _, hrun, hres, hc', _, _⟩ := spin_iter o fm cx hs ν C One hc hcz hone hone1 hw a0 a1 a2 s hat _ _ hr
        obtain ⟨c0, vs0⟩ := rs
        simp only at hres hc'
        subst hres
        rcases hc' with rfl | rfl
        · exact ih _ s2 s' hrun.attr (by simp) h
        · simp [pure, handle] at h
    · cases h

theorem spinX_of_pairs {F : Nat → Prop} {ps : List (Event × Event)} {blk : Nat} {a : MemAttr} {ad lo hi : Nat}
    (hx : ∀ q ∈ ps, XPair blk a ad lo hi q) (hF : ∀ i, lo ≤ i → i < hi → F i) (e : Event) (he : ps ≠ [] →
      e.addr = ad ∧ e.blk = blk ∧ e.ord = a.ord ∧ e.scope = a.scope ∧ e.rmw = some 0)
    (hd : ps.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst)) (hk : ps ≠ [] → e.kind = .read ∧ e.ord = .acquire) :
    SpinX F (ps.flatMap fun q => [q.1, q.2]) e := by
  refine ⟨ps, rfl, fun q hq => ?_, hd, hk⟩
  have hne : ps ≠ [] := List.ne_nil_of_mem hq
  obtain ⟨ea, eb, eo, es, er⟩ := he hne
  obtain ⟨i1, l1, h1, k1, k2, v1, v2, a1, a2, b1, b2, o1, o2, s1, s2, r1, r2, _, _⟩ := hx q hq
  exact ⟨hF _ l1 h1, i1, k1, k2, v1, v2, by rw [a1, ea], by rw [a2, ea], by rw [b1, eb], by rw [b2, eb], by rw [o1, eo],
    by rw [o2, eo], by rw [s1, es], by rw [s2, es], by rw [r1, er], by rw [r2, er]⟩

theorem filter_lt_self {d : List Nat} {n : Nat} (h : ∀ y ∈ d, y < n) : d.filter (· < n) = d := by
  apply List.filter_eq_self.mpr; intro y hy; simpa using h y hy

theorem range_get {n k : Nat} (h : k < n) : (List.range n)[k]! = k := by simp [List.getElem!_eq_getElem?_getD, h]

/-- **After a spin loop**: the two runs' states are related by the spin renaming. -/
theorem spin_post {r : Ren} {s1 s2 t1 t2 s1' s2' : HS} (hs0 : SRR r s1 s2) {k1 k2 : Nat}
    {o1 o2 : Oracle} {la : MemAttr} {P C V : Tile} {mm : Option Tile} {D1 D2 : List Nat} {L1 L2 : Array Lane}
    (n1 : t1.next = s1.next + k1) (al1 : t1.allocs = s1.allocs) (bl1 : t1.blk = s1.blk) (un1 : t1.nunspec = s1.nunspec)
    (rd1 : t1.nreduce = s1.nreduce)
    (n2 : t2.next = s2.next + k2) (al2 : t2.allocs = s2.allocs) (bl2 : t2.blk = s2.blk) (un2 : t2.nunspec = s2.nunspec)
    (rd2 : t2.nreduce = s2.nreduce)
    (ps1 ps2 : List (Event × Event)) (hpl1 : ps1.length = k1) (hpl2 : ps2.length = k2)
    (htr1 : t1.trace.toList = s1.trace.toList ++ ps1.flatMap (fun q => [q.1, q.2]))
    (htr2 : t2.trace.toList = s2.trace.toList ++ ps2.flatMap (fun q => [q.1, q.2]))
    (hx1 : ∀ q ∈ ps1, XPair s1.blk la P.lanes[0]!.bits s1.next (s1.next + k1) q)
    (hx2 : ∀ q ∈ ps2, XPair s2.blk la P.lanes[0]!.bits s2.next (s2.next + k2) q)
    (hc1 : CasRun o1 la P C V mm D1 (List.range P.lanes.size) #[] L1 t1.fresh s1')
    (hc2 : CasRun o2 la P C V mm D2 (List.range P.lanes.size) #[] L2 t2.fresh s2')
    (hD : TokR (r.spin s1.next k1 s2.next k2) D1 D2) (hDb1 : ∀ y ∈ D1, y < t1.next) (hDb2 : ∀ y ∈ D2, y < t2.next)
    (hact : 0 < k1 ∨ 0 < k2 → (List.range P.lanes.size).filter (laneActive mm) = [0])
    (hcz : ∀ i : Nat, Lane.bits (C.lanes[i]!) = 0) (hrel : la.ord ≠ .release)
    (hbk1 : ∀ y, L1[0]! = .v y → y ≠ 1) (hbk2 : ∀ y, L2[0]! = .v y → y ≠ 1)
    (hpd1 : ps1.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst)) (hpd2 : ps2.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst))
    (hacq : la.ord = .acquire) :
    SRR (r.spin s1.next k1 s2.next k2) s1' s2' := by
  have hN1 := hs0.n1
  have hN2 := hs0.n2
  have nx1 : s1'.next = s1.next + k1 + 1 := by rw [hc1.next]; simp [HS.fresh, n1]
  have nx2 : s2'.next = s2.next + k2 + 1 := by rw [hc2.next]; simp [HS.fresh, n2]
  have cu1 : s1'.cur = s1.next + k1 := by rw [hc1.cur]; simp [HS.fresh, n1]
  have cu2 : s2'.cur = s2.next + k2 := by rw [hc2.cur]; simp [HS.fresh, n2]
  have hext := renExt_spin r s1.next k1 s2.next k2 hN1 hN2
  have nf1 : ∀ i, r.F1 i → i < s1.next := fun i h => hs0.fb1 i h
  have nf2 : ∀ i, r.F2 i → i < s2.next := fun i h => hs0.fb2 i h
  -- the traces
  have htr : TrR (r.spin s1.next k1 s2.next k2) s1'.trace.toList s2'.trace.toList := by
    have hold : TrR (r.spin s1.next k1 s2.next k2) s1.trace.toList s2.trace.toList :=
      trR_ext hext hs0.tr (fun e he => by rw [hN1]; exact (hs0.tb1 e he).1) (fun e he => by rw [hN2]; exact (hs0.tb2 e he).1)
    rcases hc1.lanes with ⟨hf1, ht1, _⟩ | ⟨k, hk, hk', x1, ht1, _, hlk1, _⟩
    · have hk0 : k1 = 0 ∧ k2 = 0 := by
        constructor <;> (apply Classical.byContradiction; intro hne; have := hact (by omega); rw [hf1] at this; cases this)
      obtain ⟨rfl, rfl⟩ := hk0
      have hp1 : ps1 = [] := List.eq_nil_of_length_eq_zero hpl1
      have hp2 : ps2 = [] := List.eq_nil_of_length_eq_zero hpl2
      subst hp1 hp2
      rcases hc2.lanes with ⟨_, ht2, _⟩ | ⟨k', hk', hf2, _⟩
      · rw [ht1, ht2]; simp only [HS.fresh]; rw [htr1, htr2]; simpa using hold
      · rw [hf1] at hf2; cases hf2
    · rcases hc2.lanes with ⟨hf2, _, _⟩ | ⟨k', hk2, hk2', x2, ht2, _, hlk2, _⟩
      · rw [hk'] at hf2; cases hf2
      · have hkk : k = k' := by
          rw [hk'] at hk2'; simp only [List.cons.injEq, and_true] at hk2'
          simp only [List.length_range] at hk hk2
          rw [range_get hk, range_get hk2] at hk2'; exact hk2'
        subst hkk
        simp only [List.length_range] at hk
        rw [range_get hk] at ht1 ht2
        have hk0 : (0 < k1 ∨ 0 < k2) → k = 0 := by
          intro h; have := hact h; rw [hk', range_get hk] at this; simpa using this
        let a' := { la with rmw := some k }
        let rd1 := casRd t1.fresh la k P.lanes[k]!.bits x1 D1
        let rd2 := casRd t2.fresh la k P.lanes[k]!.bits x2 D2
        let wr1 := casWr t1.fresh la k P.lanes[k]!.bits (casW C.lanes[k]!.bits V.lanes[k]!.bits x1) D1
        let wr2 := casWr t2.fresh la k P.lanes[k]!.bits (casW C.lanes[k]!.bits V.lanes[k]!.bits x2) D2
        have hd1 : D1.filter (· < t1.fresh.cur) = D1 := filter_lt_self (by simpa [HS.fresh] using hDb1)
        have hd2 : D2.filter (· < t2.fresh.cur) = D2 := filter_lt_self (by simpa [HS.fresh] using hDb2)
        have hρ : (r.spin s1.next k1 s2.next k2).ρ t1.next = t2.next := by simp [Ren.spin, n1, n2]
        have hnf1 : ¬ (r.spin s1.next k1 s2.next k2).F1 t1.next := by
          simp only [Ren.spin, not_or]; exact ⟨fun h => by have := nf1 _ h; omega, by omega⟩
        have hnf2 : ¬ (r.spin s1.next k1 s2.next k2).F2 t2.next := by
          simp only [Ren.spin, not_or]; exact ⟨fun h => by have := nf2 _ h; omega, by omega⟩
        have hev : ∀ (kd : Kind) (v1 v2 : Nat), EvR (r.spin s1.next k1 s2.next k2)
            ({ t1.fresh with attr := a' }.event kd P.lanes[k]!.bits v1 D1) ({ t2.fresh with attr := a' }.event kd P.lanes[k]!.bits v2 D2) := by
          intro kd v1 v2
          refine ⟨by simp [HS.event, HS.fresh, bl1, bl2, hs0.blk], by simpa [HS.event, HS.fresh] using hρ, rfl, rfl,
            by show TokR _ (D1.filter (· < t1.fresh.cur)) (D2.filter (· < t2.fresh.cur)); rw [hd1, hd2]; exact hD,
            rfl, rfl, rfl,
            by simpa [HS.event, HS.fresh] using hnf1, by simpa [HS.event, HS.fresh] using hnf2⟩
        have hsx : ∀ (F : Nat → Prop) (ps : List (Event × Event)) (blk lo kk : Nat) (t : HS) (xv : Nat) (D : List Nat),
            (∀ q ∈ ps, XPair blk la P.lanes[0]!.bits lo (lo + kk) q) → ps.length = kk → (∀ i, lo ≤ i → i < lo + kk → F i) →
            t.blk = blk → (0 < kk → k = 0) → ps.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst) →
            SpinX F (ps.flatMap fun q => [q.1, q.2]) (casRd t la k P.lanes[k]!.bits xv D) := by
          intro F ps blk lo kk t xv D hx hl hF hb hz hpd
          refine spinX_of_pairs hx hF _ (fun hne => ?_) hpd (fun _ => ⟨rfl, by simp [casRd, HS.event, hacq]⟩)
          have : 0 < kk := by rw [← hl]; exact List.length_pos_iff.mpr hne
          have := hz this; subst this
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [casRd, HS.event, hb]
        have s1x := hsx (r.spin s1.next k1 s2.next k2).F1 ps1 s1.blk s1.next k1 t1.fresh x1 D1 hx1 hpl1 (fun i h1 h2 => Or.inr ⟨h1, h2⟩)
          (by simp [HS.fresh, bl1]) (fun h => hk0 (Or.inl h)) hpd1
        have s2x := hsx (r.spin s1.next k1 s2.next k2).F2 ps2 s2.blk s2.next k2 t2.fresh x2 D2 hx2 hpl2 (fun i h1 h2 => Or.inr ⟨h1, h2⟩)
          (by simp [HS.fresh, bl2]) (fun h => hk0 (Or.inr h)) hpd2
        have hak : ∀ (t : HS) (x : Nat) (D : List Nat) (L : Array Lane), L[0 + k]! = .v x → (∀ y, L[0]! = .v y → y ≠ 1) →
            AK (casRd t la k P.lanes[k]!.bits x D) := by
          intro t x D L hl hb _ hr _
          have hk0 : k = 0 := by simpa [casRd, HS.event] using hr
          subst hk0
          exact hb x (by simpa using hl)
        have step1 := TrR.step hold s1x s2x (hev .read x1 x2) (fun h => by cases h)
          ⟨hak _ x1 D1 L1 (by simpa using hlk1) hbk1, hak _ x2 D2 L2 (by simpa using hlk2) hbk2⟩
        have step2 := TrR.step step1 (spinX_nil _ _) (spinX_nil _ _)
          (hev .write (casW C.lanes[k]!.bits V.lanes[k]!.bits x1) (casW C.lanes[k]!.bits V.lanes[k]!.bits x2)) (by
            intro _ hr
            refine ⟨⟨casRd t1.fresh la k P.lanes[k]!.bits x1 D1, casRd t2.fresh la k P.lanes[k]!.bits x2 D2,
              by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              fun hord => ⟨V.lanes[k]!.bits, ?_, ?_⟩, fun hord => absurd (by simpa [HS.event] using hord) hrel⟩
            · simp only [HS.event, lastVal, List.append_nil, List.getLast?_append, List.getLast?_singleton, Option.map_some,
                Option.getD_some, Option.some_or]
              rw [hcz k]; simp only [casW, casF, casRd, HS.event, beq_iff_eq]; split <;> simp_all
            · simp only [HS.event, lastVal, List.append_nil, List.getLast?_append, List.getLast?_singleton, Option.map_some,
                Option.getD_some, Option.some_or]
              rw [hcz k]; simp only [casW, casF, casRd, HS.event, beq_iff_eq]; split <;> simp_all)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩
        rw [ht1, ht2]
        simp only [HS.fresh] at step2 ⊢
        rw [htr1, htr2]
        simpa [casRd, casWr, List.append_assoc] using step2
  refine ⟨by simp [Ren.spin, nx1], by simp [Ren.spin, nx2], by rw [hc1.allocs, hc2.allocs]; simpa [HS.fresh, al1, al2] using hs0.allocs,
    by rw [hc1.blk, hc2.blk]; simpa [HS.fresh, bl1, bl2] using hs0.blk, hc1.attr, hc2.attr,
    by rw [cu1, cu2]; simp [Ren.spin], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, htr⟩
  · rw [cu1]; simp only [Ren.spin, not_or]; exact ⟨fun h => by have := nf1 _ h; omega, by omega⟩
  · rw [cu2]; simp only [Ren.spin, not_or]; exact ⟨fun h => by have := nf2 _ h; omega, by omega⟩
  · intro a b hab hb ha' hb'
    simp only [Ren.spin, not_or] at ha' hb' ⊢
    rw [nx1] at hb
    by_cases hbf : b = s1.next + k1
    · have : a ≠ s1.next + k1 := by omega
      rw [if_neg this, if_pos hbf]
      have ha1 : a < s1.next := by omega
      have := (hs0.im a ha1 ha'.1).1; omega
    · have hb1 : b < s1.next := by omega
      rw [if_neg hbf, if_neg (by omega)]
      exact hs0.mono a b hab hb1 ha'.1 hb'.1
  · intro a ha hf
    simp only [Ren.spin, not_or] at hf ⊢
    rw [nx1] at ha; rw [nx2]
    by_cases haf : a = s1.next + k1
    · rw [if_pos haf]; exact ⟨by omega, fun h => by have := nf2 _ h; omega, by omega⟩
    · rw [if_neg haf]
      have ha1 : a < s1.next := by omega
      obtain ⟨h1, h2⟩ := hs0.im a ha1 hf.1
      exact ⟨by omega, h2, by omega⟩
  · intro i hi; simp only [Ren.spin] at hi; rw [nx1]; rcases hi with h | h; have := nf1 _ h; omega; omega
  · intro i hi; simp only [Ren.spin] at hi; rw [nx2]; rcases hi with h | h; have := nf2 _ h; omega; omega
  · intro e he
    rw [nx1]
    have old : e ∈ s1.trace.toList ∨ e ∈ ps1.flatMap (fun q => [q.1, q.2]) →
        e.inst < s1.next + k1 + 1 ∧ ∀ d ∈ e.deps, d < e.inst := by
      rintro (h | h)
      · have := hs0.tb1 e h; exact ⟨by omega, this.2⟩
      · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp h
        obtain ⟨i1, _, hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d1, d2⟩ := hx1 q hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact ⟨by omega, d1⟩
        · exact ⟨by rw [i1]; omega, d2⟩
    rcases hc1.lanes with ⟨_, ht, _⟩ | ⟨k, hk, _, x, ht, _, _, _⟩
    · rw [ht] at he; simp only [HS.fresh] at he; rw [htr1] at he
      exact old (List.mem_append.mp he)
    · rw [ht] at he; simp only [HS.fresh] at he
      rcases List.mem_append.mp he with h | h
      · rw [htr1] at h; exact old (List.mem_append.mp h)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨by simp [casRd, HS.event, HS.fresh, n1], event_deps _ _ _ _ _⟩
        · exact ⟨by simp [casWr, HS.event, HS.fresh, n1], event_deps _ _ _ _ _⟩
  · intro e he
    rw [nx2]
    have old : e ∈ s2.trace.toList ∨ e ∈ ps2.flatMap (fun q => [q.1, q.2]) →
        e.inst < s2.next + k2 + 1 ∧ ∀ d ∈ e.deps, d < e.inst := by
      rintro (h | h)
      · have := hs0.tb2 e h; exact ⟨by omega, this.2⟩
      · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp h
        obtain ⟨i1, _, hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d1, d2⟩ := hx2 q hq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact ⟨by omega, d1⟩
        · exact ⟨by rw [i1]; omega, d2⟩
    rcases hc2.lanes with ⟨_, ht, _⟩ | ⟨k, hk, _, x, ht, _, _, _⟩
    · rw [ht] at he; simp only [HS.fresh] at he; rw [htr2] at he
      exact old (List.mem_append.mp he)
    · rw [ht] at he; simp only [HS.fresh] at he
      rcases List.mem_append.mp he with h | h
      · rw [htr2] at h; exact old (List.mem_append.mp h)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨by simp [casRd, HS.event, HS.fresh, n2], event_deps _ _ _ _ _⟩
        · exact ⟨by simp [casWr, HS.event, HS.fresh, n2], event_deps _ _ _ _ _⟩

theorem atomicPre_mm {p : Tile} {opnds : List Tile} {ms : List Val} {d1 d2 : List Val} {m1 m2 : Option Tile} {pe1 pe2 : ElemTy}
    {D1 D2 : List Nat} (h1 : atomicPre p opnds ms d1 = .ok (m1, pe1, D1)) (h2 : atomicPre p opnds ms d2 = .ok (m2, pe2, D2)) :
    m1 = m2 := by
  rw [atomicPre_deps] at h1 h2
  cases h0 : atomicPre p opnds ms [] with
  | error e => rw [h0] at h1; cases h1
  | ok t =>
    rw [h0] at h1 h2
    simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h1 h2
    rw [← h1.1, ← h2.1]

theorem atomicPre_nil {p : Tile} {opnds : List Tile} {ms d : List Val} {m : Option Tile} {pe : ElemTy} {D : List Nat}
    (h : atomicPre p opnds ms d = .ok (m, pe, D)) : ∃ D0, atomicPre p opnds ms [] = .ok (m, pe, D0) := by
  rw [atomicPre_deps] at h
  cases h0 : atomicPre p opnds ms [] with
  | error e => rw [h0] at h; cases h
  | ok t =>
    rw [h0] at h
    simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨t.2.2, by rw [← h.1, ← h.2.1]⟩

/-- **Spin loops, related**: two runs of one spin loop, whatever their iteration counts, end in
related states (the failed iterations of each becoming extras of the matched compare-and-swap), with
related tokens; or run 2 runs out of fuel. -/
theorem spin_loop_relR (o1 o2 : Oracle) (fm : FloatModel) (cx : Ctx) {sj sc sk : Sig} {b j cr cc x p c v m one : Nat}
    (hs : SpinShape sj sc sk b j cr cc p c v m one) (hacq : (memAttrOf sc.toOp).ord = .acquire)
    (ν1 ν2 : AEnv) (heq : ∀ y ∈ [p, c, v, m, one], ν1 y = ν2 y) (C One : Tile) (hc : ν1 c = .tile C)
    (hcz : ∀ l ∈ C.lanes.toList, l = .v 0) (hone : ν1 one = .tile One) (hone1 : One.lanes = #[.v 1]) (hw : 1 ≤ C.elem.width)
    (r : Ren) (cs1 cs2 : List Val) (hcs : VRL r [false, false, false] cs1 cs2) (hl : cs1.length = 3) :
    RelR o1 o2 r (ORelR [false, false, false] [true, true, true])
      (loopWhile (spinF fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν1 b) loopBound cs1)
      (loopWhile (spinF fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν2 b) loopBound cs2) := by
  intro s1 s2 hs0 a1 s1' h1
  have hrel : (memAttrOf sc.toOp).ord ≠ .release := by rw [hacq]; decide
  have hc2 : ν2 c = .tile C := by rw [← heq c (by simp)]; exact hc
  have hone2 : ν2 one = .tile One := by rw [← heq one (by simp)]; exact hone
  have hp := heq p (by simp)
  have hv := heq v (by simp)
  have hm := heq m (by simp)
  have ro := renOK_of_srr hs0
  have hN1 := hs0.n1
  have hN2 := hs0.n2
  cases a1 with
  | none => exact absurd h1 (spin_not_none o1 fm cx hs ν1 C One hc hcz hone hone1 hw _ _ _ _ hs0.attr1 hl)
  | some vs1 =>
    obtain ⟨k1, t1, ds1, _, hit1, hfin1⟩ := loopWhile_some o1 _ _ _ _ _ _ h1
    obtain ⟨n1, al1, bl1, un1, rd1, at1, l1, _, _, mem1, ps1, hpl1, htr1, hx1, hpd1, hact1⟩ :=
      spin_iters o1 fm cx hs ν1 C One hc hcz hone hone1 hw k1 s1 cs1 t1 ds1 hit1 hs0.attr1 hl
    match ds1, l1 with
    | [d0, d1, d2], _ =>
    simp only [spinF, List.length_cons, List.length_nil, ite_true] at hfin1
    obtain ⟨mm1, pe1, L1, hpre1, hrun1, hres1, _, hbk1, _⟩ := spin_iter o1 fm cx hs ν1 C One hc hcz hone hone1 hw d0 d1 d2 t1 at1 _ _ hfin1
    simp only at hres1
    -- run 2
    have hl2 : cs2.length = 3 := by rw [← hcs.1, hl]
    let Inv : HS → List Val → Prop := fun s cs => s.allocs = s2.allocs ∧ s.attr = {} ∧ cs.length = 3
    have hbuild := loopWhile_build o2 (spinF fm cx (spinBody sj sc sk b j cr cc x p c v m one) ν2 b) Inv (by
      intro s cs ⟨ha, hat, hl3⟩
      match cs, hl3 with
      | [e0, e1, e2], _ =>
        simp only [spinF, List.length_cons, List.length_nil, ite_true]
        obtain ⟨res2, s', hr2⟩ := spin_iter_progress o1 o2 fm cx hs ν1 ν2 heq C One hc hone d0 d1 d2 e0 e1 e2 t1 s
          (by rw [al1, ha]; exact hs0.allocs) hat _ _ hfin1
        obtain ⟨_, _, _, _, hrun2, hres2, hctl2, _, _⟩ := spin_iter o2 fm cx hs ν2 C One hc2 hcz hone2 hone1 hw e0 e1 e2 s hat _ _ hr2
        refine ⟨res2.1, res2.2, s', hr2, hctl2, fun _ => ⟨by rw [hrun2.allocs, ← ha]; rfl, hrun2.attr, by rw [hres2]; rfl⟩⟩)
      loopBound cs2 s2 ⟨rfl, hs0.attr2, hl2⟩
    rcases hbuild with ⟨s2d, cs2d, hit2, hdiv⟩ | ⟨k2, t2, ds2, vs2, s2', hit2, hfin2, hloop2⟩
    · -- run 2 ran out of fuel: every iteration failed, copying run 1's final compare-and-swap
      obtain ⟨_, _, bl2, _, _, _, _, _, _, _, ps2, hpl2, htr2, hx2, hpd2, hact2⟩ :=
        spin_iters o2 fm cx hs ν2 C One hc2 hcz hone2 hone1 hw _ s2 cs2 s2d cs2d hit2 hs0.attr2 hl2
      rw [← hp] at hx2
      rw [← hp, ← hv, ← hm] at hact2
      obtain ⟨mm', pe', D0, h0, hf0⟩ := hact2 (by unfold loopBound; exact Nat.two_pow_pos 64)
      obtain ⟨_, h0'⟩ := atomicPre_nil hpre1
      rw [h0] at h0'; simp only [Except.ok.injEq, Prod.mk.injEq] at h0'
      have hf1 : (List.range (ν1 p).tileD.lanes.size).filter (laneActive mm1) = [0] := by rw [← h0'.1]; exact hf0
      rcases hrun1.lanes with ⟨hf, _, _⟩ | ⟨k, hk, hk', x1, ht1, _, _, _⟩
      · rw [hf1] at hf; cases hf
      · have hk0 : (List.range (ν1 p).tileD.lanes.size)[k]! = 0 := by rw [hk'] at hf1; simpa using hf1
        rw [hk0] at ht1
        let r' : Ren := Ren.mk r.ρ (fun i => r.F1 i ∨ (s1.next ≤ i ∧ i < s1.next + k1))
          (fun i => r.F2 i ∨ (s2.next ≤ i ∧ i < s2.next + loopBound)) (s1.next + k1) (s2.next + loopBound)
        have hext : RenExt r r' :=
          ⟨by simp [r', hN1], by simp [r', hN2], fun _ _ => rfl, fun _ h => Or.inl h,
            fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (by rw [hN1]; omega), fun _ h => Or.inl h,
            fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (by rw [hN2]; omega)⟩
        have hsx := fun (F : Nat → Prop) (ps : List (Event × Event)) (blk lo kk : Nat)
            (hx : ∀ q ∈ ps, XPair blk (memAttrOf sc.toOp) (ν1 p).tileD.lanes[0]!.bits lo (lo + kk) q)
            (hF : ∀ i, lo ≤ i → i < lo + kk → F i) (hb : t1.blk = blk) (hpd : ps.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst)) =>
          spinX_of_pairs (e := casRd t1.fresh (memAttrOf sc.toOp) 0 (ν1 p).tileD.lanes[0]!.bits x1 (tokU [d0, d1, d2])) hx hF
            (fun _ => ⟨by simp [casRd, HS.event], by simp [casRd, HS.event, HS.fresh, hb], by simp [casRd, HS.event],
              by simp [casRd, HS.event], by simp [casRd, HS.event]⟩) hpd (fun _ => ⟨rfl, by simp [casRd, HS.event, hacq]⟩)
        refine Or.inl ⟨r', s2d, hdiv, hext, s1.trace.toList, ps1.flatMap (fun q => [q.1, q.2]),
          casRd t1.fresh (memAttrOf sc.toOp) 0 (ν1 p).tileD.lanes[0]!.bits x1 (tokU [d0, d1, d2]),
          [casWr t1.fresh (memAttrOf sc.toOp) 0 (ν1 p).tileD.lanes[0]!.bits
            (casW C.lanes[0]!.bits (ν1 v).tileD.lanes[0]!.bits x1) (tokU [d0, d1, d2])], s2.trace.toList,
          ps2.flatMap (fun q => [q.1, q.2]), ?_, ?_, ?_, ?_, ?_, htr2⟩
        · simp [ht1, HS.fresh, htr1]
        · exact hsx r'.F1 ps1 s1.blk s1.next k1 hx1 (fun i h1 h2 => Or.inr ⟨h1, h2⟩) bl1 hpd1
        · exact trR_ext hext hs0.tr (fun e he => by rw [hN1]; exact (hs0.tb1 e he).1) (fun e he => by rw [hN2]; exact (hs0.tb2 e he).1)
        · exact hsx r'.F2 ps2 s2.blk s2.next loopBound hx2 (fun i h1 h2 => Or.inr ⟨h1, h2⟩) (by rw [bl1, hs0.blk]) hpd2
        · cases ps2 with
          | nil => simp at hpl2; unfold loopBound at hpl2; have := Nat.two_pow_pos 64; omega
          | cons q _ => simp
    · obtain ⟨n2, al2, bl2, un2, rd2, at2, l2, _, _, mem2, ps2, hpl2, htr2, hx2, hpd2, hact2⟩ :=
        spin_iters o2 fm cx hs ν2 C One hc2 hcz hone2 hone1 hw k2 s2 cs2 t2 ds2 hit2 hs0.attr2 hl2
      match ds2, l2 with
      | [f0, f1, f2], _ =>
      simp only [spinF, List.length_cons, List.length_nil, ite_true] at hfin2
      obtain ⟨mm2, pe2, L2, hpre2, hrun2, hres2, _, hbk2, _⟩ := spin_iter o2 fm cx hs ν2 C One hc2 hcz hone2 hone1 hw f0 f1 f2 t2 at2 _ _ hfin2
      simp only at hres2
      rw [← hp] at hx2
      rw [← hp, ← hv] at hrun2
      rw [← hp, ← hv, ← hm] at hpre2 hact2
      have hmm : mm1 = mm2 := atomicPre_mm hpre1 hpre2
      subst hmm
      -- the tokens
      have hTok : TokR r (tokU cs1) (tokU cs2) := by
        refine tokR_union hcs.1 fun i h1 h2 => ?_
        have := hcs.2 i h1 h2
        have hi : i < 3 := by rw [← hl]; exact h1
        have hg : [false, false, false].getD i true = false := by
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
        rw [hg] at this; exact this
      have hD := tokR_spin ro hN1 hN2 hTok mem1 mem2
      have hDb1 : ∀ y ∈ tokU [d0, d1, d2], y < t1.next := by
        intro y hy; rcases (mem1 y).mp hy with h | h
        · have := hTok.1.1 y h; omega
        · omega
      have hDb2 : ∀ y ∈ tokU [f0, f1, f2], y < t2.next := by
        intro y hy; rcases (mem2 y).mp hy with h | h
        · have := hTok.1.2 y h; omega
        · omega
      have hact : 0 < k1 ∨ 0 < k2 → (List.range (ν1 p).tileD.lanes.size).filter (laneActive mm1) = [0] := by
        rintro (h | h)
        · obtain ⟨mm', pe', D0, h0, hf⟩ := hact1 h
          obtain ⟨_, h0'⟩ := atomicPre_nil hpre1
          rw [h0] at h0'; simp only [Except.ok.injEq, Prod.mk.injEq] at h0'; rw [← h0'.1]; exact hf
        · obtain ⟨mm', pe', D0, h0, hf⟩ := hact2 h
          obtain ⟨_, h0'⟩ := atomicPre_nil hpre1
          rw [h0] at h0'; simp only [Except.ok.injEq, Prod.mk.injEq] at h0'; rw [← h0'.1]; exact hf
      have hsrr := spin_post hs0 n1 al1 bl1 un1 rd1 n2 al2 bl2 un2 rd2 ps1 ps2 hpl1 hpl2 htr1 htr2 hx1 hx2 hrun1 hrun2
        hD hDb1 hDb2 hact (fun i => by rw [zero_lane hcz i]; rfl) hrel (hbk1 rfl) (hbk2 rfl) hpd1 hpd2 hacq
      refine Or.inr ⟨r.spin s1.next k1 s2.next k2, some _, s2', hloop2, renExt_spin r _ _ _ _ hN1 hN2, ?_, hsrr⟩
      have hρ : (r.spin s1.next k1 s2.next k2).ρ t1.next = t2.next := by simp [Ren.spin, n1, n2]
      have hnf1 : ¬ (r.spin s1.next k1 s2.next k2).F1 t1.next := by
        simp only [Ren.spin, not_or]; exact ⟨fun h => by have := hs0.fb1 _ h; omega, by omega⟩
      have hnf2 : ¬ (r.spin s1.next k1 s2.next k2).F2 t2.next := by
        simp only [Ren.spin, not_or]; exact ⟨fun h => by have := hs0.fb2 _ h; omega, by omega⟩
      have htk := tokR_cons hD hρ hnf1 hnf2 (by simp [Ren.spin]; omega) (by simp [Ren.spin]; omega)
      show VRM _ _ _ vs1 vs2
      rw [hres1, hres2]
      refine ⟨⟨rfl, fun i h1 _ => ?_⟩, fun i h1 _ hM => ?_⟩
      · have hi : i < 3 := by simpa using h1
        have hv : VR (r.spin s1.next k1 s2.next k2) false (.token (t1.next :: tokU [d0, d1, d2])) (.token (t2.next :: tokU [f0, f1, f2])) :=
          Or.inr ⟨_, _, rfl, rfl, htk⟩
        match i, hi with
        | 0, _ => exact hv
        | 1, _ => exact hv
        | 2, _ => exact hv
      · have hi : i < 3 := by simpa using h1
        match i, hi with
        | 0, _ => simp at hM
        | 1, _ => simp at hM
        | 2, _ => simp at hM

end TIV.Meta.Ren
