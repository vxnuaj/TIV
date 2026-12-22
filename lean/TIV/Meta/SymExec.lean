import TIV.Meta.SymView

/-! # The symbolic run of whole kernel bodies

`symExec` runs a kernel body symbolically, including `if` and `for`, with the view-aware memory
step `symMemV`; `symCheck2_sound` turns a successful run into the non-vacuity witness. -/

namespace TIV.Meta

open TIV TIV.Sem

/-! ### The symbolic run of whole trees: `if` and `for` -/

/-- `for` iteration in the symbolic run (as `loopIter`). -/
def iterS (run : Int → List SVal → HS → Option (SCtrl × List SVal × HS)) (stp hi maxv : Int) :
    Nat → Int → List SVal → HS → Option (List SVal × HS)
  | 0, _, c, s => some (c, s)
  | n + 1, iv, c, s =>
    if iv ≥ hi then some (c, s) else
    (run iv c s).bind fun p =>
      match p.1 with
      | .cont => if iv + stp > maxv then none else iterS run stp hi maxv n (iv + stp) p.2.1 p.2.2
      | _ => none

/-- The symbolic run of a tree (as `exec` under `fmZ`), with fuel for the nesting depth. -/
def symExec (o : Oracle) (cx : Ctx) (b : AEnv) :
    Nat → STree → List (Nat × SVal) → HS → Option (SCtrl × List SVal × HS)
  | 0, _, _, _ => none
  | _ + 1, .done c as, E, s => some (c, as.map (lookS b E), s)
  | f + 1, .bid g res t, E, s => symExec o cx b f t (bindLS E res ((bidVals cx g).map .conc)) s
  | f + 1, .pure sg args res n t, E, s =>
    match symPureZ sg.toOp (args.map (lookS b E)) with
    | some rs => if rs.length = n then symExec o cx b f t (bindLS E res rs) s else none
    | none => none
  | f + 1, .mem sg args res n t, E, s =>
    (symMemV o sg.toOp (args.map (lookS b E)) s).bind fun p =>
      if p.1.length = n then symExec o cx b f t (bindLS E res p.1) p.2 else none
  | f + 1, .mov srcs res t, E, s => symExec o cx b f t (bindLS E res (srcs.map (lookS b E))) s
  | f + 1, .ite c t e, E, s =>
    match asTile (lookS b E c).den with
    | .ok ct =>
      match condBit ct with
      | .ok bit => if bit % 2 == 1 then symExec o cx b f t E s else symExec o cx b f e E s
      | .error _ => none
    | .error _ => none
  | f + 1, .loop uns lb ub' st init iv body res n t, E, s =>
    match forBounds uns (lookS b E lb).den (lookS b E ub').den (lookS b E st).den with
    | .ok (e, lo, hi, stp, maxv, bound) =>
      (iterS (fun i carried s1 =>
          if carried.length = init.length then
            symExec o cx b f body (bindLS E iv (.conc (scalarTile e (ofInt e.width i)) :: carried)) s1
          else none) stp hi maxv bound lo (init.map (lookS b E)) s).bind fun p =>
        if p.1.length = n then symExec o cx b f t (bindLS E res p.1) p.2 else none
    | .error _ => none
  | f + 1, .red sg args bargs body res t, E, s =>
    if redOK sg args bargs body then
      match args.map (lookS b E) with
      | [v] =>
        match toSym v with
        | some tt =>
          if (tt.f.noPoison && decide (0 < tt.shape[redDim sg.toOp]!) && sg.outs.length == 1) = true then
            symExec o cx b f t (bindLS E res [.sym ⟨tt.shape.eraseIdx (redDim sg.toOp), tt.elem, .k (.v 0)⟩])
              { s with nreduce := s.nreduce + 1 }
          else none
        | none => none
      | _ => none
    else none
  | _ + 1, _, _, _ => none

/-- The straight-line prefix of `symExec` (its steps, without fuel). -/
def symPreV (o : Oracle) (cx : Ctx) (b : AEnv) :
    Nat → STree → List (Nat × SVal) → HS → Option (List (Nat × SVal) × HS)
  | 0, _, E, s => some (E, s)
  | k + 1, .bid g res t, E, s => symPreV o cx b k t (bindLS E res ((bidVals cx g).map .conc)) s
  | k + 1, .pure sg args res n t, E, s =>
    match symPureZ sg.toOp (args.map (lookS b E)) with
    | some rs => if rs.length = n then symPreV o cx b k t (bindLS E res rs) s else none
    | none => none
  | k + 1, .mem sg args res n t, E, s =>
    (symMemV o sg.toOp (args.map (lookS b E)) s).bind fun p =>
      if p.1.length = n then symPreV o cx b k t (bindLS E res p.1) p.2 else none
  | k + 1, .mov srcs res t, E, s => symPreV o cx b k t (bindLS E res (srcs.map (lookS b E))) s
  | _ + 1, _, E, s => some (E, s)

/-- **Splitting the symbolic run** after `k` straight-line nodes. -/
theorem symExec_pre (o : Oracle) (cx : Ctx) (b : AEnv) :
    ∀ (k : Nat) (t : STree) (E : List (Nat × SVal)) (s : HS) (F : Nat), k ≤ nStraight t →
      symExec o cx b (F + k) t E s =
        match symPreV o cx b k t E s with
        | some (E', s') => symExec o cx b F (dropS k t) E' s'
        | none => none
  | 0, t, E, s, F, _ => rfl
  | k + 1, .bid g res t, E, s, F, h => by
    simp only [nStraight] at h
    rw [show F + (k + 1) = (F + k) + 1 by omega]
    simp only [symExec, symPreV, dropS]
    exact symExec_pre o cx b k t _ s F (by omega)
  | k + 1, .pure sg args res n t, E, s, F, h => by
    simp only [nStraight] at h
    rw [show F + (k + 1) = (F + k) + 1 by omega]
    simp only [symExec, symPreV, dropS]
    cases hp : symPureZ sg.toOp (List.map (lookS b E) args) with
    | none => rfl
    | some rs =>
      simp only
      by_cases hl : rs.length = n
      · rw [if_pos hl, if_pos hl]; exact symExec_pre o cx b k t _ s F (by omega)
      · rw [if_neg hl, if_neg hl]
  | k + 1, .mem sg args res n t, E, s, F, h => by
    simp only [nStraight] at h
    rw [show F + (k + 1) = (F + k) + 1 by omega]
    simp only [symExec, symPreV, dropS]
    cases hp : symMemV o sg.toOp (List.map (lookS b E) args) s with
    | none => rfl
    | some r =>
      obtain ⟨rs, s'⟩ := r
      simp only [Option.bind_some]
      by_cases hl : rs.length = n
      · rw [if_pos hl, if_pos hl]; exact symExec_pre o cx b k t _ s' F (by omega)
      · rw [if_neg hl, if_neg hl]
  | k + 1, .mov srcs res t, E, s, F, h => by
    simp only [nStraight] at h
    rw [show F + (k + 1) = (F + k) + 1 by omega]
    simp only [symExec, symPreV, dropS]
    exact symExec_pre o cx b k t _ s F (by omega)
  | k + 1, .done .., _, _, _, h => by simp [nStraight] at h
  | k + 1, .ite .., _, _, _, h => by simp [nStraight] at h
  | k + 1, .loop .., _, _, _, h => by simp [nStraight] at h
  | k + 1, .wloop .., _, _, _, h => by simp [nStraight] at h
  | k + 1, .red .., _, _, _, h => by simp [nStraight] at h

/-- The non-vacuity witness by the symbolic run of the whole kernel body. -/
def symCheck2 (fuel : Nat) (P : Op) (L : Launch) : Bool :=
  match elabKernel P with
  | some K =>
    if L.grid = 1 then
      ((symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) fuel
          K.body [] { L.initState with blk := 0 }).map fun p =>
        match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false
    else false
  | none => false

theorem map_den_conc (xs : List Val) : (xs.map SVal.conc).map SVal.den = xs := by
  simp only [List.map_map]; exact List.map_id' _

theorem iterS_sound (o : Oracle) (run : Int → List SVal → HS → Option (SCtrl × List SVal × HS))
    (body : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int)
    (hrun : ∀ i c s ctl vs s', run i c s = some (ctl, vs, s') →
      handle o (body i (c.map SVal.den)) s = (.ok (ctl, vs.map SVal.den), s')) :
    ∀ (n : Nat) (iv : Int) (c : List SVal) (s : HS) (vs : List SVal) (s' : HS),
      iterS run stp hi maxv n iv c s = some (vs, s') →
      handle o (loopIter body stp hi maxv n iv (c.map SVal.den)) s = (.ok (vs.map SVal.den), s')
  | 0, iv, c, s, vs, s', h => by
    simp only [iterS, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, iv, c, s, vs, s', h => by
    simp only [iterS] at h
    simp only [loopIter]
    split at h
    · next hge => rw [if_pos hge]; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · next hge =>
      rw [if_neg hge, handle_tick, handle_bind]
      cases hr : run iv c s with
      | none => rw [hr] at h; cases h
      | some pr =>
        obtain ⟨ctl, vs1, s1⟩ := pr
        rw [hr] at h
        simp only [Option.bind_some] at h
        cases ctl with
        | cont =>
          rw [hrun iv c s .cont vs1 s1 hr]
          simp only at h ⊢
          split at h
          · cases h
          · next hm =>
            rw [if_neg hm]
            exact iterS_sound o run body stp hi maxv hrun n (iv + stp) vs1 s1 vs s' h
        | _ => simp at h

theorem envOf_denE_bindLS (b : AEnv) (E : List (Nat × SVal)) (res : Nat) (vs : List SVal) :
    bindN (envOf b (denE E)) res (vs.map SVal.den) = envOf b (denE (bindLS E res vs)) := by
  rw [denE_bindLS, envOf_bindL]

theorem get_den (b : AEnv) (E : List (Nat × SVal)) (x : Nat) : (envOf b (denE E)).get x = (lookS b E x).den :=
  (lookS_den b E x).symm

/-- **Soundness of the symbolic run of whole trees.** -/
theorem symExec_sound (o : Oracle) (hu : ∀ k, o.unspec k = 0) (cx : Ctx) (b : AEnv) :
    ∀ (f : Nat) (t : STree) (E : List (Nat × SVal)) (s : HS) (c : SCtrl) (vs : List SVal) (s' : HS),
      symExec o cx b f t E s = some (c, vs, s') →
      handle o (exec fmZ cx t (envOf b (denE E))) s = (.ok (c, vs.map SVal.den), s')
  | 0, t, E, s, c, vs, s', h => by simp [symExec] at h
  | f + 1, .done c0 as, E, s, c, vs, s', h => by
    simp only [symExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [exec, pure, handle]
    congr 3
    rw [List.map_map]; congr 1; funext x; exact (lookS_den b E x).symm
  | f + 1, .bid g res t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    have := symExec_sound o hu cx b f t _ s c vs s' h
    rw [← envOf_denE_bindLS, map_den_conc] at this
    exact this
  | f + 1, .pure sg args res n t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    split at h
    · next rs hp =>
      have hs := symPureZ_sound sg.toOp _ rs hp
      rw [args_den] at hs
      rw [hs]
      simp only
      split at h
      · next hl =>
        rw [if_pos (by simpa using hl), envOf_denE_bindLS]
        exact symExec_sound o hu cx b f t _ s c vs s' h
      · cases h
    · cases h
  | f + 1, .mem sg args res n t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    cases hm : symMemV o sg.toOp (List.map (lookS b E) args) s with
    | none => rw [hm] at h; cases h
    | some pr =>
      obtain ⟨rs, s1⟩ := pr
      rw [hm] at h
      simp only [Option.bind_some] at h
      have hs := symMemV_sound o hu sg.toOp _ rs s s1 hm
      rw [args_den] at hs
      rw [handle_bind, hs]
      simp only
      split at h
      · next hl =>
        rw [if_pos (by simpa using hl), envOf_denE_bindLS]
        exact symExec_sound o hu cx b f t _ s1 c vs s' h
      · cases h
  | f + 1, .mov srcs res t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    rw [← args_den, envOf_denE_bindLS]
    exact symExec_sound o hu cx b f t _ s c vs s' h
  | f + 1, .ite cv t e, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    rw [handle_bind, get_den]
    split at h
    · next ct hct =>
      rw [handle_lift, hct]
      simp only
      rw [handle_bind]
      split at h
      · next bit hb =>
        rw [handle_lift, hb]
        simp only
        split at h
        · next hb1 => rw [hb1]; exact symExec_sound o hu cx b f t E s c vs s' h
        · next hb1 => simp only [Bool.not_eq_true] at hb1; rw [hb1]; exact symExec_sound o hu cx b f e E s c vs s' h
      · cases h
    · cases h
  | f + 1, .loop uns lb ub' st init iv body res n t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    simp only [exec]
    rw [handle_bind, get_den, get_den, get_den]
    split at h
    · next e lo hi stp maxv bound hfb =>
      rw [handle_lift, hfb]
      simp only
      rw [handle_bind]
      cases hit : iterS (fun i carried s1 =>
          if carried.length = init.length then
            symExec o cx b f body (bindLS E iv (.conc (scalarTile e (ofInt e.width i)) :: carried)) s1
          else none) stp hi maxv bound lo (init.map (lookS b E)) s with
      | none => rw [hit] at h; cases h
      | some pr =>
        obtain ⟨vs1, s1⟩ := pr
        rw [hit] at h
        simp only [Option.bind_some] at h
        have hl := iterS_sound o _ (fun i carried =>
            if carried.length = init.length then
              exec fmZ cx body (bindN (envOf b (denE E)) iv (scalarTile e (ofInt e.width i) :: carried))
            else .fail (.ub "loop arity")) stp hi maxv
          (fun i c0 s0 ctl vs0 s0' hr => by
            split at hr
            · next hlen =>
              rw [if_pos (by simpa using hlen)]
              have := symExec_sound o hu cx b f body _ s0 ctl vs0 s0' hr
              rw [← envOf_denE_bindLS] at this
              simpa [SVal.den] using this
            · cases hr)
          bound lo (init.map (lookS b E)) s vs1 s1 hit
        rw [show (init.map (lookS b E)).map SVal.den = init.map (envOf b (denE E)).get from args_den b E init] at hl
        rw [hl]
        simp only
        split at h
        · next hn =>
          rw [if_pos (by simpa using hn), envOf_denE_bindLS]
          exact symExec_sound o hu cx b f t _ s1 c vs s' h
        · cases h
    · cases h
  | f + 1, .wloop .., E, s, c, vs, s', h => by simp [symExec] at h
  | f + 1, .red sg args bargs body res t, E, s, c, vs, s', h => by
    simp only [symExec] at h
    split at h
    · next hok =>
      have hok' := hok
      unfold redOK at hok'
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok'
      obtain ⟨⟨⟨⟨⟨hns, ho⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok'
      have hred : ∀ v c, redRun sg.toOp v c = reduceRun sg.toOp v c := fun v c => by
        unfold redRun; split
        · rename_i hh; simp_all
        · rfl
      split at h
      · next v hv =>
        split at h
        · next tt htt =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            obtain ⟨⟨hnp, hlen⟩, hout⟩ := hc
            match body, hbody with
            | .pure sc [b0, b1] r 1 (.done .yld [r']), hbody =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
              obtain ⟨⟨⟨⟨hf, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
              subst b0 b1 r'
              have hcomb : ∀ (ν : AEnv) acc x, (fun xs => if xs.length = bargs.length then
                  exec fmZ cx (.pure sc [bargs.head!, bargs.head! + 1] r 1 (.done .yld [r])) (bindN ν bargs.head! xs)
                  else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fmZ sc.toOp.short acc [x]]) := by
                intro ν acc x
                simp only [List.length_cons, List.length_nil, hb, ite_true]
                rw [comb_red fmZ cx sc _ r hf (by simp_all) ν acc x]
                rfl
              have hargs : args.map (envOf b (denE E)).get = [.tile tt.den] := by
                rw [← args_den, hv]; simp [toSym_den v tt htt]
              simp only [exec, hred]
              rw [hargs, handle_bind,
                reduceRun_Z o sg.toOp sc.toOp.short tt _ (hcomb _) hnp (by simpa using hid) hlen s]
              simp only
              rw [if_pos (by simp [hout]),
                show [Val.tile (STile.mk (tt.shape.eraseIdx (redDim sg.toOp)) tt.elem (.k (.v 0))).den] =
                  [SVal.sym ⟨tt.shape.eraseIdx (redDim sg.toOp), tt.elem, .k (.v 0)⟩].map SVal.den from rfl,
                envOf_denE_bindLS]
              exact symExec_sound o hu cx b f t _ _ c vs s' h
          · cases h
        · cases h
      · cases h
    · cases h

/-- **Soundness of the symbolic witness check of whole trees.** -/
theorem symCheck2_sound (fuel : Nat) (P : Op) (L : Launch) (h : symCheck2 fuel P L = true) :
    (match handle Oracle.canonical (program fmZ P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true := by
  unfold symCheck2 at h
  split at h
  · next K hK =>
    split at h
    · next hg =>
      cases hs : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          fuel K.body [] { L.initState with blk := 0 } with
      | none => rw [hs] at h; cases h
      | some pr =>
        obtain ⟨c, vs, s'⟩ := pr
        rw [hs] at h
        simp only [Option.map_some, Option.getD_some] at h
        apply run_of_exec fmZ P L K hK hg
        have := symExec_sound Oracle.canonical (fun _ => rfl) { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          fuel K.body [] { L.initState with blk := 0 } c vs s' hs
        rw [show envOf (bindN (fun _ => default) 0 (paramVals K L)) (denE []) =
          bindN (fun _ => default) 0 (paramVals K L) from rfl] at this
        rw [this]
        exact h
    · cases h
  · cases h

/-- The witness check split after `k` straight-line nodes: `hA` evaluates the prefix to the literal
`(E1, S1)`, `hB` the rest from it (each checked separately). -/
theorem symCheck3_sound (P : Op) (L : Launch) (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS)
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
      | none => false) = true) :
    (match handle Oracle.canonical (program fmZ P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true := by
  split at hB
  · next K hK =>
    rw [hK] at hA
    simp only at hA
    split at hB
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      split at hB
      · next c vs s' hs =>
        apply run_of_exec fmZ P L K hK hc.1
        have hfull : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
            (F + k) K.body [] { L.initState with blk := 0 } = some (c, vs, s') := by
          rw [symExec_pre _ _ _ k K.body [] _ F hc.2, hA]; exact hs
        have := symExec_sound Oracle.canonical (fun _ => rfl) { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
          (F + k) K.body [] { L.initState with blk := 0 } c vs s' hfull
        rw [show envOf (bindN (fun _ => default) 0 (paramVals K L)) (denE []) =
          bindN (fun _ => default) 0 (paramVals K L) from rfl] at this
        rw [this]
        exact hB
      · cases hB
    · cases hB
  · cases hB

/-- The split witness check with the elaborated kernel given as a literal `K` (`hK`), so that the
pieces need not elaborate `P` again. -/
theorem symCheck4_sound (P : Op) (L : Launch) (K : Kernel) (k F : Nat) (E1 : List (Nat × SVal)) (S1 : HS)
    (hK : elabKernel P = some K) (hg : (L.grid == 1 && decide (k ≤ nStraight K.body)) = true)
    (hA : symPreV Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) k K.body []
      { L.initState with blk := 0 } = some (E1, S1))
    (hB : ((symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
        (dropS k K.body) E1 S1).map fun p =>
          match p.1 with | .ret | .next => raceFreeFast p.2.2.trace.toList | _ => false).getD false = true) :
    (match handle Oracle.canonical (program fmZ P L) L.initState with
      | (.ok (), s) => raceFreeFast s.trace.toList | _ => false) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  cases hs : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L)) F
      (dropS k K.body) E1 S1 with
  | none => rw [hs] at hB; cases hB
  | some pr =>
    obtain ⟨c, vs, s'⟩ := pr
    rw [hs] at hB
    simp only [Option.map_some, Option.getD_some] at hB
    apply run_of_exec fmZ P L K hK hg.1
    have hfull : symExec Oracle.canonical { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
        (F + k) K.body [] { L.initState with blk := 0 } = some (c, vs, s') := by
      rw [symExec_pre _ _ _ k K.body [] _ F hg.2, hA]; exact hs
    have := symExec_sound Oracle.canonical (fun _ => rfl) { blk := 0, grid := 1 } (bindN (fun _ => default) 0 (paramVals K L))
      (F + k) K.body [] { L.initState with blk := 0 } c vs s' hfull
    rw [show envOf (bindN (fun _ => default) 0 (paramVals K L)) (denE []) =
      bindN (fun _ => default) 0 (paramVals K L) from rfl] at this
    rw [this]
    exact hB

/-! ### Splitting the symbolic run at a `for` loop

A certificate may check one loop per module: `symLoopStep` runs a `for` node and binds its results,
and `symExec_loop` continues from there. -/

/-- The run of one `for` node (as `symExec`), returning the environment after it. -/
def symLoopStep (o : Oracle) (cx : Ctx) (b : AEnv) (f : Nat) :
    STree → List (Nat × SVal) → HS → Option (List (Nat × SVal) × HS)
  | .loop uns lb ub' st init iv body res n _, E, s =>
    match forBounds uns (lookS b E lb).den (lookS b E ub').den (lookS b E st).den with
    | .ok (e, lo, hi, stp, maxv, bound) =>
      (iterS (fun i carried s1 =>
          if carried.length = init.length then
            symExec o cx b f body (bindLS E iv (.conc (scalarTile e (ofInt e.width i)) :: carried)) s1
          else none) stp hi maxv bound lo (init.map (lookS b E)) s).bind fun p =>
        if p.1.length = n then some (bindLS E res p.1, p.2) else none
    | .error _ => none
  | _, _, _ => none

/-- The continuation of a `for` node. -/
def loopNext : STree → STree
  | .loop _ _ _ _ _ _ _ _ _ t => t
  | t => t

theorem symExec_loop (o : Oracle) (cx : Ctx) (b : AEnv) (f : Nat) (t : STree) (E E' : List (Nat × SVal))
    (s s' : HS) (h : symLoopStep o cx b f t E s = some (E', s')) :
    symExec o cx b (f + 1) t E s = symExec o cx b f (loopNext t) E' s' := by
  cases t with
  | loop uns lb ub' st init iv body res n k =>
    simp only [symLoopStep] at h
    simp only [symExec, loopNext]
    split at h
    · rename_i e lo hi stp maxv bound hb
      cases hi' : iterS (fun i carried s1 =>
          if carried.length = init.length then
            symExec o cx b f body (bindLS E iv (.conc (scalarTile e (ofInt e.width i)) :: carried)) s1
          else none) stp hi maxv bound lo (init.map (lookS b E)) s with
      | none => rw [hi'] at h; cases h
      | some p =>
        rw [hi'] at h
        simp only [Option.bind_some] at h ⊢
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [if_pos hl]
        · cases h
    · cases h
  | _ => simp [symLoopStep] at h

theorem symExec_pre_eq (o : Oracle) (cx : Ctx) (b : AEnv) (k F : Nat) (t : STree) (E E' : List (Nat × SVal))
    (s s' : HS) (hk : k ≤ nStraight t) (h : symPreV o cx b k t E s = some (E', s')) :
    symExec o cx b (F + k) t E s = symExec o cx b F (dropS k t) E' s' := by
  rw [symExec_pre o cx b k t E s F hk, h]

/-! ### Splitting inside a loop that runs once, and at `reduce` nodes -/

/-- The run of one `reduce` node (as `symExec`), returning the environment and state after it. -/
def symRedStep (o : Oracle) (cx : Ctx) (b : AEnv) :
    STree → List (Nat × SVal) → HS → Option (List (Nat × SVal) × HS)
  | .red sg args bargs body res _, E, s =>
    if redOK sg args bargs body then
      match args.map (lookS b E) with
      | [v] =>
        match toSym v with
        | some tt =>
          if (tt.f.noPoison && decide (0 < tt.shape[redDim sg.toOp]!) && sg.outs.length == 1) = true then
            some (bindLS E res [.sym ⟨tt.shape.eraseIdx (redDim sg.toOp), tt.elem, .k (.v 0)⟩],
              { s with nreduce := s.nreduce + 1 })
          else none
        | none => none
      | _ => none
    else none
  | _, _, _ => none

/-- The continuation of a `reduce` node. -/
def redNext : STree → STree
  | .red _ _ _ _ _ t => t
  | t => t

theorem symExec_red (o : Oracle) (cx : Ctx) (b : AEnv) (f : Nat) (t : STree) (E E' : List (Nat × SVal))
    (s s' : HS) (h : symRedStep o cx b t E s = some (E', s')) :
    symExec o cx b (f + 1) t E s = symExec o cx b f (redNext t) E' s' := by
  cases t with
  | red sg args bargs body res k =>
    simp only [symRedStep] at h
    simp only [symExec, redNext]
    split at h
    · rename_i hok
      rw [if_pos hok]
      split at h
      · rename_i v hv
        split at h
        · rename_i tt htt
          split at h
          · rename_i hc
            rw [if_pos hc]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => simp [symRedStep] at h

/-- For a `for` node that runs its body exactly once: the environment the body starts in. -/
def loopHead (b : AEnv) : STree → List (Nat × SVal) → Option (List (Nat × SVal))
  | .loop uns lb ub' st init iv _ _ _ _, E =>
    match forBounds uns (lookS b E lb).den (lookS b E ub').den (lookS b E st).den with
    | .ok (e, lo, hi, stp, maxv, bound) =>
      if decide (lo < hi ∧ hi ≤ lo + stp ∧ lo + stp ≤ maxv ∧ 2 ≤ bound) then
        some (bindLS E iv (.conc (scalarTile e (ofInt e.width lo)) :: init.map (lookS b E)))
      else none
    | .error _ => none
  | _, _ => none

/-- The body of a `for` node. -/
def loopBody : STree → STree
  | .loop _ _ _ _ _ _ body _ _ _ => body
  | t => t

/-- The environment after a `for` node whose body yielded `vs`. -/
def loopExit : STree → List (Nat × SVal) → List SVal → Option (List (Nat × SVal))
  | .loop _ _ _ _ init _ _ res n _, E, vs =>
    if vs.length = init.length ∧ vs.length = n then some (bindLS E res vs) else none
  | _, _, _ => none

theorem symLoopStep_once (o : Oracle) (cx : Ctx) (b : AEnv) (f : Nat) (t : STree) (E Eb E' : List (Nat × SVal))
    (s s1 : HS) (vs : List SVal) (h1 : loopHead b t E = some Eb)
    (h2 : symExec o cx b f (loopBody t) Eb s = some (.cont, vs, s1)) (h3 : loopExit t E vs = some E') :
    symLoopStep o cx b f t E s = some (E', s1) := by
  cases t with
  | loop uns lb ub' st init iv body res n k =>
    simp only [loopHead] at h1
    simp only [loopBody] at h2
    simp only [loopExit] at h3
    simp only [symLoopStep]
    split at h1
    · rename_i e lo hi stp maxv bound hb
      split at h1
      · rename_i hc
        simp only [decide_eq_true_eq] at hc
        obtain ⟨hlt, hle, hmx, hbd⟩ := hc
        simp only [Option.some.injEq] at h1; subst h1
        split at h3
        · rename_i hl
          simp only [Option.some.injEq] at h3; subst h3
          obtain ⟨m, rfl⟩ : ∃ m, bound = m + 2 := ⟨bound - 2, by omega⟩
          have hlen : (init.map (lookS b E)).length = init.length := by simp
          simp only [iterS, show ¬ lo ≥ hi by omega, if_false, hlen, if_true, h2, Option.bind_some]
          simp only [show ¬ lo + stp > maxv by omega, if_false]
          simp only [show lo + stp ≥ hi by omega, if_true, Option.bind_some, hl.2, if_true]
        · cases h3
      · cases h1
    · cases h1
  | _ => simp [loopHead] at h1

end TIV.Meta
