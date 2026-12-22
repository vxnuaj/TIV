/-
The renaming check and theorem (contended locks, step d): `tchkR` accepts a kernel
whose control and addresses do not depend on loaded values, renamed tokens or tainted values, except
for lock acquires (spin loops), and `exec_relR` relates any two runs of an accepted kernel, under any
two oracles, up to a renaming of instance ids.
-/
import TIV.Meta.Spin

namespace TIV.Meta.Ren

open TIV TIV.Sem TIV.Meta

variable {o1 o2 : Oracle}

/-! ### The check and the theorem -/

/-- The loop fixpoint over taints and renamed-token marks of `L` carried values, encoded as one list
(taints, then marks). -/
def loopG (L : Nat) (chk : (Nat → Bool) → (Nat → Bool) → (Nat → Option Tile) → Option (List Bool × List Bool))
    (T M : Nat → Bool) (K : Nat → Option Tile) (base : Nat) (pre : List Bool) (c : List Bool) : Option (List Bool) :=
  match chk (tbind T base (pre.length + L) (pre ++ c.take L)) (tbind M base (pre.length + L) (pre ++ c.drop L))
      (tbindK K base (pre.length + L) (List.replicate (pre.length + L) none)) with
  | some (a, a') => if a.length == L && a'.length == L then some (a ++ a') else none
  | none => none

/-- A spin loop body (`spinBody`), recognized; its components. -/
def spinMatch (bargs : Nat) : STree → Option (Sig × Sig × Sig × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | .pure sj [b0, b1, b2] j 1 (.mem sc [p, c, v, m, j'] cr 2 (.pure sk [cr', one] cc 1
      (.ite cc' (.mov [] x (.done .cont [t1, t2, t3])) (.done .brk [t4, t5, t6])))) =>
    if b0 = bargs ∧ b1 = bargs + 1 ∧ b2 = bargs + 2 ∧ j' = j ∧ cr' = cr ∧ cc' = cc ∧ t1 = cr + 1 ∧ t2 = cr + 1 ∧
      t3 = cr + 1 ∧ t4 = cr + 1 ∧ t5 = cr + 1 ∧ t6 = cr + 1 then some (sj, sc, sk, j, cr, cc, x, p, c, v, m, one) else none
  | _ => none

/-- The static conditions of the spin rule. -/
def spinOK (T M : Nat → Bool) (K : Nat → Option Tile) (init : List Nat) (bargs : Nat)
    (q : Sig × Sig × Sig × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (sj, sc, sk, j, cr, cc, _, p, c, v, m, one) := q
  decide (sj.toOp.short = "join_tokens") && decide (sc.toOp.short = "atomic_cas_tko") && decide (sk.toOp.short = "cmpi") &&
    decide (segsOf sc.toOp = [1, 1, 1, 1, 1]) && decide ((enumV sk.toOp "comparison_predicate").getD "" = "equal") &&
    [p, c, v, m, one].all (fun y => decide (y ≠ bargs ∧ y ≠ bargs + 1 ∧ y ≠ bargs + 2 ∧ y ≠ j)) &&
    decide (one ≠ cr ∧ one ≠ cr + 1 ∧ cc ≠ cr + 1) && [p, c, v, m, one].all (fun y => !T y && !M y) &&
    (match K c with
      | some C => C.lanes.toList.all (fun l => decide (l = .v 0)) && decide (1 ≤ C.elem.width)
      | none => false) &&
    (match K one with | some O => decide (O.lanes = #[.v 1]) | none => false) &&
    decide ((memAttrOf sc.toOp).ord = .acquire) && decide (init.length = 3) && init.all (fun y => !T y)

def spinRule (T M : Nat → Bool) (K : Nat → Option Tile) (init : List Nat) (bargs : Nat) (body : STree) (n : Nat) : Bool :=
  match spinMatch bargs body with
  | some q => spinOK T M K init bargs q && n == 3
  | none => false

/-- The renaming check: `some (taints, marks)` of the values the tree finishes with. -/
def tchkR : STree → (Nat → Bool) → (Nat → Bool) → (Nat → Option Tile) → Option (List Bool × List Bool)
  | .done _ as, T, M, _ => some (as.map T, as.map M)
  | .bid _ res k, T, M, K => tchkR k (tbind T res 3 [false, false, false]) (tbind M res 3 [false, false, false])
      (tbindK K res 3 [none, none, none])
  | .pure s args res n k, T, M, K =>
    if args.all (fun x => !T x && !M x) then
      tchkR k (tbind T res n (List.replicate n false)) (tbind M res n (List.replicate n false))
        (tbindK K res n (constK s n))
    else if s.toOp.short == "join_tokens" && args.all (fun x => !T x) && n == 1 then
      tchkR k (tbind T res 1 [false]) (tbind M res 1 [true]) (tbindK K res 1 [none])
    else if (simOp s.toOp.short (args.map T) || simArith s.toOp (args.map T)) && args.all (fun x => !M x) && n == 1 then
      tchkR k (tbind T res 1 [true]) (tbind M res 1 [false]) (tbindK K res 1 [none])
    else none
  | .mem s args res n k, T, M, K =>
    if memOKR s args T M K then
      tchkR k (tbind T res n (memOutR s)) (tbind M res n (memOutM s)) (tbindK K res n (List.replicate n none))
    else none
  | .mov srcs res k, T, M, K =>
    tchkR k (tbind T res srcs.length (srcs.map T)) (tbind M res srcs.length (srcs.map M)) (tbindK K res srcs.length (srcs.map K))
  | .ite c t e, T, M, K =>
    if T c || M c then none else
    match tchkR t T M K, tchkR e T M K with
    | some (a, a'), some (b, b') => some (tjoin a b, tjoin a' b')
    | _, _ => none
  | .loop _ lb ub st init iv body res n k, T, M, K =>
    if T lb || T ub || T st || M lb || M ub || M st then none else
    match fixLoop (loopG init.length (tchkR body) T M K iv [false]) (2 * init.length + 1) (init.map T ++ init.map M) with
    | some c =>
      if c.length == 2 * init.length then
        tchkR k (tbind T res n (c.take init.length)) (tbind M res n (c.drop init.length)) (tbindK K res n (List.replicate n none))
      else none
    | none => none
  | .wloop init bargs body res n k, T, M, K =>
    if spinRule T M K init bargs body n then
      tchkR k (tbind T res 3 [false, false, false]) (tbind M res 3 [true, true, true]) (tbindK K res 3 [none, none, none])
    else
    match fixLoop (loopG init.length (tchkR body) T M K bargs []) (2 * init.length + 1) (init.map T ++ init.map M) with
    | some c =>
      if c.length == 2 * init.length then
        tchkR k (tbind T res n (c.take init.length)) (tbind M res n (c.drop init.length)) (tbindK K res n (List.replicate n none))
      else none
    | none => none
  | .red s args bargs body res k, T, M, K =>
    if redOK s args bargs body && args.all (fun x => !M x) then
      tchkR k (tbind T res s.outs.length (List.replicate s.outs.length true)) (tbind M res s.outs.length (List.replicate s.outs.length false))
        (tbindK K res s.outs.length (List.replicate s.outs.length none))
    else none

theorem tle_append {a a' c : List Bool} (L : Nat) (ha : a.length = L) (ha' : a'.length = L) (hc : c.length = 2 * L)
    (h : tle (a ++ a') c = true) : tle a (c.take L) = true ∧ tle a' (c.drop L) = true := by
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.length_append] at h ⊢
  obtain ⟨_, h2⟩ := h
  refine ⟨⟨by simp; omega, fun i hi => ?_⟩, ⟨by simp; omega, fun i hi => ?_⟩⟩
  · have := h2 i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < a.length by omega)] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show i < L by omega, if_true]
    exact this
  · have := h2 (L + i) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show a.length ≤ L + i by omega),
      show L + i - a.length = i by omega] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    exact this

theorem tle_append' {a a' c : List Bool} (L : Nat) (ha : a.length = L) (ha' : a'.length = L) (hc : c.length = 2 * L)
    (h : tle (a ++ a') c = true) : tle a (c.take L) = true ∧ tle a' (c.drop L) = true := tle_append L ha ha' hc h

theorem vrm_eq_list {r : Ren} {vs : List Val} (hs : ∀ v ∈ vs, VR r false v v) (n : Nat) :
    VRM r (List.replicate n false) (List.replicate n false) vs vs :=
  ⟨⟨rfl, fun i h1 _ => vr_mono (hs _ (List.getElem_mem h1)) (fun h => by cases h)⟩,
    fun i _ _ _ => ⟨fun _ => rfl, fun _ => Or.inl rfl⟩⟩

theorem vrm_cons_tile {r : Ren} {T M : List Bool} {cs1 cs2 : List Val} (h : VRM r T M cs1 cs2) (t : Tile) :
    VRM r (false :: T) (false :: M) (.tile t :: cs1) (.tile t :: cs2) := by
  refine ⟨⟨by simp [h.1.1], fun i h1 h2 => ?_⟩, fun i h1 h2 hM => ?_⟩
  · match i with
    | 0 => exact Or.inl ⟨rfl, rfl⟩
    | i + 1 => simpa using h.1.2 i (by simpa using h1) (by simpa using h2)
  · match i with
    | 0 => exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
    | i + 1 => simpa using h.2 i (by simpa using h1) (by simpa using h2) (by simpa using hM)

theorem vr_self_of_er {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (hv : ER r T M K ν1 ν2) {x : Nat}
    (hT : T x = false) (hM : M x = false) : VR r false (ν1 x) (ν1 x) := by
  have h := (hv x).1
  rw [hT] at h
  have e := ((hv x).2.1 hM).1 hT
  rw [← e] at h
  exact h

/-- The values of a loop's induction variable (equal in both runs). -/
theorem vrm_iv {r : Ren} {c : List Bool} {L : Nat} {cs1 cs2 : List Val} (h : VRM r (c.take L) (c.drop L) cs1 cs2) (e : ElemTy) (b : Nat) :
    VRM r ([false] ++ c.take L) ([false] ++ c.drop L) (scalarTile e b :: cs1) (scalarTile e b :: cs2) := vrm_cons_tile h _

theorem vrm_nil {r : Ren} (T M : List Bool) : VRM r T M [] [] := ⟨⟨rfl, fun i h1 _ => by simp at h1⟩, fun i h1 _ _ => by simp at h1⟩


theorem spinMatch_sound {bargs : Nat} {body : STree} {sj sc sk : Sig} {j cr cc x p c v m one : Nat}
    (h : spinMatch bargs body = some (sj, sc, sk, j, cr, cc, x, p, c, v, m, one)) :
    body = spinBody sj sc sk bargs j cr cc x p c v m one := by
  unfold spinMatch at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
      rfl
    · cases h
  · cases h

theorem spinRule_sound {T M : Nat → Bool} {K : Nat → Option Tile} {init : List Nat} {bargs : Nat} {body : STree} {n : Nat}
    (h : spinRule T M K init bargs body n = true) :
    ∃ sj sc sk j cr cc x p c v m one, body = spinBody sj sc sk bargs j cr cc x p c v m one ∧
      SpinShape sj sc sk bargs j cr cc p c v m one ∧ (∀ y ∈ [p, c, v, m, one], T y = false ∧ M y = false) ∧
      (∃ C, K c = some C ∧ (∀ l ∈ C.lanes.toList, l = .v 0) ∧ 1 ≤ C.elem.width) ∧
      (∃ O, K one = some O ∧ O.lanes = #[.v 1]) ∧ (memAttrOf sc.toOp).ord = .acquire ∧ init.length = 3 ∧
      (∀ y ∈ init, T y = false) ∧ n = 3 := by
  unfold spinRule at h
  split at h
  · rename_i q hq
    obtain ⟨sj, sc, sk, j, cr, cc, x, p, c, v, m, one⟩ := q
    simp only [spinOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
    refine ⟨sj, sc, sk, j, cr, cc, x, p, c, v, m, one, spinMatch_sound hq,
      ⟨h1, h2, h3, h4, h5, fun y hy => h6 y hy, ⟨h7.1, h7.2.1⟩, h7.2.2⟩, fun y hy => ?_, ?_, ?_, h11, h12, fun y hy => ?_, h14⟩
    · have := h8 y hy; simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this; exact this
    · cases hk : K c with
      | none => rw [hk] at h9; cases h9
      | some C =>
        rw [hk] at h9; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h9
        exact ⟨C, rfl, h9.1, h9.2⟩
    · cases hk : K one with
      | none => rw [hk] at h10; cases h10
      | some O => rw [hk] at h10; simp only [decide_eq_true_eq] at h10; exact ⟨O, rfl, h10⟩
    · have := h13 y hy; simpa using this
  · cases h


set_option maxHeartbeats 8000000 in
theorem exec_relR (fm : FloatModel) (hm : MmaSize fm) (cx : Ctx) :
    ∀ (t : STree) (T M : Nat → Bool) (K : Nat → Option Tile) (outs : List Bool × List Bool), tchkR t T M K = some outs →
      ∀ r ν1 ν2, ER r T M K ν1 ν2 → RelR o1 o2 r (ORR outs.1 outs.2) (exec fm cx t ν1) (exec fm cx t ν2) := by
  intro t
  induction t with
  | done c as =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR, Option.some.injEq] at h; subst h
    exact relR_pure ⟨rfl, vrm_map hν as⟩
  | bid g res k ih =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    simp only [exec]
    have hb : ∀ v ∈ bidVals cx g, VR r false v v := by
      intro v hv; simp only [bidVals, List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact Or.inl ⟨rfl, rfl⟩
    have := er_bindR hν (vrm_eq_list hb 3) res 3 (by cases g <;> rfl)
    exact ih _ _ _ _ h r _ _ this
  | pure s args res n k ih =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · rename_i hall
      have e : args.map ν1.get = args.map ν2.get := seg_eq hν args hall
      have hself : ∀ v ∈ args.map ν1.get, VR r false v v := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        have := List.all_eq_true.mp hall x hx
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
        exact vr_self_of_er hν this.1 this.2
      simp only [exec]
      rw [← e]
      cases hp : pureStep fm s.toOp (args.map ν1.get) with
      | error err => exact relR_fail
      | ok rs =>
        simp only
        by_cases hl : rs.length = n
        · rw [if_pos hl, if_pos hl]
          have hrs : ∀ v ∈ rs, VR r false v v := fun v hv => vr_self_of_tokFrom hself (Tok.pureStep_tok fm _ _ _ hp v hv)
          have hE := er_bindR hν (vrm_eq_list hrs n) res n hl
          refine ih _ _ _ _ h r _ _ ?_
          intro x
          refine ⟨(hE x).1, (hE x).2.1, fun t hk => ?_⟩
          simp only [tbindK] at hk
          split at hk
          · rename_i hx
            have hck : (constK s n).getD (x - res) none = some t := hk
            unfold constK at hck
            split at hck
            · rename_i hc
              have hc' : s.toOp.short = "constant" := by simpa using hc
              rw [pureStep_const fm _ hc'] at hp
              rw [hp] at hck
              split at hck
              · rename_i t0 heq
                have hrs : rs = [.tile t0] := by
                  cases heq; rfl
                subst hrs
                have hn1 : n = 1 := by simpa using hl.symm
                subst hn1
                have hx0 : x - res = 0 := by omega
                rw [hx0] at hck
                simp only [List.getD_cons_zero, Option.some.injEq] at hck
                subst hck
                rw [bindN_apply, bindN_apply, if_pos (by simp; omega), if_pos (by simp; omega)]
                exact ⟨by simp [hx0], by simp [hx0]⟩
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hck
                split at hck <;> simp at hck
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hck
              split at hck <;> simp at hck
          · rename_i hx
            rw [bindN_apply, bindN_apply, if_neg (by rw [hl]; exact hx), if_neg (by rw [hl]; exact hx)]
            exact (hν x).2.2 t hk
        · rw [if_neg hl]; exact relR_fail
    · split at h
      · rename_i _ hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hj
        obtain ⟨⟨hjn, hjt⟩, hn⟩ := hj
        subst hn
        simp only [exec]
        rw [pureStep_join fm _ hjn, pureStep_join fm _ hjn]
        simp only [List.length_cons, List.length_nil, ite_true]
        have hv := vrm_map hν args
        have hu : TokR r (tokU (args.map ν1.get)) (tokU (args.map ν2.get)) := by
          refine tokR_union hv.1.1 fun i h1 h2 => ?_
          have := hv.1.2 i h1 h2
          have hi : i < args.length := by simpa using h1
          have ht : T args[i] = false := by
            have := List.all_eq_true.mp hjt _ (List.getElem_mem hi); simpa using this
          have hg : (args.map T).getD i true = false := by simp [List.getD_eq_getElem?_getD, hi, ht]
          rw [hg] at this
          exact this
        refine ih _ _ _ _ h r _ _ (er_bindR (Tb := [false]) (Mb := [true]) (vs1 := [.token (tokU (args.map ν1.get))])
          (vs2 := [.token (tokU (args.map ν2.get))]) hν ⟨⟨rfl, fun i h1 _ => ?_⟩, fun i h1 _ hM => ?_⟩ res 1 rfl)
        · match i, h1 with
          | 0, _ => exact Or.inr ⟨_, _, rfl, rfl, hu⟩
        · match i, h1 with
          | 0, _ => simp at hM
      · split at h
        · rename_i _ _ hsim
          simp only [Bool.and_eq_true, beq_iff_eq] at hsim
          obtain ⟨⟨hop, hM⟩, hn⟩ := hsim
          subst hn
          simp only [exec]
          have hva : Meta.VRA (args.map T) (args.map ν1.get) (args.map ν2.get) := by
            refine ⟨by simp, fun i h1 h2 => ?_⟩
            have hi : i < args.length := by simpa using h1
            have hm : M args[i] = false := by
              have := List.all_eq_true.mp hM _ (List.getElem_mem hi); simpa using this
            obtain ⟨e1, e2⟩ := (hν args[i]).2.1 hm
            have hg : (args.map T).getD i true = T args[i] := by simp [List.getD_eq_getElem?_getD, hi]
            rw [hg]
            simp only [List.getElem_map, AEnv.get]
            cases ht : T args[i]
            · simp only [Meta.VR, Bool.false_eq_true, ite_false]; exact e1 ht
            · simp only [Meta.VR, ite_true]; exact e2 ht
          cases hp : pureStep fm s.toOp (args.map ν1.get) with
          | error err => exact relR_fail
          | ok rs1 =>
            obtain ⟨rs2, e2, hv⟩ := pureStep_rel fm hm s.toOp (args.map T) _ _ hva (by simp) hop rs1 hp
            rw [e2]
            simp only
            by_cases hl : rs1.length = 1
            · rw [if_pos hl, if_pos (hv.1 ▸ hl)]
              refine ih _ _ _ _ h r _ _ (er_bindR hν (vrm_of_sim (fun i => by cases i <;> rfl) hv.1 fun i h1 h2 => ?_) res 1 hl)
              have := hv.2 i h1 h2
              simpa [Meta.VR] using Meta.vr_sim this
            · rw [if_neg hl]; exact relR_fail
        · cases h
  | mem s args res n k ih =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · rename_i hok
      simp only [exec]
      refine relR_bind (memStep_relR fm s args hν hok) fun r' rs1 rs2 he hrs => ?_
      by_cases hl : rs1.length = n
      · rw [if_pos hl, if_pos (hrs.1.1.1 ▸ hl)]
        exact ih _ _ _ _ h r' _ _ (er_bindR (er_ext he hν) hrs.1 res n hl)
      · rw [if_neg hl]; exact relR_ub
    · cases h
  | mov srcs res k ih =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    simp only [exec]
    refine ih _ _ _ _ h r _ _ ?_
    have hE := er_bindR hν (vrm_map hν srcs) res srcs.length (by simp)
    intro x
    refine ⟨(hE x).1, (hE x).2.1, fun t hk => ?_⟩
    simp only [tbindK] at hk
    split at hk
    · rename_i hx
      have hi : x - res < srcs.length := by omega
      have hg : (srcs.map K).getD (x - res) none = K srcs[x - res] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hg] at hk
      obtain ⟨h1, h2⟩ := (hν srcs[x - res]).2.2 t hk
      rw [bindN_apply, bindN_apply, if_pos (by simp; omega), if_pos (by simp; omega)]
      have g1 : (srcs.map ν1.get).getD (x - res) default = ν1 srcs[x - res] := by simp [List.getD_eq_getElem?_getD, hi, AEnv.get]
      have g2 : (srcs.map ν2.get).getD (x - res) default = ν2 srcs[x - res] := by simp [List.getD_eq_getElem?_getD, hi, AEnv.get]
      rw [g1, g2]
      exact ⟨h1, h2⟩
    · rename_i hx
      rw [bindN_apply, bindN_apply, if_neg (by simpa using hx), if_neg (by simpa using hx)]
      exact (hν x).2.2 t hk
  | ite c t e iht ihe =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      have e : ν1 c = ν2 c := ((hν c).2.1 hc.2).1 hc.1
      split at h
      · rename_i a a' b b' ha hb
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, AEnv.get, e]
        refine relR_bind (relR_lift (R := fun _ x y => x = y) fun a hx => ⟨a, hx, rfl⟩) fun r1 ct1 ct2 he1 hct => ?_
        subst hct
        refine relR_bind (relR_lift (R := fun _ x y => x = y) fun a hx => ⟨a, hx, rfl⟩) fun r2 b1 b2 he2 hb' => ?_
        subst hb'
        have hν' := er_ext (renExt_trans he1 he2) hν
        cases (b1 % 2 == 1)
        · exact relR_mono (ihe _ _ _ _ hb _ _ _ hν') fun _ _ _ hr =>
            ⟨hr.1, vrm_mono hr.2 (tle_join_r a b) (tle_join_r a' b')⟩
        · exact relR_mono (iht _ _ _ _ ha _ _ _ hν') fun _ _ _ hr =>
            ⟨hr.1, vrm_mono hr.2 (tle_join_l a b) (tle_join_l a' b')⟩
      · cases h
  | loop uns lb ub st init iv body res n k ihb ihk =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · cases h
    · rename_i hb
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hb
      split at h
      · rename_i c hc
        split at h
        · rename_i hcl
          have hcl' : c.length = 2 * init.length := by simpa using hcl
          obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
          have hge := fixLoop_ge _ _ _ _ hc
          unfold loopG at hy
          split at hy
          · rename_i a a' hab
            split at hy
            · rename_i hlen
              simp only [Option.some.injEq] at hy; subst hy
              simp only [Bool.and_eq_true, beq_iff_eq] at hlen
              obtain ⟨tA, tM⟩ := tle_append init.length hlen.1 hlen.2 hcl' hle
              obtain ⟨iA, iM⟩ := tle_append init.length (by simp) (by simp) hcl' hge
              have e1 := ((hν lb).2.1 h4).1 h1
              have e2 := ((hν ub).2.1 h5).1 h2
              have e3 := ((hν st).2.1 h6).1 h3
              simp only [exec, AEnv.get, e1, e2, e3]
              refine relR_bind (relR_lift (R := fun _ x y => x = y) fun a hx => ⟨a, hx, rfl⟩) fun r1 bnd1 bnd2 he1 hbd => ?_
              subst hbd
              obtain ⟨el, lo, hi, stp, maxv, bound⟩ := bnd1
              have hν1 := er_ext he1 hν
              refine relR_bind (loopIter_relR _ _ (c.take init.length) (c.drop init.length) stp hi maxv r1 ?_ bound r1 (renExt_refl _)
                lo _ _ (vrm_mono (vrm_map hν1 init) iA iM)) fun r2 vs1 vs2 he2 hvs => ?_
              · intro r' hr' i cs1 cs2 hcs
                by_cases hl : cs1.length = init.length
                · rw [if_pos hl, if_pos (hcs.1.1 ▸ hl)]
                  exact relR_mono (ihb _ _ _ _ hab r' _ _ (er_bindR (er_ext hr' hν1) (vrm_iv hcs el _) iv ([false].length + init.length)
                    (by simp [hl]; omega))) fun _ _ _ hr => ⟨hr.1, vrm_mono hr.2 tA tM⟩
                · rw [if_neg hl]; exact relR_fail
              · by_cases hl : vs1.length = n
                · rw [if_pos hl, if_pos (hvs.1.1 ▸ hl)]
                  exact ihk _ _ _ _ h r2 _ _ (er_bindR (er_ext he2 hν1) hvs res n hl)
                · rw [if_neg hl]; exact relR_fail
            · cases hy
          · cases hy
        · cases h
      · cases h
  | wloop init bargs body res n k ihb ihk =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · rename_i hsr
      obtain ⟨sj, sc, sk, j, cr, cc, x, p, c, v, m, one, hbody, hshape, hTM, ⟨C, hK, hcz, hw⟩, ⟨O, hO, hO1⟩, hrel, hil,
        hiT, hn⟩ := spinRule_sound hsr
      subst hbody hn
      have heq : ∀ y ∈ [p, c, v, m, one], ν1 y = ν2 y := fun y hy => ((hν y).2.1 (hTM y hy).2).1 (hTM y hy).1
      have hc1 : ν1 c = .tile C := ((hν c).2.2 C hK).1
      have hone1 : ν1 one = .tile O := ((hν one).2.2 O hO).1
      have hcs : VRL r [false, false, false] (init.map ν1.get) (init.map ν2.get) := by
        have hv := (vrm_map hν init).1
        have hT : init.map T = [false, false, false] := by
          match init, hil with
          | [a0, a1, a2], _ => simp [hiT a0 (by simp), hiT a1 (by simp), hiT a2 (by simp)]
        rw [hT] at hv; exact hv
      simp only [exec]
      have hf : ∀ ν : AEnv, (fun carried => if carried.length = init.length then
          exec fm cx (spinBody sj sc sk bargs j cr cc x p c v m one) (bindN ν bargs carried) else .fail (.ub "loop arity")) =
          spinF fm cx (spinBody sj sc sk bargs j cr cc x p c v m one) ν bargs := by
        intro ν; funext cs; simp [spinF, hil]
      rw [hf ν1, hf ν2]
      refine relR_bind (spin_loop_relR o1 o2 fm cx hshape hrel ν1 ν2 heq C O hc1 hcz hone1 hO1 hw r _ _ hcs (by simp [hil]))
        fun r' a1 a2 he ho => ?_
      match a1, a2, ho with
      | none, none, _ => exact relR_pure ⟨rfl, vrm_nil _ _⟩
      | some vs1, some vs2, hvs =>
        simp only
        by_cases hl : vs1.length = 3
        · rw [if_pos hl, if_pos (hvs.1.1 ▸ hl)]
          exact ihk _ _ _ _ h r' _ _ (er_bindR (er_ext he hν) hvs res 3 hl)
        · rw [if_neg hl]; exact relR_fail
    · split at h
      · rename_i c hc
        split at h
        · rename_i hcl
          have hcl' : c.length = 2 * init.length := by simpa using hcl
          obtain ⟨y, hy, hle⟩ := fixLoop_sound _ _ _ _ hc
          have hge := fixLoop_ge _ _ _ _ hc
          unfold loopG at hy
          split at hy
          · rename_i a a' hab
            split at hy
            · rename_i hlen
              simp only [Option.some.injEq] at hy; subst hy
              simp only [Bool.and_eq_true, beq_iff_eq] at hlen
              obtain ⟨tA, tM⟩ := tle_append init.length hlen.1 hlen.2 hcl' hle
              obtain ⟨iA, iM⟩ := tle_append init.length (by simp) (by simp) hcl' hge
              simp only [exec]
              refine relR_bind (loopWhile_relR _ _ (c.take init.length) (c.drop init.length) r ?_ loopBound r (renExt_refl _) _ _
                (vrm_mono (vrm_map hν init) iA iM)) fun r2 o1' o2' he2 ho => ?_
              · intro r' hr' cs1 cs2 hcs
                by_cases hl : cs1.length = init.length
                · rw [if_pos hl, if_pos (hcs.1.1 ▸ hl)]
                  have hcs' : VRM r' ([] ++ c.take init.length) ([] ++ c.drop init.length) cs1 cs2 := by simpa using hcs
                  exact relR_mono (ihb _ _ _ _ hab r' _ _ (er_bindR (er_ext hr' hν) hcs' bargs ([].length + init.length)
                    (by simp [hl]))) fun _ _ _ hr => ⟨hr.1, vrm_mono hr.2 tA tM⟩
                · rw [if_neg hl]; exact relR_fail
              · match o1', o2', ho with
                | none, none, _ => exact relR_pure ⟨rfl, vrm_nil _ _⟩
                | some vs1, some vs2, hvs =>
                  simp only
                  by_cases hl : vs1.length = n
                  · rw [if_pos hl, if_pos (hvs.1.1 ▸ hl)]
                    exact ihk _ _ _ _ h r2 _ _ (er_bindR (er_ext he2 hν) hvs res n hl)
                  · rw [if_neg hl]; exact relR_fail
            · cases hy
          · cases hy
        · cases h
      · cases h
  | red s args bargs body res k ihb ihk =>
    intro T M K outs h r ν1 ν2 hν
    simp only [tchkR] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hok, hM⟩ := hok
      unfold redOK at hok
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
      obtain ⟨⟨⟨⟨⟨hns, ho⟩, ha⟩, hb⟩, hid⟩, hbody⟩ := hok
      have hred : ∀ v c, redRun s.toOp v c = reduceRun s.toOp v c := fun v c => by
        unfold redRun; split
        · rename_i hh; simp_all
        · rfl
      match body, hbody with
      | .pure s' [b0, b1] r0 1 (.done .yld [r']), hbody =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hbody
        obtain ⟨⟨⟨⟨hf, hb0⟩, hb1⟩, hr'⟩, hr0, hr1⟩ := hbody
        subst b0 b1 r'
        obtain ⟨a, rfl⟩ := len1 ha
        have hma : M a = false := by simpa using hM
        have hsim : Sim (ν1 a) (ν2 a) := by
          obtain ⟨e1, e2⟩ := (hν a).2.1 hma
          cases ht : T a
          · rw [e1 ht]; exact Or.inl rfl
          · exact e2 ht
        have hc : ∀ ν : AEnv, ∀ acc x, (fun xs => if xs.length = bargs.length then
            exec fm cx (.pure s' [bargs.head!, bargs.head! + 1] r0 1 (.done .yld [r0])) (bindN ν bargs.head! xs)
            else .fail (.ub "reduce arity")) [acc, x] = .ret (.yld, [redStep fm (floatKey s'.toOp) acc [x]]) := by
          intro ν acc x
          simp only [List.length_cons, List.length_nil, hb, ite_true]
          rw [comb_red fm cx s' _ r0 hf (by simp_all) ν acc x]
          rfl
        simp only [exec, hred, List.map_cons, List.map_nil]
        refine relR_bind (reduceRun_relR fm s.toOp (floatKey s'.toOp) hid _ _ hsim _ _ (hc ν1) (hc ν2)) fun r2 vs1 vs2 he2 hvs => ?_
        by_cases hl : vs1.length = s.outs.length
        · rw [if_pos hl, if_pos (hvs.1.1 ▸ hl)]
          exact ihk _ _ _ _ h r2 _ _ (er_bindR (er_ext he2 hν) (by rw [ho]; exact hvs) res _ hl)
        · rw [if_neg hl]; exact relR_fail
    · cases h

end TIV.Meta.Ren
