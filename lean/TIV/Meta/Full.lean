/-
The full-model semantics and refinement (spec §5.5).

Each tile block runs on its own, from the launch's initial state, with its own read oracle (the
value of its k-th read). The candidate execution names events by (tile block, position in the
block's trace).

A block that reaches undefined behavior may afterwards emit arbitrary events (havoc, "anything can
happen"), but only of instances it never allocated: every havoc event has `inst ≥` the block's
`next` when it failed. Havoc lets an undefined execution of `P` contain the events `Q` performs
after `P`'s failure, which is what makes refinement provable (`check_refinesF`). Bounding the
havoc instances keeps havoc from justifying the failing block's own earlier reads: those are
program-order before every havoc event, and MD-23 forbids the cycle.

A block whose `loop` exceeds the iteration bound diverges (MD-26). Divergence is not undefined
behavior: a diverging block emits no havoc, and an execution with a diverging block has no final
memory. NVIDIA §7.8.2 guarantees only that every tile block is eventually scheduled, and §8 states
no eventual visibility, so a block spinning on a lock may legally read a stale value forever;
treating that as undefined would make every cross-block lock undefined.
-/
import TIV.Meta.Lockstep
import TIV.Sem.MemModel

namespace TIV.Sem

/-- The choices for one tile block: the value of its k-th read, its unspecified values and its
reduction orders. -/
structure BlockOracle where
  ans : Nat → Nat
  unspec : Nat → Nat := fun _ => 0
  reduceOrder : Nat → Nat → List Nat := fun _ n => List.range n

def BlockOracle.toOracle (b : BlockOracle) : Oracle :=
  { read := some fun tr _ => b.ans (tr.countP fun e => e.kind == .read), unspec := b.unspec,
    reduceOrder := b.reduceOrder }

/-- The effect tree of tile block `k`. -/
def blockTree (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) : M (SCtrl × List Val) :=
  Eff.setBlk k (.ret ()) >>= fun _ =>
    exec fm { blk := k, grid := L.grid } K.body (bindN (fun _ => default) 0 (paramVals K L))

/-- Tile block `k` run on its own (MD-24). -/
def blockRun (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) (b : BlockOracle) :
    Except Fail (SCtrl × List Val) × HS :=
  handle b.toOracle (blockTree fm K L k) L.initState

/-- A block completes when its body ends by falling through or `return`. -/
def BlockOk (r : Except Fail (SCtrl × List Val) × HS) : Prop :=
  ∃ c vs, r.1 = .ok (c, vs) ∧ (c = .ret ∨ c = .next)

/-- A block diverges when a `loop` exceeds the iteration bound (MD-26). -/
def Diverges (r : Except Fail (SCtrl × List Val) × HS) : Prop := r.1 = .error .diverge

/-- A block is undefined when it neither completes nor diverges. -/
def BlockUB (r : Except Fail (SCtrl × List Val) × HS) : Prop := ¬ BlockOk r ∧ ¬ Diverges r

/-- Havoc after undefined behavior: none for a block that completes or diverges; otherwise events
of instances the block never allocated. -/
def HavocOk (runs : Nat → Except Fail (SCtrl × List Val) × HS) (H : Nat → List Event) : Prop :=
  ∀ k, (¬ BlockUB (runs k) → H k = []) ∧ ∀ e ∈ H k, (runs k).2.next ≤ e.inst

/-- The candidate execution of the block runs `runs` with havoc `H`. Event `(k, i)` is position
`i` of block `k`'s trace followed by its havoc, tagged with tile block `k` (every real event already
carries `k`). -/
def execOf (L : Launch) (runs : Nat → Except Fail (SCtrl × List Val) × HS) (H : Nat → List Event) :
    MM.Exe (Nat × Nat) where
  ev := fun ki => if ki.1 < L.grid then { ((runs ki.1).2.trace.toList ++ H ki.1).getD ki.2 default with blk := ki.1 }
    else default
  dom := fun ki => ki.1 < L.grid ∧ ki.2 < ((runs ki.1).2.trace.toList ++ H ki.1).length

/-- **Definedness in the full model.** `P` elaborates, and for every choice of block oracles and
admissible havoc that gives a legal execution, no block is undefined (each completes or diverges)
and the execution is race-free. -/
def DefinedF (fm : FloatModel) (P : Op) (L : Launch) : Prop :=
  ∃ K, elabKernel P = some K ∧ ∀ (os : Nat → BlockOracle) (H : Nat → List Event),
    HavocOk (fun k => blockRun fm K L k (os k)) H →
    MM.Legal (execOf L (fun k => blockRun fm K L k (os k)) H) L.init →
      (∀ k < L.grid, ¬ BlockUB (blockRun fm K L k (os k))) ∧
      ¬ MM.RacyExec (execOf L (fun k => blockRun fm K L k (os k)) H) L.init

/-- The final value of address `a`: the value of a coherence-maximal write to it, or the initial
value when nothing writes it. -/
def FinalVal {ι : Type} (G : MM.Exe ι) (X : MM.Witness ι) (init : Nat → Nat) (a v : Nat) : Prop :=
  (∃ w, MM.IsW G w ∧ (G.ev w).addr = a ∧ (∀ w', ¬ X.co w w') ∧ (G.ev w).val = v) ∨
    ((∀ w, MM.IsW G w → (G.ev w).addr ≠ a) ∧ v = init a)

/-- Observations: final memories of legal executions in which every block completes. -/
def ObsF (fm : FloatModel) (P : Op) (L : Launch) (f : Nat → Nat) : Prop :=
  ∃ K, elabKernel P = some K ∧ ∃ (os : Nat → BlockOracle) (X : MM.Witness (Nat × Nat)),
    (∀ k < L.grid, BlockOk (blockRun fm K L k (os k))) ∧
    MM.Consistent (execOf L (fun k => blockRun fm K L k (os k)) fun _ => []) X L.init ∧
    ∀ a, FinalVal (execOf L (fun k => blockRun fm K L k (os k)) fun _ => []) X L.init a (f a)

/-- Refinement in the full model. -/
def RefinesF (fm : FloatModel) (P Q : Op) (C : Launch → Prop) : Prop :=
  ∀ L, C L → DefinedF fm P L → DefinedF fm Q L ∧ ∀ f, ObsF fm Q L f → ObsF fm P L f

end TIV.Sem

namespace TIV.Meta

open TIV TIV.Sem TIV.Check

/-- The checker in lockstep for one tile block, with any block oracle. -/
theorem block_lockstep (P Q : Op) (h : check P Q = true) (fm : FloatModel) (L : Launch) {KP KQ : Kernel}
    (hP : elabKernel P = some KP) (hQ : elabKernel Q = some KQ) (k : Nat) (b : BlockOracle) :
    PrefRel (blockRun fm KP L k b) (blockRun fm KQ L k b) := by
  unfold check at h
  simp only [hP, hQ, checkKernels, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hp, hc⟩ := h
  have hpv : paramVals KQ L = paramVals KP L := by simp [paramVals, hp]
  unfold blockRun blockTree
  rw [hpv]
  refine prefRel_bind_same b.toOracle fun _ s1 _ => ?_
  have hinv := initial_inv fm { blk := k, grid := L.grid } KP.params (tP := KP.body) (tQ := KQ.body)
    KP.params.length (paramVals KP L) (paramVals_length KP L) (paramVals_fit KP L) (Nat.le_refl _)
  rw [← hp] at hc
  exact cmp_soundT b.toOracle fm _ KP.params (splitT _ fm _ KP.params) false (by simp) _ _ _ _ _ _ hc _ _ _ hinv s1

section
variable (fm : FloatModel)

theorem blockOk_ends {r : Except Fail (SCtrl × List Val) × HS} (h : BlockOk r) : Ends r := by
  obtain ⟨c, vs, hr, -⟩ := h; exact Or.inl ⟨_, hr⟩

theorem notUB_ends {r : Except Fail (SCtrl × List Val) × HS} (h : ¬ BlockUB r) : Ends r := by
  by_cases hb : BlockOk r
  · exact blockOk_ends hb
  · by_cases hd : Diverges r
    · exact Or.inr hd
    · exact absurd ⟨hb, hd⟩ h

/-- From admissible havoc for `Q`, havoc for `P` under which `P`'s execution is `Q`'s. -/
theorem havoc_transfer (L : Launch) (rP rQ : Nat → Except Fail (SCtrl × List Val) × HS)
    (lock : ∀ k, PrefRel (rP k) (rQ k)) (HQ : Nat → List Event) (hHQ : HavocOk rQ HQ) :
    ∃ HP, HavocOk rP HP ∧ execOf L rP HP = execOf L rQ HQ := by
  classical
  let HP : Nat → List Event := fun k =>
    if h : Ends (rP k) then HQ k else Classical.choose ((lock k).2 h) ++ HQ k
  have hspec : ∀ k (h : ¬ Ends (rP k)), (rQ k).2.trace.toList = (rP k).2.trace.toList ++ Classical.choose ((lock k).2 h) ∧
      (rP k).2.next ≤ (rQ k).2.next ∧ ∀ e ∈ Classical.choose ((lock k).2 h), (rP k).2.next ≤ e.inst :=
    fun k h => Classical.choose_spec ((lock k).2 h)
  have htr : ∀ k, (rP k).2.trace.toList ++ HP k = (rQ k).2.trace.toList ++ HQ k := by
    intro k
    by_cases h : Ends (rP k)
    · simp only [HP, dif_pos h]; rw [(lock k).1 h]
    · simp only [HP, dif_neg h]
      have hs := (hspec k h).1
      generalize Classical.choose ((lock k).2 h) = q at hs ⊢
      rw [hs, List.append_assoc]
  refine ⟨HP, fun k => ⟨fun hnu => ?_, fun e he => ?_⟩, ?_⟩
  · have h := notUB_ends hnu
    have e := (lock k).1 h
    simp only [HP, dif_pos h]
    exact (hHQ k).1 (by rw [e]; exact hnu)
  · by_cases h : Ends (rP k)
    · simp only [HP, dif_pos h] at he
      have e' := (lock k).1 h
      have := (hHQ k).2 e he
      rw [e'] at this; exact this
    · simp only [HP, dif_neg h] at he
      rcases List.mem_append.mp he with he | he
      · exact (hspec k h).2.2 e he
      · have := (hHQ k).2 e he
        have := (hspec k h).2.1
        omega
  · simp only [execOf, htr]

/-- **Refinement in the full model.** If `check P Q`, then `Q` refines `P` under the full memory
model, for every float model and contract. -/
theorem check_refinesF (P Q : Op) (h : check P Q = true) (C : Launch → Prop) : RefinesF fm P Q C := by
  intro L _ hD
  obtain ⟨KP, hP, hDP⟩ := hD
  obtain ⟨KQ, hQ⟩ : ∃ KQ, elabKernel Q = some KQ := by
    unfold check at h; rw [hP] at h
    cases hq : elabKernel Q with
    | none => rw [hq] at h; cases h
    | some KQ => exact ⟨KQ, rfl⟩
  have lock : ∀ os : Nat → BlockOracle, ∀ k, PrefRel (blockRun fm KP L k (os k)) (blockRun fm KQ L k (os k)) :=
    fun os k => block_lockstep P Q h fm L hP hQ k (os k)
  refine ⟨⟨KQ, hQ, fun os HQ hHQ hlegal => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨HP, hHP, heq⟩ := havoc_transfer L _ _ (lock os) HQ hHQ
    have hP' := hDP os HP hHP (by rw [heq]; exact hlegal)
    refine ⟨fun k hk => ?_, by rw [← heq]; exact hP'.2⟩
    have hnu := hP'.1 k hk
    rw [(lock os k).1 (notUB_ends hnu)]
    exact hnu
  · obtain ⟨KQ', hQ', os, X, hok, hcons, hfin⟩ := hf
    rw [hQ] at hQ'; cases hQ'
    have hHQ : HavocOk (fun k => blockRun fm KQ L k (os k)) (fun _ => []) := fun k => ⟨fun _ => rfl, by simp⟩
    obtain ⟨HP, hHP, heq⟩ := havoc_transfer L _ _ (lock os) _ hHQ
    have hP' := hDP os HP hHP (by rw [heq]; exact ⟨X, hcons⟩)
    have hruns : ∀ k, k < L.grid → blockRun fm KP L k (os k) = blockRun fm KQ L k (os k) := by
      intro k hk
      exact ((lock os k).1 (notUB_ends (hP'.1 k hk))).symm
    have hokP : ∀ k < L.grid, BlockOk (blockRun fm KP L k (os k)) := by
      intro k hk; rw [hruns k hk]; exact hok k hk
    have hex : execOf L (fun k => blockRun fm KP L k (os k)) (fun _ => []) =
        execOf L (fun k => blockRun fm KQ L k (os k)) (fun _ => []) := by
      simp only [execOf]
      congr 1
      · funext ki
        by_cases hk : ki.1 < L.grid
        · simp only [hk, ite_true, hruns ki.1 hk]
        · simp only [hk, ite_false]
      · funext ki
        apply propext
        constructor
        · rintro ⟨hk, hi⟩; exact ⟨hk, by rw [← hruns ki.1 hk]; exact hi⟩
        · rintro ⟨hk, hi⟩; exact ⟨hk, by rw [hruns ki.1 hk]; exact hi⟩
    refine ⟨KP, hP, os, X, hokP, by rw [hex]; exact hcons, fun a => by rw [hex]; exact hfin a⟩

end

end TIV.Meta
