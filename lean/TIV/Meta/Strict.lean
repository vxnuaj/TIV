/-
Strict undefined behavior for flag-free kernels (pre-paper review, 6 Dec 2026).

NVIDIA's answer on cuda-tile#30 makes a flagged integer overflow immediate undefined behavior, which
is the float model with `strictUB := true`. `execModel` keeps the default `strictUB := false`, so the
non-vacuity witness of a certificate is a run under the deferred reading. `strictUB` is read only by
the flagged integer operations (`addi` .. `xori`, `trunci`, `shli`, `negi`); in a kernel where none of them carries an
overflow flag the strict and deferred runs are the same run (`run_strict`), so every `Defined` and
`Observations` fact transfers (`defined_strict_iff`, `verifiedS_of_verified`).
-/
import TIV.Meta.CheckSound
import TIV.Meta.Verified
import TIV.Meta.Safe
import TIV.Meta.Full

namespace TIV.Meta

open TIV TIV.Sem

/-- Pure operations whose meaning does not read `strictUB`: every operation except the nine flagged
integer operations, which `strictFree` admits without a flag. -/
def strictOkNames : List String := ["addf", "assume", "broadcast", "cat", "cmpi", "constant", "divf", "divi", "exp", "exp2", "exti", "extract", "fma", "fpowi", "ftof", "get_index_space_shape", "iota", "itof", "join_tokens", "log", "make_partition_view", "make_tensor_view", "make_token", "maxf", "maxi", "mini", "mmaf", "mulf", "negf", "offset", "permute", "remi", "reshape", "rsqrt", "select", "shri", "sqrt", "subf", "tanh",
  "absf", "cmpf", "log2", "minf",
  "ceil", "floor", "tan", "sin", "cos", "sinh", "cosh", "atan2", "fpowf",
  -- every other operation without an overflow flag
  "absi", "assert", "bitcast", "ftoi", "gdc_launch_dependents_tko", "gdc_wait_tko", "get_tensor_shape", "insert", "int_to_ptr", "make_gather_scatter_view", "make_strided_view", "memory_fence_alias_tko", "mmaf_scaled", "mmai", "mulhii", "pack", "print_tko", "ptr_to_int", "ptr_to_ptr", "remf", "unpack"]

/-- An operation whose meaning does not depend on `strictUB`. -/
def strictFree (op : Op) : Bool :=
  strictOkNames.contains op.short ||
    ((Check.arithNames.contains op.short || op.short == "trunci" || op.short == "shli" || op.short == "negi") &&
      (enumV op "overflow").getD "none" == "none")

theorem any_map_poison (arr : Array Lane) (f : Lane → Lane) (hf : ∀ l, (f l).isPoison = l.isPoison) :
    (arr.map f).any (fun a => a.isPoison) = arr.any Lane.isPoison := by
  rw [Array.any_map]; congr 1; funext l; exact hf l

set_option maxHeartbeats 8000000 in
theorem pureStep_strict (fm : FloatModel) (op : Op) (vs : List Val) (h : strictFree op = true) :
    pureStep { fm with strictUB := true } op vs = pureStep fm op vs := by
  unfold strictFree at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [strictOkNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [pureStep, h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨((h1 | h1) | h1) | h1, h2⟩ := h
    · exact arith_indep _ _ op vs h1 h2
    all_goals (simp only [pureStep, h1, h2, asTile, strict_none, Bool.false_eq_true, ↓reduceIte] <;> rfl)

/-- The float model with NVIDIA's official reading of overflow flags (cuda-tile#30). -/
abbrev strictM (fm : FloatModel) : FloatModel := { fm with strictUB := true }

/-- `execModel` under the official (strict) reading. -/
def execModelS : FloatModel := strictM execModel

/-- Every pure operation of an elaborated body is `strictFree`. -/
def strictFreeT : STree → Bool
  | .done _ _ => true
  | .pure s _ _ _ k => strictFree s.toOp && strictFreeT k
  | .mem _ _ _ _ k => strictFreeT k
  | .bid _ _ k => strictFreeT k
  | .mov _ _ k => strictFreeT k
  | .ite _ t e => strictFreeT t && strictFreeT e
  | .loop _ _ _ _ _ _ body _ _ k => strictFreeT body && strictFreeT k
  | .wloop _ _ body _ _ k => strictFreeT body && strictFreeT k
  | .red _ _ _ body _ k => strictFreeT body && strictFreeT k

/-- The kernel's pure operations are all `strictFree` (vacuously when elaboration fails). -/
def strictFreeP (P : Op) : Bool :=
  match elabKernel P with
  | some K => strictFreeT K.body
  | none => true

theorem rmwValue_strict (fm : FloatModel) : rmwValue (strictM fm) = rmwValue fm := rfl

theorem rmwLanes_strict (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (m : Option Tile)
    (pe : ElemTy) (deps : List Nat) : ∀ is acc,
    rmwLanes (strictM fm) a mode p arg m pe deps is acc = rmwLanes fm a mode p arg m pe deps is acc
  | [], _ => by simp only [rmwLanes]
  | i :: is, acc => by
    simp only [rmwLanes, rmwValue_strict, rmwLanes_strict fm a mode p arg m pe deps is]

theorem memStep_strict (fm : FloatModel) (op : Op) (vs : List Val) :
    memStep (strictM fm) op vs = memStep fm op vs := by
  simp only [memStep, rmwStep, redViewStep, rmwLanes_strict]

theorem exec_strict (fm : FloatModel) (cx : Ctx) (t : STree) (h : strictFreeT t = true) (ν : AEnv) :
    exec (strictM fm) cx t ν = exec fm cx t ν := by
  induction t generalizing ν with
  | done c as => simp only [exec]
  | pure s args res n k ih =>
    simp only [strictFreeT, Bool.and_eq_true] at h
    simp only [exec, pureStep_strict fm s.toOp _ h.1, ih h.2]
  | mem s args res n k ih =>
    simp only [strictFreeT] at h
    simp only [exec, memStep_strict, ih h]
  | bid g res k ih =>
    simp only [strictFreeT] at h
    simp only [exec, ih h]
  | mov srcs res k ih =>
    simp only [strictFreeT] at h
    simp only [exec, ih h]
  | ite c t e iht ihe =>
    simp only [strictFreeT, Bool.and_eq_true] at h
    simp only [exec, iht h.1, ihe h.2]
  | loop uns lb ub st init iv body res n k ihb ihk =>
    simp only [strictFreeT, Bool.and_eq_true] at h
    simp only [exec, ihb h.1, ihk h.2]
  | wloop init bargs body res n k ihb ihk =>
    simp only [strictFreeT, Bool.and_eq_true] at h
    simp only [exec, ihb h.1, ihk h.2]
  | red s args bargs body res k ihb ihk =>
    simp only [strictFreeT, Bool.and_eq_true] at h
    simp only [exec, ihb h.1, ihk h.2]

theorem runBlocks_strict (fm : FloatModel) (K : Kernel) (L : Launch) (h : strictFreeT K.body = true) :
    ∀ k, runBlocks (strictM fm) K L k = runBlocks fm K L k
  | 0 => by simp only [runBlocks]
  | k + 1 => by simp only [runBlocks, runBlocks_strict fm K L h k, exec_strict fm _ K.body h]

theorem program_strict (fm : FloatModel) (P : Op) (L : Launch) (h : strictFreeP P = true) :
    program (strictM fm) P L = program fm P L := by
  unfold strictFreeP at h
  unfold program
  cases hK : elabKernel P with
  | none => rfl
  | some K =>
    simp only [hK] at h
    exact runBlocks_strict fm K L h _

/-- **Strict and deferred runs coincide** on a kernel whose integer operations carry no overflow flag. -/
theorem run_strict (fm : FloatModel) (o : Oracle) (P : Op) (L : Launch) (h : strictFreeP P = true) :
    run (strictM fm) o P L = run fm o P L := by
  unfold run; rw [program_strict fm P L h]

theorem defined_strict_iff (fm : FloatModel) (P : Op) (L : Launch) (h : strictFreeP P = true) :
    Defined (strictM fm) P L ↔ Defined fm P L := by
  unfold Defined LegalExecution; simp only [run_strict fm _ P L h]

theorem observations_strict (fm : FloatModel) (P : Op) (L : Launch) (h : strictFreeP P = true) :
    Observations (strictM fm) P L = Observations fm P L := by
  funext m; unfold Observations LegalExecution; simp only [run_strict fm _ P L h]

/-- A certificate under NVIDIA's official reading of overflow flags: refinement for every float
model (which includes every strict one) and a source run that is defined under strict UB. -/
def TIVVerifiedS (P Q : Op) (C : Launch → Prop) : Prop :=
  (∀ fm, Refines fm P Q C) ∧ ∃ L, C L ∧ Defined execModelS P L

/-- **Every certificate of a flag-free source holds under the official reading.** -/
theorem verifiedS_of_verified (P Q : Op) (C : Launch → Prop) (hv : TIVVerified P Q C)
    (h : strictFreeP P = true) : TIVVerifiedS P Q C := by
  obtain ⟨hr, L, hC, hD⟩ := hv
  exact ⟨hr, L, hC, (defined_strict_iff execModel P L h).2 hD⟩

/-- Source safety transfers the same way. -/
theorem safe_strict (P : Op) (C : Launch → Prop) (hs : TIVSafe P C) (h : strictFreeP P = true) :
    ∀ L, C L → Defined execModelS P L :=
  fun L hC => (defined_strict_iff execModel P L h).2 (hs L hC)

/-- Refinement is the same under strict and deferred overflow when neither kernel carries a flag, so a
counterexample found under one reading refutes under the other. -/
theorem refines_strict_iff (fm : FloatModel) (P Q : Op) (C : Launch → Prop) (hP : strictFreeP P = true)
    (hQ : strictFreeP Q = true) : Refines (strictM fm) P Q C ↔ Refines fm P Q C := by
  unfold Refines
  simp only [defined_strict_iff fm P _ hP, defined_strict_iff fm Q _ hQ, observations_strict fm P _ hP,
    observations_strict fm Q _ hQ]

/-! ### The full memory model -/

theorem blockRun_strict (fm : FloatModel) (K : Kernel) (L : Launch) (k : Nat) (b : BlockOracle)
    (h : strictFreeT K.body = true) : blockRun (strictM fm) K L k b = blockRun fm K L k b := by
  unfold blockRun blockTree; rw [exec_strict fm _ K.body h]

/-- Full-model definedness is the same under strict and deferred overflow for flag-free kernels. -/
theorem definedF_strict_iff (fm : FloatModel) (P : Op) (L : Launch) (h : strictFreeP P = true) :
    DefinedF (strictM fm) P L ↔ DefinedF fm P L := by
  unfold DefinedF
  constructor
  · rintro ⟨K, hK, H⟩
    have hb : strictFreeT K.body = true := by simpa [strictFreeP, hK] using h
    exact ⟨K, hK, by simpa only [blockRun_strict fm K L _ _ hb] using H⟩
  · rintro ⟨K, hK, H⟩
    have hb : strictFreeT K.body = true := by simpa [strictFreeP, hK] using h
    exact ⟨K, hK, by simpa only [blockRun_strict fm K L _ _ hb] using H⟩

end TIV.Meta
