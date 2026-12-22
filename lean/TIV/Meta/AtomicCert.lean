/-
Full-model certificates for kernels with atomics. v1 definedness (`Meta.definedC`) does not
hold for a kernel with an atomic, so the v1 certificate route has no non-vacuity witness for it. This
route proves, for every launch state the contract admits:
  * refinement in the full memory model for every float model (`Meta.check_refinesF`);
  * non-vacuity: some admitted launch is `DefinedF` (`LockSafe.lock_safe`, which needs no fixed
    allocation contents, so the zero launch qualifies) and has a legal execution in which every block
    completes (`NV.nonvacB`).
-/
import TIV.Meta.LockSafe
import TIV.Meta.NonVacuous

namespace TIV.Meta.AC

open TIV TIV.Sem TIV.Meta

theorem verified_lock_nv (c : Contract.Contract) (P Q : Op) (E : ElemTy) (hc : Check.check P Q = true)
    (hl : LockSafe.lockSafeB c P E = true) (hn : NV.nonvacB c P = true) :
    NV.TIVVerifiedFN P Q (fun L => c.admitsLaunch L = true) := by
  refine ⟨fun fm => check_refinesF fm P Q hc _, ?_⟩
  have hi : c.allocs.all (·.init.isNone) = true := by
    have hl' := hl
    unfold LockSafe.lockSafeB at hl'
    split at hl'
    · cases hl'
    · simp only [Bool.and_eq_true] at hl'
      exact hl'.1.2
  unfold NV.nonvacB at hn
  split at hn
  · cases hn
  · rename_i K hK
    obtain ⟨args, _, ha⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true] at ha
    exact ⟨zeroLaunch c args, ha.1,
      LockSafe.lock_safe c P E hl _ ha.1 (fun a _ => LockSafe.zeroLaunch_init c hi args a),
      K, hK, NV.seqB_sound execModel K _ ha.2⟩

end TIV.Meta.AC
