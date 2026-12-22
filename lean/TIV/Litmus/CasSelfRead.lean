/-
An atomic may not read its own write (MD-23 with RMW order).
-/
import TIV.Litmus.MMDefs

namespace TIV.Litmus.MM

open TIV.Sem TIV.Sem.MM

theorem casSelfRead_verdict : legalB casSelfRead init0 = false := by decide_cbv

/-- RMW order pairs only a lane's own read and write (same block, instance and tag). -/
theorem incOkLaneTags_verdict : legalB incOkLaneTags init0 = true ∧ racyB incOkLaneTags init0 = false := by decide_cbv

/-- MD-21 (amended): an atomic's write follows the write its read reads in coherence order. -/
theorem rmwBackwards_inconsistent : consistentB rmwAfterStore rmwBackwards init0 = false := by decide_cbv

theorem rmwAfterStore_legal : legalB rmwAfterStore init0 = true := by decide_cbv

end TIV.Litmus.MM
