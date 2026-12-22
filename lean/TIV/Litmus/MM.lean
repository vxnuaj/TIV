/- Litmus verdicts for the full memory model, Tier K. Executions in `MMDefs`. -/
import TIV.Litmus.MMDefs

namespace TIV.Litmus.MM

open TIV.Sem TIV.Sem.MM

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000000

theorem mpWeak_verdict : legalB mpWeak init0 = true ∧ racyB mpWeak init0 = true := by decide_cbv

theorem mpRelAcqStale_verdict : legalB mpRelAcqStale init0 = false ∧ racyB mpRelAcqStale init0 = false := by decide_cbv

theorem mpRelAcqFresh_verdict : legalB mpRelAcqFresh init0 = true ∧ racyB mpRelAcqFresh init0 = false := by decide_cbv

theorem mpRelaxed_verdict : legalB mpRelaxed init0 = true ∧ racyB mpRelaxed init0 = true := by decide_cbv

theorem sbRelaxed_verdict : legalB sbRelaxed init0 = true ∧ racyB sbRelaxed init0 = false := by decide_cbv

theorem lbRelaxed_verdict : legalB lbRelaxed init0 = false ∧ racyB lbRelaxed init0 = false := by decide_cbv

theorem corrRelaxed_verdict : legalB corrRelaxed init0 = true ∧ racyB corrRelaxed init0 = false := by decide_cbv

theorem corrSameBlock_verdict : legalB corrSameBlock init0 = false ∧ racyB corrSameBlock init0 = false := by decide_cbv

theorem casBothWin_verdict : legalB casBothWin init0 = false ∧ racyB casBothWin init0 = false := by decide_cbv

theorem incLost_verdict : legalB incLost init0 = false ∧ racyB incLost init0 = false := by decide_cbv

theorem incOk_verdict : legalB incOk init0 = true ∧ racyB incOk init0 = false := by decide_cbv

theorem lockSkipped_verdict : legalB lockSkipped init0 = true ∧ racyB lockSkipped init0 = true := by decide_cbv

theorem sbTlBlk_verdict : legalB sbTlBlk init0 = true ∧ racyB sbTlBlk init0 = true := by decide_cbv

end TIV.Litmus.MM
