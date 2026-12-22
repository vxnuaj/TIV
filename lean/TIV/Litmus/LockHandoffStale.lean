/- Litmus verdict `lockHandoffStale`, Tier K; in its own file to stay under the 8 GB check cap. -/
import TIV.Litmus.MMDefs

namespace TIV.Litmus.MM

open TIV.Sem TIV.Sem.MM

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000000

theorem lockHandoffStale_verdict : legalB (lockHandoff 0) init0 = false ∧ racyB (lockHandoff 0) init0 = false := by decide_cbv

end TIV.Litmus.MM
