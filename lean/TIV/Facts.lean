/-
Small kernel-checked facts about the import layer. They exist so the axiom audit (`lake -d lean exe axioms`)
always has theorems to check; the meta-theorems live alongside.
-/
import TIV.Fragment
import TIV.Contract
import TIV.Sem.Exec

namespace TIV.Facts

theorem pow2_tile_dims : Fragment.isPow2 64 = true ∧ Fragment.isPow2 6 = false := by decide

theorem elem_sizes : Contract.elemSize (.int 32) = 4 ∧ Contract.elemSize (.int 1) = 1 ∧
    Contract.elemSize (.float "bf16") = 2 := by decide

theorem signed_view : Contract.toSigned 32 0xFFFFFFFF = -1 ∧ Contract.toSigned 32 5 = 5 := by decide

end TIV.Facts

/-! ### Semantics facts, checked by the kernel -/

namespace TIV.Facts

open TIV.Sem in
/-- MD-2: a flagged overflow yields poison, an unflagged one wraps. -/
theorem addi_overflow_semantics :
    intBin "addi" "no_signed_wrap" 32 0x7FFFFFFF 1 = .poison ∧
    intBin "addi" "none" 32 0x7FFFFFFF 1 = .v 0x80000000 ∧
    intBin "addi" "no_unsigned_wrap" 32 0xFFFFFFFF 1 = .poison ∧
    intBin "addi" "none" 32 0xFFFFFFFF 1 = .v 0 := by decide

open TIV.Sem in
/-- divi rounding modes on -7 / 2 (NVIDIA §9.8.5). -/
theorem divi_rounding :
    divRound "zero" (-7) 2 = -3 ∧ divRound "negative_inf" (-7) 2 = -4 ∧
    divRound "positive_inf" (-7) 2 = -3 ∧ divRound "positive_inf" 7 2 = 4 := by decide

open TIV.Sem in
/-- Restricted program order needs a token dependency (MD-1, MD-10). -/
theorem rpo_needs_token :
    let a : Event := { blk := 0, inst := 1, kind := .write, addr := 8, val := 1, deps := [] }
    let b : Event := { blk := 0, inst := 2, kind := .read, addr := 8, val := 1, deps := [1] }
    let c : Event := { blk := 0, inst := 2, kind := .read, addr := 8, val := 1, deps := [] }
    hb a b = true ∧ hb a c = false ∧ conflict a c = true := by decide

end TIV.Facts
