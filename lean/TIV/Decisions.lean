/-
Machine-readable list of the modeling decisions of spec §5.4 and §5.5 (MD-1 to MD-31), each with the Lean
declarations that implement it. `lake -d lean exe axioms` checks that every named declaration exists, and
`tiv decisions` prints the list as JSON for reports (spec §6.2).
-/
import TIV.Sem.Exec
import TIV.Fragment
import TIV.Meta.Program
import TIV.Sem.MemModel
import TIV.Meta.Full
import TIV.Meta.Choices

namespace TIV.Decisions

structure Decision where
  id : String
  summary : String
  implementedBy : List Lean.Name

def all : List Decision := [
  ⟨"MD-1", "restricted program order uses dynamic program order within a tile block", [``Sem.rpo, ``Sem.Event.inst, ``Sem.HS.event, ``Meta.hb_inst_lt]⟩,
  ⟨"MD-2", "Pure ops with overflow flags give per-lane poison; poison is UB only at non-pure uses; under strictUB (NVIDIA's reading, cuda-tile#30) a flagged addi, subi, muli, andi, ori, xori, trunci, shli or negi is immediate UB when any one lane violates its flag, whatever the other lanes hold", [``Sem.intBin, ``Sem.noPoison, ``Sem.flagViol, ``Sem.pureStep]⟩,
  ⟨"MD-3", "masked-out lanes without padding and partial view tiles without padding are unspecified values chosen by the oracle, any natural number; the checker's refinement holds relative to every set of such choices, the physically possible ones included", [``Sem.Oracle.unspec, ``Sem.Eff.unspec, ``Sem.unspecValue, ``Meta.check_refines_on]⟩,
  ⟨"MD-4", "shift amounts at or above the bit width give poison (NVIDIA leaves them undefined; v13.5.0 has no shift folders)", [``Sem.pureStep]⟩,
  ⟨"MD-5", "a non-positive for step or an induction-variable wrap is immediate UB", [``Sem.loopIter, ``Sem.forBounds]⟩,
  ⟨"MD-6", "offset overflow is deferred UB (poison)", [``Sem.pureStep]⟩,
  ⟨"MD-7", "i1 memory is one byte per element; pointer and view loads map nonzero bytes to 1", [``TIV.ElemTy.size, ``Sem.memStep, ``Sem.i1Read]⟩,
  ⟨"MD-8", "memory and observations are element-level", [``Sem.obsMem, ``Sem.Outcome.memory]⟩,
  ⟨"MD-9", "contract allocations are physically distinct (memory_fence_alias_tko: MD-25)", [``Sem.layout]⟩,
  ⟨"MD-10", "a memory op without an input token is unordered with every other memory op", [``Sem.tokenDeps, ``Sem.waitsFor]⟩,
  ⟨"MD-11", "a false assume predicate is immediate UB", [``Sem.checkAssume]⟩,
  ⟨"MD-12", "a shape query whose dimension does not fit the (unsigned) result type is immediate UB, as NVIDIA specifies", [``Sem.tensorShapeStep, ``Sem.indexShapeStep]⟩,
  ⟨"MD-13", "token-typed entry parameters are UNSUPPORTED", [``TIV.Fragment.moduleShape]⟩,
  ⟨"MD-14", "unsigned for loops interpret bounds, termination and the induction variable as unsigned", [``Sem.forBounds]⟩,
  ⟨"MD-15", "float and MMA ops are uninterpreted functions of name, type and operand bits; an undefined value that NVIDIA specifies for a float conversion (such as a negative source to f8E8M0FNU) is likewise a deterministic function of the operand bits, the same at every occurrence; an ftoi of NaN, infinity or an out-of-range value is immediate UB (NVIDIA: using its result is UB; failing at the conversion is sound for every reading of use)", [``Sem.FloatModel, ``Sem.pureStep]⟩,
  ⟨"MD-16", "reduce folds its elements one at a time, each exactly once, in an oracle-chosen order (a permutation); every evaluation tree of an associative and commutative combiner (the integer ones) equals such a fold, while a float tree whose rounded result no fold gives is not modeled", [``Sem.Oracle.reduceOrder, ``Sem.Oracle.orderOf, ``Sem.Eff.order]⟩,
  ⟨"MD-17", "weak race-free memory model: reads return the happens-before-latest write; any race is UB, including two lanes of one store writing the same address (a scatter with repeated indices), where NVIDIA also speaks of undefined values in the repeated row; the race reading is the stricter one", [``Sem.ConsistentRF, ``Sem.RaceFree, ``Sem.expectedRead, ``Sem.Defined, ``Sem.LegalExecution, ``Sem.Observations,
    ``Meta.determinism, ``Meta.defined_iff_canonical, ``Meta.hbOracle_legal_run]⟩,
  ⟨"MD-18", "UNSUPPORTED executions count as undefined; a non-tile at a tile position (ill-typed only) reads as a default tile", [``Sem.Defined, ``Sem.asTile]⟩,
  -- (spec §5.5).
  ⟨"MD-19", "scope inclusion: tl_blk includes only the executing tile block; device and sys include every tile block of the launch", [``Sem.Scope.incl, ``Sem.MM.MoStrong]⟩,
  ⟨"MD-20", "moral strength and coherence order read as exactly-when: co must order every morally strong or hb-related pair of overlapping writes", [``Sem.MM.MoStrong, ``Sem.MM.CoTotalStrong]⟩,
  ⟨"MD-21", "atomicity: no morally strong write lies in co between the write an atomic reads and the atomic's own write; initial values are co-first", [``Sem.MM.Atomicity, ``Sem.MM.Fr]⟩,
  ⟨"MD-22", "an active atomic lane is a read and a write sharing an RMW identifier; a failed CAS writes back the value it read; masked lanes produce no events; an atomic with more than one active lane is UNSUPPORTED", [``Sem.casStep, ``Sem.rmwStep, ``Sem.MM.Rmw]⟩,
  ⟨"MD-23", "no-thin-air strengthened to acyclicity of program order, reads-from and RMW order", [``Sem.MM.NoThinAir]⟩,
  ⟨"MD-24", "tile blocks run independently; a block reaching UB stops and may then emit havoc of instances it never allocated", [``Sem.blockRun, ``Sem.HavocOk, ``Sem.execOf, ``Sem.DefinedF, ``Meta.check_refinesF]⟩,
  ⟨"MD-25", "the alias fence and the gdc ops are token operations with no memory events", [``Sem.pureStep]⟩,
  ⟨"MD-26", "a loop exceeding the iteration bound diverges; divergence is neither UB nor an observation", [``Sem.Fail.diverge, ``Sem.loopWhile, ``Sem.Diverges, ``Meta.Ends]⟩,
  ⟨"MD-27", "pack/unpack use little-endian byte order; assert's host signal and print_tko's output are outside the observation; their operands are non-pure uses", [``Sem.pureStep]⟩,
  ⟨"MD-28", "a module global is a launch allocation with its initializer as fixed contents, read-only when constant, bound to a pointer parameter after the entry's; a splat fills the declared shape, and the launch starts from the initializer (a fresh module state); the checker requires P and Q to declare the same globals, attribute for attribute", [``Sem.globalDefs, ``Sem.globalAttrs, ``Sem.elabKernel]⟩,
  ⟨"MD-29", "a top-level alloca of the entry is a writable launch allocation of grid times the aligned slice size with arbitrary contents, bound to a pointer parameter after the globals; tile block b gets the slice at b times the slice size; the checker requires P and Q to declare the same allocas, attribute for attribute, and an alloca inside a region is unsupported", [``Sem.allocaDefs, ``Sem.allocaAttrs, ``Sem.elabKernel]⟩,
  ⟨"MD-30", "multicast storage is R >= 2 consecutive replica allocations of equal shape; a multicast pointer points at replica 0 with hidden arguments R and the replica stride; each multimem op is one store, atomic reduction or load per replica in replica order (load-reduce combines elementwise in that order); the launch runs on one device and no other device accesses the storage during it", [``Sem.elabOps, ``Sem.mmCombine, ``Sem.isMcTy]⟩,
  ⟨"MD-31", "Triton TTIR (reference lowering, scripts/ttir_ref.py): program order between memory operations on the same pointer value, others unordered with race freedom proved per certificate; float / is approximate division (rounding full); a single-use mulf feeding an addf is an fma; tt.reduce uses the operation identity; tt.divisibility hints are assume div_by", []⟩
]

end TIV.Decisions
