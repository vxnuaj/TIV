# Semantics and verification

TIV gives NVIDIA CUDA Tile IR 13.5 a formal semantics in Lean 4 and checks the output of NVIDIA's optimizer, `cuda-tile-optimize` v13.5.0, against it. This document describes what a result states, what the semantics covers, how a result is checked, and the readings TIV takes where NVIDIA's specification leaves a point open. The sources are NVIDIA's Tile IR 13.5 documentation (docs.nvidia.com/cuda/tile-ir/13.5) and `include/cuda_tile/Dialect/CudaTile/IR/Ops.td` at cuda-tile v13.5.0.

## What a result states

TIV takes a source kernel `P`, an optimized kernel `Q`, and a launch contract `C` that describes the launches to consider (grid size, allocations, argument ranges). It reports one of five statuses.

| Status | Meaning |
|---|---|
| `VERIFIED` | A Lean certificate proves `TIVVerified P Q C` (below). |
| `COUNTEREXAMPLE` | A Lean certificate proves that on one concrete launch admitted by `C`, where `P` is defined, `Q` either produces a final memory that `P` cannot (`OBS`) or has undefined behavior (`UB`). |
| `UNKNOWN` | The input is supported, but the checker could not prove or refute the claim. |
| `UNSUPPORTED` | The input uses something outside the formalized language (see "What is not modeled"). |
| `INVALID_INPUT` | Parsing, the import round trip, type checking or contract validation failed, or the contract admits no launch on which `P` is defined. |

`TIVVerified P Q C` (`lean/TIV/Meta/Verified.lean`) has two parts.

- **Refinement.** For every float model and every launch admitted by `C` on which `P` is defined, `Q` is defined, and every final memory `Q` can produce is one `P` can produce. Where `P` has undefined behavior, `Q` is unconstrained, which is the freedom NVIDIA's specification gives the optimizer.
- **Non-vacuity.** There is a launch admitted by `C` on which `P` is defined. Without it, a contract that rules out every defined launch would make any `Q` verify.

Two further properties are reported when they are proved.

- **`source_safe`**: `P` is defined on every launch `C` admits (`TIVSafe`, `lean/TIV/Meta/Safe.lean`).
- **Strict overflow reading**: the result also holds when a violated overflow flag is immediate undefined behavior, which is NVIDIA's reading (`TIVVerifiedS`, `lean/TIV/Meta/Strict.lean`; see MD-2).

A result is a statement about TIV's semantics. It applies to the hardware to the extent that the semantics matches NVIDIA's specification on the kernel's executions; `docs/fidelity.md` records how that was checked.

## What is modeled

**Operations.** Every operation of `Ops.td` at v13.5.0, 108 in all: integer and float arithmetic, conversions, comparisons, shape operations, pointers and views (tensor, partition, strided and gather-scatter), loads and stores with masks and padding, tokens, atomics, multicast operations, `mmaf`, `mmai` and `mmaf_scaled`, `reduce` and `scan`, `assume`, `assert`, `print_tko`, structured control flow (`if`, `for`, `loop`), module globals and `alloca`. The two preview operations `func` and `call` (SIMT interoperability, outside `Ops.td`) are not modeled.

**Types.** Integers of 1, 8, 16, 32 and 64 bits; `f16`, `bf16`, `f32`, `f64`, `tf32`; the low-precision floats `f8E4M3FN`, `f8E5M2`, `f8E8M0FNU`, `f8E5M3FNU` and `f4E2M1FN`; pointers; tokens; tiles of any rank with static power-of-two dimensions.

**Launches.** A one-dimensional grid `[n, 1, 1]` with `1 <= n <= 2^24 - 1`, NVIDIA's limit for one grid dimension. Memory is a set of typed, physically disjoint allocations placed at 256-byte boundaries; module globals and `alloca` storage are further allocations of the launch (MD-28, MD-29).

**Execution.** A kernel is elaborated into an effect tree and run by a handler against the memory and an oracle (`lean/TIV/Sem/`). The oracle supplies every choice the specification leaves open: an unspecified value for a masked lane without padding (MD-3), the order of a reduction (MD-16), and the values of reads. An observation is the final contents of every allocation, element by element (MD-8).

**Undefined behavior and poison.** Operations that NVIDIA defines as undefined behavior (an out-of-bounds access, a division by zero, a false `assume`, a data race) stop the execution as undefined. Operations whose result NVIDIA calls undefined, such as an overflowing `offset`, produce poison, which becomes undefined behavior when it reaches a memory address, a stored value, a condition or another non-pure use (MD-2, MD-6).

**Floats.** Float and MMA operations are functions of a float model, a parameter of the semantics (`FloatModel`). Each operation is identified by its name, attributes and types, and no algebraic law is assumed. Every refinement result holds for every float model, so it says which float operations are applied to which inputs, not how accurately they are computed (MD-15).

**Memory models.** Two are formalized.

- The weak model, used by every certificate. Memory operations are ordered within a tile block only through tokens (MD-1, MD-10), reads return the latest write in that order, and any data race is undefined behavior (MD-17). On race-free launches this model is deterministic up to the oracle's choices (`Meta.determinism`).
- The full model of NVIDIA's memory model chapter: orderings, scopes, atomics, coherence, atomicity and causality, with tile blocks that run independently (MD-19 to MD-26, `lean/TIV/Sem/MemModel.lean`). The checker is sound for it as well (`Meta.check_refinesF`), and a weak-model certificate carries over to it when its source passes a transfer check (`Meta.V1.verified_full`).

## How a result is checked

**The checker.** `check P Q` is a Lean function, proved sound once for every program and every float model: `check P Q = true` implies refinement (`Meta.check_refines`, `lean/TIV/Meta/CheckSound.lean`). It walks `P` and `Q` in step. Memory operations, loops and block exits must correspond one to one; pure values are compared as symbolic terms over shared inputs; a branch in `P` splits the walk for both programs. `Q` may evaluate a pure operation early, as loop-invariant code motion does, only if that operation cannot fail. Loop splitting is matched by a dedicated rule that checks the split point for overflow.

**Certificates.** For each pair, TIV writes a Lean file that applies the soundness theorem to the two imported programs and closes `check P Q = true`, and the non-vacuity witness, by evaluation. Lean's kernel then checks the file. A certificate's tier is its axiom list.

- **Tier K**: evaluation by `decide_cbv` in Lean's kernel, with only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Tier N**: evaluation by `native_decide`, which also trusts Lean's compiler.

A counterexample is a Lean theorem as well: the launch is replayed in the semantics, and `Meta.not_refines_of_refutesB` turns the differing outcome into a proof that `Q` does not refine `P`.

**Import.** NVIDIA's optimizer output is printed in MLIR generic form by `cuda-tile-opt`, parsed into a Lean syntax tree, printed back, and required to match the input text up to whitespace and locations. The theorem is therefore about the files given, without trusting the parser.

## Contracts

A contract is a JSON file.

```json
{
  "schema_version": 1,
  "tile_ir_version": "13.5",
  "entry": "kernel",
  "grid": [2, 1, 1],
  "allocations": [
    {"id": "A", "element_type": "i32", "element_count": 256, "alignment_bytes": 16, "writable": false},
    {"id": "B", "element_type": "i32", "element_count": 256, "alignment_bytes": 16, "writable": true}
  ],
  "arguments": [
    {"index": 0, "kind": "pointer", "allocation": "A", "element_offset": 0},
    {"index": 1, "kind": "pointer", "allocation": "B", "element_offset": 0},
    {"index": 2, "kind": "integer", "type": "i32", "signed_min": 0, "signed_max": 255}
  ],
  "relations": [
    {"signedness": "signed", "lhs": {"arg": 2}, "op": "le", "rhs": {"const": 128}}
  ]
}
```

Every entry argument is bound exactly once. A pointer argument names an allocation and an element offset; an integer argument may have an inclusive range; `relations` adds linear constraints between arguments, constants and allocation sizes. Initial memory contents are not fixed: a result holds for all of them. Writing to an allocation with `"writable": false` is undefined behavior. Alignments must be powers of two between the element size and 256. An allocation with `"replicas": R` is multicast storage of `R` copies (MD-30). Everything else a kernel needs to be defined, including in-bounds accesses and race freedom, is proved rather than assumed.

## Modeling decisions

Where NVIDIA's specification is silent or ambiguous, TIV fixes one reading. `tiv decisions` prints the list with the Lean declarations that implement each decision, and the axiom audit checks that those declarations exist.

| ID | Decision |
|---|---|
| MD-1 | Program order within a tile block is the dynamic execution order, so a loop's later iterations come after its earlier ones. NVIDIA confirmed this reading (cuda-tile#30). |
| MD-2 | A violated overflow flag gives poison in that lane, and poison is undefined behavior only where it is used. Under NVIDIA's strict reading (cuda-tile#30), a flagged `addi`, `subi`, `muli`, `andi`, `ori`, `xori`, `trunci`, `shli` or `negi` is immediate undefined behavior when any lane violates its flag. Results are reported under both readings. |
| MD-3 | A masked lane without padding, or a part of a view tile outside the tensor without padding, holds an unspecified value chosen by the oracle. A refinement holds for every choice. |
| MD-4 | A shift by at least the bit width gives poison. |
| MD-5 | A non-positive `for` step, or an induction variable that would wrap before the loop ends, is undefined behavior. |
| MD-6 | An overflowing `offset` gives poison. |
| MD-7 | An `i1` element occupies one byte; loads map any nonzero byte to 1. |
| MD-8 | Memory and observations are per element. |
| MD-9 | Contract allocations are physically distinct. |
| MD-10 | A memory operation without an input token is unordered with every other memory operation. |
| MD-11 | A false `assume` predicate is undefined behavior. |
| MD-12 | A shape query whose result does not fit its (unsigned) type is undefined behavior. |
| MD-13 | Entry parameters of token type are unsupported. |
| MD-14 | An `unsigned` `for` loop reads its bounds, its termination test and its induction variable as unsigned. |
| MD-15 | Float and MMA operations are uninterpreted functions of their name, attributes, types and operand bits. A float-to-integer conversion of NaN, an infinity or an out-of-range value is undefined behavior. |
| MD-16 | A reduction combines its elements one at a time, each exactly once, in an order chosen by the oracle. This covers every evaluation order of an associative and commutative combiner such as integer addition; a float evaluation tree whose rounded result no such order gives is not covered. |
| MD-17 | Reads return the latest write in happens-before order, and any data race is undefined behavior, including two lanes of one store writing the same address. |
| MD-18 | An execution that reaches an unsupported construct counts as undefined, so it can never contribute to a `VERIFIED` result. |
| MD-19 | Scope `tl_blk` includes the executing tile block only; `device` and `sys` include every tile block of the launch. |
| MD-20 | Moral strength and coherence order are read as exact conditions: coherence orders every morally strong or happens-before-related pair of overlapping writes. |
| MD-21 | No morally strong write lies in coherence order between the write an atomic reads and the atomic's own write. |
| MD-22 | An active atomic lane is one read and one write that share an identifier; a failed compare-and-swap writes back the value it read; an atomic with more than one active lane is unsupported. |
| MD-23 | Program order, reads-from and atomic read-write order together are acyclic, which rules out values out of thin air. |
| MD-24 | Tile blocks run independently. A block that reaches undefined behavior stops, and the execution is undefined. |
| MD-25 | `memory_fence_alias_tko` and the `gdc` operations order only through their tokens and have no memory events. |
| MD-26 | A `loop` that runs more than 2^64 iterations diverges; divergence is neither undefined behavior nor an observation. |
| MD-27 | `pack` and `unpack` use little-endian byte order. The host signal of `assert` and the output of `print_tko` are not observed. |
| MD-28 | A module global is an allocation whose contents start as its initializer, read-only when declared constant. `P` and `Q` must declare the same globals. |
| MD-29 | A top-level `alloca` is a writable allocation with one slice per tile block and arbitrary initial contents. `P` and `Q` must declare the same allocas. |
| MD-30 | Multicast storage is `R` consecutive copies of one allocation. Each multicast store, load or reduction acts on every copy in order, and no other device accesses the storage during the launch. |
| MD-31 | For checking NVIDIA's Triton-to-Tile IR lowering, Triton IR keeps program order only between memory operations on the same pointer value, Triton's `/` is approximate division, a single-use `mulf` feeding an `addf` is a fused multiply-add, and divisibility hints are `assume div_by`. |

## Trusted base

A `VERIFIED` result relies on:

- Lean's kernel and the three standard axioms, and for Tier N certificates Lean's compiler;
- the definitions of the semantics in `lean/TIV/Sem/`, including the decisions above;
- the import round trip, which ties the theorem to the given files;
- the contract;
- for the Triton lowering results only, one argued step of MD-31: the order the reference lowering omits cannot change the observations of a race-free run.

The checker is not trusted because it is proved sound. The parser, the contract validator and the scripts are not trusted either: the import round trip and Lean's kernel check their output, so an error in them can only fail to produce a certificate.

## What is not modeled

- The preview operations `func` and `call`.
- Entry parameters of token type, and atomics with more than one active lane.
- Grids with more than one dimension.
- Float reductions evaluated as trees whose rounded result no sequential order gives.
- Anything below Tile IR: `tileiras`, PTX, the driver and the hardware.
