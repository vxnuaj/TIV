# Fidelity to NVIDIA's specification

A TIV result is a theorem about TIV's semantics. It says something about NVIDIA's Tile IR only to the extent that the semantics agrees with NVIDIA's specification. This document compares the two definition by definition, lists where they differ and why the differences do not affect the results. The sources are NVIDIA's Tile IR 13.5 documentation (docs.nvidia.com/cuda/tile-ir/13.5: Semantics, Memory Model, Programming Model, Type System, Operations) and `Ops.td` at cuda-tile v13.5.0, read next to `lean/TIV/Sem/` and the checker.

## How a difference is judged

TIV proves that on every launch where `P` is defined, `Q` is defined and every outcome of `Q` is an outcome of `P`. A difference from NVIDIA's text matters according to its direction.

| Kind | Meaning | Effect on results |
|---|---|---|
| Match | TIV defines what NVIDIA defines. | None. |
| Stricter | TIV calls something undefined that NVIDIA defines. | On those launches the theorem says nothing, so it covers less. It stays true. |
| Looser in `P` | TIV defines something NVIDIA leaves undefined, and only `P` reaches it. | None: TIV demands more of `Q` than NVIDIA does. |
| Looser in `Q` | TIV defines something NVIDIA leaves undefined, and the checker lets `Q` execute it where `P` does not. | Would be unsound with respect to NVIDIA's text. The checker allows `Q` to evaluate early only operations that cannot fail, which rules this out. |
| Different value | TIV computes a different result than NVIDIA specifies. | Matters only where the checker relies on that operation's meaning beyond "same operation, same inputs, same output". |
| Decision | NVIDIA's text is silent or ambiguous, and TIV fixes a reading. | Listed in `docs/semantics.md`. |
| Not modeled | NVIDIA allows it, TIV does not model it. | Such inputs are reported `UNSUPPORTED`. |
| Caveat | The definitions agree, but a result needs a qualification. | Stated in the row. |

## Execution model

| Topic | NVIDIA's text | TIV | Verdict |
|---|---|---|---|
| Abstract machine | Module, grid of tile blocks, per-block registers, global memory of scalars | The same components (`Sem/Eff.lean`, `Sem/Exec.lean`); memory as a map of scalar cells | Match |
| Tile rank | Any non-negative rank | Any rank (`Fragment.shapeOk`) | Match |
| Out-of-bounds access | Undefined behavior unless an operation says otherwise | Undefined outside every allocation; masked lanes and padded views do not access memory | Match |
| Pointer alignment | Accesses aligned to the element size | A misaligned access is undefined behavior | Match |
| Allocation typing | An allocation of `ptr<E>` holds contiguous values of type `E` | An access with another element type is undefined behavior | Match |
| Grid | One, two or three dimensions | One dimension, `[n, 1, 1]` | Not modeled |
| Scheduling of tile blocks | Unspecified order with forward progress | Weak model: any order, race-free launches only; full model: interleavings | Match |
| Token order | Token-ordered operations are unordered unless a token chain relates them | The same; program order is the dynamic order (MD-1, confirmed by NVIDIA on cuda-tile#30) | Match |

## Memory model

| Topic | NVIDIA's text | TIV | Verdict |
|---|---|---|---|
| Memory events | Element-wise reads and writes; an atomic is a read and a write; order within one tile operation unspecified | The same; an atomic's read and write share an identifier (MD-22) | Match |
| Data race | Conflicting, not ordered by happens-before, not morally strong: undefined behavior | Weak model: any unordered conflicting pair is undefined; full model: NVIDIA's definition | Match |
| Races inside one tile block | Accesses not ordered by tokens, or a store whose tile overlaps itself | The same | Match |
| Weak accesses | May assume no concurrent access | Never morally strong | Match |
| Coherence, atomicity, causality | NVIDIA's axioms | Formalized in the full model (MD-19 to MD-24) | Stricter. The causality axiom as written constrains single edges, not cycles; TIV forbids cycles (MD-23). |
| Alias fence | Needed when two virtual addresses map to one location | Orders only through its token (MD-25); allocations are physically distinct (MD-9), so no aliasing arises | Decision |

## Integer operations

| Operation | NVIDIA's text | TIV (`Sem/Exec.lean`) | Verdict |
|---|---|---|---|
| `addi`, `subi`, `muli`, `andi`, `ori`, `xori` | Wrap around; a violated overflow flag is undefined behavior | Wrap around; a violated flag gives poison, and immediate undefined behavior under the strict reading | Decision MD-2. Every certificate is also checked under the strict reading, which is NVIDIA's. |
| `divi` | Division by zero and signed `INT_MIN / -1` are undefined; rounding toward zero, negative or positive infinity | The same, with all three rounding modes; a poison divisor is undefined | Match |
| `remi` | Truncated remainder with the sign of the dividend; division by zero is undefined | The same; `INT_MIN % -1` gives 0 | Match |
| `shli`, `shri` | Unsigned shift amount; arithmetic right shift fills with the sign bit; amounts at or above the width are not defined | The same; such an amount gives poison | Decision MD-4. The GPU clamps such shifts, which poison covers. |
| `negi`, `absi`, `mulhii` | Signed negation with an overflow flag; absolute value with unsigned result; high half of the unsigned double-width product | The same | Match |
| `exti`, `trunci`, `cmpi`, `select`, `iota` | As specified | The same | Match |
| `bitcast` and the pointer casts | Same bits, new type | The same | Match |
| `offset` | Displacement in elements; overflow makes the result undefined | Overflow gives poison | Match: an undefined result is an unspecified value, not undefined behavior, so evaluating it early is safe |
| `extract`, `insert` | An out-of-range index is undefined behavior | Poison | Looser in `P`. Safe because the checker never lets `Q` evaluate either operation where `P` does not. |
| `cat`, `reshape`, `permute`, `broadcast` | Re-indexing; reshape is row-major | The same | Match |

## Float operations

The float semantics is a parameter: every result holds for every float model, so IEEE details do not need to match. What matters is whether a float operation can be undefined, and whether a float model can express what the GPU does.

| Topic | NVIDIA's text | TIV | Verdict |
|---|---|---|---|
| Rounding mode, flush to zero, NaN handling, signedness | These attributes change the result | The float model receives each operation with all its attributes (`Sem.floatKey`, `Sem.cmpKey`); unsigned `mmai` and batched `mmaf_scaled` are rejected at import | Match |
| `ftoi` of NaN, an infinity or an out-of-range value | Using the result is undefined behavior; `saturating` clamps | Immediate undefined behavior (MD-15); `saturating` is rejected at import | Stricter, sound for every reading of "using" |
| `reduce`, `scan` | Associative and commutative combiner with an identity; order implementation-defined, deterministic for one kernel on one device | Every sequential order, chosen by the oracle (MD-16) | Match for integer combiners. For floats, a device that evaluates a tree whose rounded result no sequential order gives is not covered. |
| `mmaf` reproducibility | Results are not bit-identical across tile sizes, architectures, compiler versions or `fast_acc` | One function of the operands: equal inputs give equal outputs in `P` and `Q` | Caveat. `P` and `Q` are compiled separately, so a GPU may round them differently. A refinement involving `mmaf` holds up to that reproducibility. |

## Memory operations and views

| Topic | NVIDIA's text | TIV | Verdict |
|---|---|---|---|
| `load_ptr_tko` | Masked lanes take the padding value, else an undefined value; `i1` bytes normalized; aligned pointers | Unspecified value from the oracle (MD-3); `i1` normalized; alignment checked | Match |
| `store_ptr_tko` | Masked lanes are not stored; `i1` stored as a byte | The same | Match |
| Storing poison | NVIDIA has no poison; its sources are flags, shifts, `ftoi`, `extract` and `offset` | Storing poison is undefined behavior | At NVIDIA's level for flags, `ftoi` and `extract`; stricter for oversized shifts and an overflowed `offset` |
| Partition and strided views | Indices outside the index space are undefined; a tile may extend past the tensor, giving padding or unspecified values on load and masked stores; a violated `inbounds` promise is undefined | The same | Match |
| `get_index_space_shape` | Partition view: dimension over tile size, rounded up; strided view: over the traversal stride; gather-scatter view: the tensor's shape | The same | Match |
| `atomic_rmw_tko`, `atomic_cas_tko` | One atomic transaction per lane; masked lanes return an implementation-defined value (`cmp` for compare-and-swap) | The same; masked lanes unspecified (MD-22) | Match |
| `assume` | A false predicate is undefined behavior; `bounded`, `div_by` and `same_elements` as defined | The same | Match |

## Control flow and the rest

| Topic | NVIDIA's text | TIV | Verdict |
|---|---|---|---|
| `for` | Iterations `lb + i * step` below `ub`; step positive; signed unless `unsigned` | The same; a non-positive step or an increment past the type's maximum is undefined (MD-5) | Decision MD-5, stricter |
| `loop`, `if`, `break`, `continue`, `yield`, `return` | As described | The same; a `loop` that runs more than 2^64 iterations diverges (MD-26) | Match |
| `assert`, `print_tko` | A failed assertion signals the host and execution may continue; printing has no memory effect | Neither the signal nor the output is observed (MD-27) | Decision. `Q` may drop a failing assertion or a print, so TIV does not certify that debugging output is preserved. |
| `get_tile_block_id`, `get_num_tile_blocks` | Three dimensions; unused ones are 0 and 1 | The same on one-dimensional grids | Match |

## Not compared in detail

`pack` and `unpack` (MD-27), the `gdc` operations (MD-25), the multicast operations (MD-30), `mmaf_scaled`, `atomic_red_view_tko`, `alloca` (MD-29), module globals (MD-28), `get_tensor_shape` and `make_gather_scatter_view` follow recorded decisions or the operation definitions. All of them except the `gdc` operations and `get_tensor_shape` were run on a GPU at `tileiras -O0` and `-O3`, and the results agree with the semantics (`experiments/memory_model/ops_gpu/`, and `experiments/memory_model/multimem/` for the multicast operations on two B200 GPUs).
