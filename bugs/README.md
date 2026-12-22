# Bugs found in NVIDIA's tools

Six bugs, all reported to NVIDIA. Each has a reproducer in this folder. Status as of 22 December 2026.

| # | Bug | Tool | Report | Status | Reproducer |
|---|---|---|---|---|---|
| 1 | Loop splitting computes its split point with wrapping arithmetic, so near the top of the integer range the optimized loop does the wrong work (stores 4006 instead of 6 on an NVIDIA L4) | `cuda-tile-optimize` | [cuda-tile#28](https://github.com/NVIDIA/cuda-tile/issues/28) | Fixed internally, not yet released | `loop_split_wraparound.mlir` |
| 2 | Loop splitting treats a loop-carried value as loop-invariant, and the optimizer crashes | `cuda-tile-optimize` | [cuda-tile#29](https://github.com/NVIDIA/cuda-tile/issues/29) | Fixed internally, not yet released | `loop_split_crash.mlir` |
| 3 | LICM hoists arithmetic with an overflow flag out of a loop that may not run, which can introduce undefined behavior | `cuda-tile-optimize` | [cuda-tile#30](https://github.com/NVIDIA/cuda-tile/issues/30) | Confirmed | `licm_flagged_overflow.mlir` |
| 4 | cuTile Python asserts that a stride of 1 is divisible by 4 (or 8, or 2), which makes the kernel undefined as specified | cuTile Python | [cutile-python#156](https://github.com/NVIDIA/cutile-python/issues/156) | Fixed by [PR #157](https://github.com/NVIDIA/cutile-python/pull/157), released in cuTile Python 1.9.0 | `cutile_false_divisibility.py` |
| 5 | `load_ptr_tko` with a padding value and no mask prints in a form the parser cannot read back | `cuda-tile-opt` | [cuda-tile#34](https://github.com/NVIDIA/cuda-tile/issues/34) | Fixed internally, not yet released | `print_parse_padding_without_mask.mlir` |
| 6 | cuTile Python's own loop-splitting pass has bug 1: it splits `if i > c` at `c + 1`, which wraps when `c` is the largest index value | cuTile Python | [cutile-python#127](https://github.com/NVIDIA/cutile-python/issues/127) | Fixed by our patch ([PR #128](https://github.com/NVIDIA/cutile-python/pull/128), merged as commit ffae493), released in cuTile Python 1.9.0 | `cutile_loop_split.py` |

## Seeing each bug

1 and 3 come with Lean proofs that the optimized kernel is not a correct translation of its input, on a concrete launch:

```bash
lake -d lean build
lake -d lean env lean proofs/certs/refute_family1_signed_max_dynamic.lean   # bug 1
lake -d lean env lean proofs/certs/refute_licm_nsw_speculated_O2.lean       # bug 3 (-O2; proofs/certs/refute_licm_nsw_speculated_O3.lean for -O3)
```

Bug 1 on a GPU: compile the input and NVIDIA's `-O3` output (`experiments/out/loopsplit/family1_signed_max_dynamic.O{0,3}.mlir`) with `tileiras` and launch both with lb=0, ub=4, c=2147483647. The input stores 6 and the optimized kernel stores 4006.

Bug 2: `cuda-tile-optimize --opt-level=3 loop_split_crash.mlir` exits with a segmentation fault (cuda-tile v13.5.0).

Bug 4: run `python cutile_false_divisibility.py` with cuTile Python 1.8.1 and `CUDA_TILE_DUMP_TILEIR=<dir>`, and look for `assume div_by<4>, %cst_1_i32` in the dumped kernel.

Bug 5: `cuda-tile-opt print_parse_padding_without_mask.mlir` prints the custom form, and passing that output back to `cuda-tile-opt` fails to parse.

Bug 6: run `python cutile_loop_split.py` on a GPU with cuTile Python 1.8.1. With `c = 2147483647` the `i > c` kernel stores 4006 where the loop computes 6, and the `i <= c` kernel stores 6 where it computes 4006 (NVIDIA L4); with `c = 1` both agree.
