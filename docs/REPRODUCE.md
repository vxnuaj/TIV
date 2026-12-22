# Reproducing TIV's results

Everything below is optional for using TIV; the README's quick start is enough to build it and check the proofs.

## Pinned versions

| Component | Version |
|---|---|
| NVIDIA cuda-tile | tag `v13.5.0`, commit `25732e3308abd43c0aa9007a7b3b012598bbcf15` |
| LLVM/MLIR | `d6a4b2ad0b90fad43565a25f1cbcbac6e6857dde` (from `cmake/IncludeLLVM.cmake` at that tag) |
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`; no Mathlib, no other Lake dependencies) |
| Python packages | `numpy==2.5.5`, `modal==1.6.4` (`scripts/requirements.txt`) |
| Build image | Modal `debian_slim`, Python 3.12, apt `clang lld cmake ninja-build` |
| Local Python | 3.13 (any 3.10+ works for the scripts) |

## Reproduce in one command

```bash
scripts/fetch_data.sh             # the experiment data from Hugging Face, into experiments/
scripts/reproduce.sh              # local, no Modal or GPU
```

This needs `elan` (it installs Lean v4.35.0 from `lean-toolchain`) and Python 3.10 or later. It builds the Lean library, runs the axiom audit (every theorem must be Tier K), the import, semantics and command-line suites, and the Tier K certificates, then recomputes the acceptance table (87 pairs with `source_safe` proved) from the committed results. Lean jobs run one at a time under an 8 GB memory cap.

Every proof result is reproducible locally from the optimizer outputs in the experiment data (`experiments/out/`). The optional flags rerun the parts that need NVIDIA's toolchain or a GPU:

| Flag | What it adds | Needs |
|---|---|---|
| `--certs` | re-checks every committed acceptance certificate (the real-kernel Tier N ones take minutes each) | local only |
| `--nvidia` | rebuilds cuda-tile v13.5.0 and reruns the optimizer, then checks the outputs against `experiments/manifest.json` | Modal (CPU) |
| `--gpu` | reruns the GPU experiments (recorded values, loop-split confirmation) | Modal (NVIDIA L4); costs money; no proof depends on it |

For day-to-day work, `scripts/ci_local.sh` (quick) runs the build, axiom audit, import tests and manifest check. `scripts/ci_local.sh full` adds the Tier K certificates and the semantics and command-line suites. The GitHub Actions workflow is manual only.

## Reproduce step by step

Steps marked **Modal** or **GPU** are optional for checking the proofs: their outputs are in the experiment data.

### 1. Local setup

```bash
python3 -m venv .venv
.venv/bin/pip install -r scripts/requirements.txt
scripts/fetch_data.sh          # experiment data into experiments/
.venv/bin/modal setup          # one-time browser login to your Modal account (Modal steps only)
```

### 2. Loop-split model (no Modal needed)

```bash
python3 -I scripts/loopsplit_sim.py 5
```

This prints one mismatching witness per class (signedness, predicate, step) at 5-bit width, then `mismatch classes: 52`.

### 3. Build NVIDIA's toolchain (Modal, CPU, roughly 1 to 2 hours)

```bash
.venv/bin/modal run --detach scripts/modal/modal_build.py
```

The job:

1. clones cuda-tile at the pinned tag and asserts the commit;
2. shallow-fetches the pinned LLVM commit;
3. builds with clang and lld on 32 cores;
4. runs NVIDIA's lit suite (`check-cuda-tile`);
5. saves the results to the Modal volume `tiv-cuda-tile` under `/v13.5.0/`:
   - `bin/`
   - `check-cuda-tile.log`
   - `PROVENANCE`

Re-running is a no-op once the binaries exist. To inspect the volume:

```bash
.venv/bin/modal volume ls tiv-cuda-tile /v13.5.0
.venv/bin/modal volume get tiv-cuda-tile /v13.5.0/check-cuda-tile.log .
```

### 4. Optimizer runs (Modal, CPU)

```bash
.venv/bin/modal run scripts/modal/modal_optimize.py
```

For every `experiments/**/*.mlir`, this runs `cuda-tile-optimize --opt-level=N` for N = 0 to 3 and `cuda-tile-opt --mlir-print-op-generic`. It writes `experiments/out/<name>.O<N>.mlir`, `.generic.mlir` and `.stderr.txt`, plus `VERSION.txt`.

### 5. Evaluate optimizer outputs (local, no Modal needed)

```bash
python3 -I scripts/mini_eval.py experiments/out/loopsplit/family2_unsigned_dynamic.O0.mlir lb=3 ub=27 c=2   # stored: [48]
python3 -I scripts/mini_eval.py experiments/out/loopsplit/family2_unsigned_dynamic.O3.mlir lb=3 ub=27 c=2   # stored: [1056]
python3 -I scripts/mini_eval.py experiments/out/loopsplit/family1_signed_max_dynamic.O3.mlir lb=0 ub=4 c=2147483647   # stored: [4006]
```

Integer arguments bind to the kernel's non-pointer parameters in order. The names before `=` are labels only.

### 6. Corpus, coverage audit and GPU confirmation (Modal; the last step is GPU)

```bash
python3 -I experiments/optimizer/corpus/gen_corpus.py                # hand-written corpus
.venv/bin/modal run scripts/modal/modal_cutile_corpus.py           # realistic kernels from NVIDIA cuTile samples (L4, minutes)
.venv/bin/modal run scripts/modal/modal_optimize.py                  # optimizer O0..O3 + generic form + round trip (CPU)
python3 -I scripts/coverage.py --json experiments/out/coverage.json
.venv/bin/modal run scripts/modal/modal_gpu_confirm.py             # tileiras + L4 execution of loop-split witnesses
```

### 7. Differential fuzzing (`--gpu` runs are GPU)

```bash
.venv/bin/python -I scripts/tilesem/selftest.py                                  # semantics vs GPU-recorded values
.venv/bin/python -I scripts/fuzz/campaign.py run --name c1 --seeds 0:400 --gpu 120
.venv/bin/python -I scripts/fuzz/campaign.py minimize --name c1 --seed 36          # minimize one failure
.venv/bin/python -I scripts/fuzz/classify.py c1                                   # family classification
.venv/bin/modal run scripts/modal/modal_triage.py --path FILE --passes "canonicalize,cse,cuda-tile-licm,loop-split{split-threshold=1}"
.venv/bin/modal run scripts/modal/modal_triton_bridge.py                               # Triton PTX vs Tile IR backend
```

Campaign outputs (programs, `results.json`, `summary.md`, `min/`) go to `experiments/fuzz/<name>/`.

### 8. Lean import bridge

```bash
lake -d lean build                                   # Lean 4.35.0, no Mathlib
lean/.lake/build/bin/tiv check experiments/out/corpus/licm_views.O3.generic.mlir
lean/.lake/build/bin/tiv check experiments/out/loopsplit/family2_unsigned_dynamic.O0.generic.mlir --contract experiments/optimizer/bad/contract_good.json
python3 -I scripts/test_frontend.py             # corpus, mutation and contract tests
lake -d lean exe axioms                              # every theorem must be Tier K
python3 -I scripts/make_manifest.py --check    # provenance manifest is current
```

`scripts/ci_local.sh` runs the same checks.

### 9. GPU driver probe (GPU)

```bash
.venv/bin/modal run scripts/modal/modal_gpu_probe.py
```

This takes seconds of L4 time. It prints `nvidia-smi` output, so you can check whether the host driver supports CUDA 13.5 before any GPU execution job.

### 10. Formal semantics

```bash
lake -d lean build
echo '{"grid":1,"allocations":[{"elem":"i32","values":[0],"writable":true}],"args":[{"ptr":[0,0]},{"int":3},{"int":27},{"int":2}]}' > /tmp/l.json
lean/.lake/build/bin/tiv run experiments/out/loopsplit/family2_unsigned_dynamic.O3.generic.mlir --launch /tmp/l.json
lean/.lake/build/bin/tiv decisions          # the 31 modeling decisions as JSON
python3 -I experiments/memory_model/litmus/gen_litmus.py  # regenerate the litmus sources
.venv/bin/python -I scripts/semantics_prepare.py  # Modal: generic forms and GPU runs (L4)
.venv/bin/python -I scripts/test_semantics.py    # Lean vs tilesem, litmus, GPU, decisions
```

### 11. Meta-theory

```bash
lake -d lean build                 # builds TIV/Meta/{Trace,Handler,Program}.lean (the proofs)
lake -d lean exe axioms            # every theorem, including Meta.determinism and Meta.congruence, must be Tier K
```

### 12. Checker and certificates

```bash
lake -d lean build
lean/.lake/build/bin/tiv verify experiments/out/corpus/canon_if_merge_tokens.O0.generic.mlir experiments/out/corpus/canon_if_merge_tokens.O3.generic.mlir
lake -d lean env lean proofs/certs/canon_if_merge_tokens_O3.lean        # Tier K certificate (about 20 s)
lake -d lean env lean proofs/certs/refute_family2_unsigned_dynamic.lean  # Lean-checked loop-split counterexample
.venv/bin/python -I scripts/acceptance_certs.py 6              # all pairs; writes proofs/certs/ and experiments/out/acceptance_certs.json
```

### 13. Command-line tool and negative suite

```bash
lake -d lean build
scripts/tiv verify --before experiments/out/corpus/canon_if_merge_tokens.O0.generic.mlir \
  --after experiments/out/corpus/canon_if_merge_tokens.O3.generic.mlir \
  --contract experiments/contracts/if_merge_tokens.json --out report/
scripts/tiv optimize-and-verify --input experiments/out/corpus/canon_if_merge_tokens.O0.mlir \
  --opt-level 1 --contract experiments/contracts/if_merge_tokens.json --out report2/   # needs Modal
.venv/bin/python -I scripts/test_cli.py     # command-line suite: 14 negatives, positives, fail-closed cases
```

`verify` takes generic-form inputs. Each run writes `report/verdict.json`, `report/report.md`, the normalized imports, the elaborated contract and the Lean certificate. With a contract whose integer arguments are bounded, it also writes `source_safe.lean` and reports `source_safe: PROVED`.

### 14. Acceptance set

```bash
.venv/bin/python -I scripts/pin_contract.py experiments/out/corpus/cse_index_math.O0.generic.mlir c.json --widen 3   # contract for a kernel
.venv/bin/python -I scripts/acceptance_batch.py      # verify every selected pair with its contract (hours; resumable)
python3 -I scripts/acceptance_report.py              # acceptance table from experiments/optimizer/evaluation/acceptance/results.jsonl
.venv/bin/python -I scripts/recheck_certs.py acceptance   # re-check the committed certificates
```

GPU differential check (Modal L4, optional):

```bash
.venv/bin/python -I scripts/gpu_diff.py prepare && .venv/bin/python -I scripts/gpu_diff.py gpu
.venv/bin/python -I scripts/gpu_diff.py prepare-rest && .venv/bin/python -I scripts/gpu_diff.py gpu rest
.venv/bin/python -I scripts/gpu_diff.py report && .venv/bin/python -I scripts/gpu_diff.py mask && .venv/bin/python -I scripts/gpu_diff.py report
```

Contracts are in `experiments/contracts/{corpus,realistic}/`. Results, certificates and reports are in `experiments/optimizer/evaluation/acceptance/<pair>/`.

### 15. Full memory model and atomics

```bash
.venv/bin/python -I scripts/layernorm_full_cert.py --contended     # LayerNorm_1 spinlock, full model
.venv/bin/python -I scripts/litmus_gpu.py                     # litmus suite on an L4 (Modal)
```

### 16. Specifications

```bash
.venv/bin/python -I scripts/spec_certs.py VectorAddition_0 Transpose_0 MatMul_1 LayerNorm_0 LayerNorm_2 AttentionFMHA_0   # proofs/certs/spec_*_O3.lean
SPEC_MEMORY_MB=14336 .venv/bin/python -I scripts/spec_certs.py MLA_decode
SPEC_MEMORY_MB=12288 .venv/bin/python -I scripts/spec_certs.py MLA_prefill
```

### 17. Triton lowering

```bash
.venv/bin/modal run scripts/modal/modal_triton_real.py            # TTIR and NVIDIA's lowered Tile IR (L4)
.venv/bin/python -I scripts/triton_lowering.py              # reference lowering (scripts/ttir_ref.py) and certificates
```

### 18. Tier K real-kernel certificates

```bash
.venv/bin/python -I scripts/tierk_recheck.py                # all 90 pairs, one at a time, 14 GB cap
RECHECK_CAP_GB=24 .venv/bin/python -I scripts/tierk_recheck.py   # the two AttentionFMHA_4 pairs need about 19 GB
```

### 19. NVIDIA TileGym and FlashInfer audits

```bash
sh experiments/tilegym/harvest_all.sh                     # harvest with TileGym's own tests (L4, B200, RTX PRO 6000)
.venv/bin/modal run scripts/modal/modal_tilegym_opt.py            # optimizer at -O0..-O3 on the harvested bytecode
.venv/bin/python -I scripts/tilegym_select.py               # one specialization per kernel function
.venv/bin/python -I scripts/tilegym_verify.py               # verdicts and certificates (resumable)
.venv/bin/python -I scripts/tilegym_report.py --explain     # summary.{json,md} with a cause per function
.venv/bin/python -I scripts/strict_sources.py --tilegym     # strict-reading check of every verified source
.venv/bin/python -I scripts/tilegym_gpu.py prepare && .venv/bin/python -I scripts/tilegym_gpu.py gpu   # GPU check (L4)
.venv/bin/python -I scripts/tilegym_gpu.py report && .venv/bin/python -I scripts/tilegym_gpu.py mask && .venv/bin/python -I scripts/tilegym_gpu.py report
.venv/bin/python -I scripts/tilegym_tierk.py                # Tier K sample of 10
```

The 22 functions whose source cuTile Python 1.8.1's false divisibility assumption made undefined were harvested again with cuTile Python 1.9.0: run `scripts/modal/modal_tilegym.py` with `TILEGYM_CUTILE=1.9.0` and `--outdir experiments/tilegym/rerun_cutile_1_9_0` on their test files, then `scripts/modal/modal_tilegym_opt.py --corpus tilegym/rerun_cutile_1_9_0`, and the same tools with `CORPUS=tilegym/rerun_cutile_1_9_0`.

For FlashInfer's backend, harvest with `scripts/modal/modal_flashinfer.py`, run `scripts/modal/modal_tilegym_opt.py --corpus flashinfer`, and run the same tools with `CORPUS=flashinfer`.

## Memory and time

Lean jobs run one at a time. The hand-written certificates need under 8 GB. The Tier K real-kernel certificates need up to 19 GB for the two largest attention pairs and about 23 CPU-hours in all (`scripts/tierk_recheck.py`, with `RECHECK_CAP_GB=24` for those two); the MLA specification needs 14 GB.

## Data

The experiment data is on Hugging Face ([vxnuaj/TIV-data](https://huggingface.co/datasets/vxnuaj/TIV-data)); `scripts/fetch_data.sh` downloads its `experiments/` folder (as `experiments.tar.gz`, about 30 MB), which holds the inputs and NVIDIA's optimizer outputs for every specialization TIV verified, and everything `scripts/tilegym_verify.py` reads. The full harvest (all 4,785 TileGym and 1,389 FlashInfer specializations, about 1.5 GB unpacked) is `archives/tiv-harvest-2026-12.tar.zst` in the same dataset, and is regenerated by `experiments/tilegym/harvest_all.sh` and `scripts/modal/modal_flashinfer.py`.
