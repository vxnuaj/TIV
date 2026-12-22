<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo/tiv-dark.svg">
    <img alt="TIV: Translation Validation for CUDA Tile IR" src="docs/logo/tiv-light.svg" width="460">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/vxnuaj/TIV.proofs">Proofs</a> · <a href="https://huggingface.co/datasets/vxnuaj/TIV-data">Data</a> · <a href="bugs/">Bugs</a> · <a href="docs/semantics.md">Semantics</a>
</p>

TIV is a translation validator for NVIDIA CUDA Tile IR 13.5, checked in Lean 4. Given a kernel `P`, the output `Q` of NVIDIA's optimizer `cuda-tile-optimize`, and a contract describing the launches to consider, it proves in Lean that `Q` refines `P` on every such launch, for every way of computing floats, or proves a concrete counterexample. It found six bugs in NVIDIA's tools, all reported.

## Release

- [`lean/`](lean): the semantics of Tile IR 13.5, the checker and its soundness proof, and the `tiv` command-line tool.
- [`proofs/`](https://github.com/vxnuaj/TIV.proofs): every certificate, as a submodule.
- [`scripts/`](scripts): the drivers for every experiment, and the jobs that run NVIDIA's toolchain and GPUs on Modal.
- [`docs/`](docs): what a result states and how it is checked ([`semantics.md`](docs/semantics.md)), how the semantics compares with NVIDIA's specification ([`fidelity.md`](docs/fidelity.md)), and how to rerun every experiment ([`REPRODUCE.md`](docs/REPRODUCE.md)).
- [`bugs/`](bugs): the bugs found in NVIDIA's tools, with reproducers.

```bash
git clone --recurse-submodules https://github.com/vxnuaj/TIV.git
cd TIV
lake -d lean build                    # needs elan; installs Lean v4.35.0 from lean-toolchain
lake -d lean exe axioms               # every theorem uses only Lean's three standard axioms
python3 proofs/tools/verify.py        # checks every certificate with Lean's kernel
```

The experiment data (input kernels, NVIDIA's optimizer outputs, contracts, verdicts, GPU and fuzzing results) is on [Hugging Face](https://huggingface.co/datasets/vxnuaj/TIV-data); `scripts/fetch_data.sh` downloads it into `experiments/`.

## Results

- **NVIDIA's optimizer on 64 kernels**, 31 of them from NVIDIA's cuTile samples: of 192 optimizer outputs, 182 are verified and 7 refuted, all checked by Lean's kernel with only the three standard axioms.
- **NVIDIA TileGym:** every optimization level of 181 of the 217 kernel functions its tests reach is verified (549 pairs), with no counterexample.
- **FlashInfer's cuTile kernels:** 54 of 77 kernel functions are verified at every level (162 pairs), with no counterexample.
- **Specifications:** the optimized output of eight kernels, from vector addition to causal attention and TileGym's MLA decoding and prefill, is proved to compute a stated specification.
- **Triton:** NVIDIA's Triton-to-Tile IR lowering is verified on 11 real Triton kernels.

## Bugs found in NVIDIA's tools

| Tool | Report | Bug | Status |
|---|---|---|---|
| `cuda-tile-optimize` | [cuda-tile#28](https://github.com/NVIDIA/cuda-tile/issues/28) | Loop splitting computes its split point with wrapping arithmetic and miscompiles loops near the top of the integer range | Fixed internally |
| `cuda-tile-optimize` | [cuda-tile#29](https://github.com/NVIDIA/cuda-tile/issues/29) | Loop splitting treats a loop-carried value as loop-invariant and crashes | Fixed internally |
| `cuda-tile-optimize` | [cuda-tile#30](https://github.com/NVIDIA/cuda-tile/issues/30) | Loop-invariant code motion hoists arithmetic with an overflow flag out of loops that may not run | Confirmed |
| cuTile Python | [cutile-python#127](https://github.com/NVIDIA/cutile-python/issues/127) | Its own loop splitting has the same wraparound bug as cuda-tile#28 | Fixed by our patch, released in 1.9.0 |
| cuTile Python | [cutile-python#156](https://github.com/NVIDIA/cutile-python/issues/156) | A false divisibility assumption on strides of size-1 dimensions makes kernels undefined | Fixed in 1.9.0 |
| `cuda-tile-opt` | [cuda-tile#34](https://github.com/NVIDIA/cuda-tile/issues/34) | A load with padding and no mask prints in a form the parser cannot read back | Fixed internally |

## What a result relies on

Lean's kernel and its three standard axioms, and for results marked Tier N also Lean's compiler; TIV's semantics, which [`docs/fidelity.md`](docs/fidelity.md) compares with NVIDIA's specification; the modeling decisions where NVIDIA's text is open ([`docs/semantics.md`](docs/semantics.md)); and the contract. Not claimed: that NVIDIA's compiler is correct in general, anything about `tileiras`, PTX or the hardware, or the accuracy of float results.

## License

Apache License 2.0.
