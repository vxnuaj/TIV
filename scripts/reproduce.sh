#!/usr/bin/env bash
# One-command rebuild and re-check of TIV's results (spec §8.4).
#
#   scripts/reproduce.sh              local, no Modal or GPU: build, axiom audit, every test suite,
#                                   the Tier K certificates, and the §8.2 acceptance accounting
#   scripts/reproduce.sh --certs      also re-check every committed acceptance certificate (long:
#                                   the real-kernel Tier N certificates take minutes each)
#   scripts/reproduce.sh --nvidia     also rebuild NVIDIA cuda-tile v13.5.0 and rerun the optimizer on
#                                   Modal (CPU), then check the outputs against experiments/manifest.json
#   scripts/reproduce.sh --gpu        also rerun the GPU experiments on Modal (NVIDIA L4; optional,
#                                   costs money; none of the proofs depend on it)
#
# Requirements: elan (Lean v4.35.0 is installed from lean-toolchain), python3 >= 3.10. --nvidia and
# --gpu also need `modal setup`. Lean jobs run one at a time with an 8 GB cap (scripts/acceptance_certs.py).
set -euo pipefail
cd "$(dirname "$0")/.."
certs=0; nvidia=0; gpu=0
for a in "$@"; do
  case "$a" in
    --certs) certs=1 ;; --nvidia) nvidia=1 ;; --gpu) gpu=1 ;;
    *) echo "unknown option $a"; exit 2 ;;
  esac
done
[ -x .venv/bin/python ] || { python3 -m venv .venv && .venv/bin/pip install --quiet -r scripts/requirements.txt; }

if [ $nvidia = 1 ]; then
  echo "== NVIDIA toolchain and optimizer outputs (Modal, CPU)"
  .venv/bin/modal run scripts/modal/modal_build.py
  .venv/bin/modal run scripts/modal/modal_optimize.py
  python3 -I scripts/make_manifest.py --check
fi

echo "== Build, axiom audit, import, semantics and command-line suites and Tier K certificates"
scripts/ci_local.sh full

echo "== Spec §8.2 acceptance accounting"
python3 -I scripts/acceptance_report.py

if [ $certs = 1 ]; then
  echo "== Re-check every acceptance certificate"
  .venv/bin/python -I scripts/recheck_certs.py acceptance
fi

if [ $gpu = 1 ]; then
  echo "== GPU experiments (Modal, NVIDIA L4)"
  .venv/bin/python -I scripts/semantics_prepare.py
  .venv/bin/modal run scripts/modal/modal_gpu_confirm.py
  for s in prepare gpu prepare-rest "gpu rest" report mask report; do .venv/bin/python -I scripts/gpu_diff.py $s; done
fi
echo "reproduce: done"
