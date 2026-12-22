#!/usr/bin/env bash
# Local CI, mirroring .github/workflows/ci.yml (the GitHub free plan's Actions minutes run out).
#   scripts/ci_local.sh          # quick: build, axiom audit, import tests, manifest, one Tier K certificate (about a minute after a build)
#   scripts/ci_local.sh full     # also the Tier K certificates and the semantics and command-line suites (long)
#   scripts/ci_local.sh full --fresh   # ignore checkpoints: run every step again
# Each run is logged to experiments/out/ci_local/<commit>.<mode>.log. Exits non-zero on the first failure.
#
# Checkpoints (resume after a crash): each step that passes is recorded in
# experiments/out/ci_local/<commit>.done, and a later run on the same commit skips it (printed "cached").
# Checkpoints are written and reused only when no tracked file differs from the commit, so a cached pass
# always refers to exactly the code being checked. The build step always runs (Lake's own cache makes it
# cheap, and it repairs a build a crash interrupted).
set -euo pipefail
cd "$(dirname "$0")/.."
mode=quick
fresh=0
for a in "$@"; do
  case "$a" in
    --fresh) fresh=1 ;;
    *) mode="$a" ;;
  esac
done
mkdir -p experiments/out/ci_local
commit=$(git rev-parse --short HEAD)
log="experiments/out/ci_local/$commit.$mode.log"
done_file="experiments/out/ci_local/$commit.done"
if git diff --quiet HEAD --; then clean=1; else clean=0; fi
if [ "$clean" = 1 ] && [ "$fresh" = 0 ] && [ -s "$done_file" ]; then
  echo "resuming at $commit: $(wc -l < "$done_file" | tr -d ' ') step(s) already passed (--fresh to rerun them)"
  echo "=== resumed $(date) ===" >> "$log"
else
  [ "$clean" = 1 ] || echo "tracked files differ from $commit: checkpoints off"
  : > "$log"
  rm -f "$done_file"
fi
step() {
  local name="$1"; shift
  local t0=$SECONDS
  printf '%-52s' "$name"
  if [ "$clean" = 1 ] && [ -f "$done_file" ] && grep -qxF "$name" "$done_file"; then
    echo "cached"
    return 0
  fi
  if "$@" >> "$log" 2>&1; then
    echo "ok ($((SECONDS - t0)) s)"
    if [ "$clean" = 1 ] && [ "$name" != "Build (lake -d lean build)" ]; then echo "$name" >> "$done_file"; fi
  else
    echo "FAILED (see $log)"; tail -20 "$log"; exit 1
  fi
}
step "Build (lake -d lean build)" lake -d lean build
step "Axiom audit (Tier K only)" lake -d lean exe axioms
step "Import tests" python3 -I scripts/test_frontend.py
# trusted-input cases: literals, spellings, globals, allocas
step "Review regression suite" .venv/bin/python -I scripts/review_tests.py
step "Review raw-checker cases" lake -d lean env lean experiments/regressions/round1/ReviewRaw.lean
step "Review strict-reading cases" lake -d lean env lean experiments/regressions/round1/ReviewStrict.lean
step "Provenance manifest is current" python3 -I scripts/make_manifest.py --check
# one Tier K certificate (about 20 s): kernel evaluation of the elaborator and checker stays tractable
# (a match-arm regression in Sem.elabOps once made it diverge, 24 Nov 2026)
step "Tier K certificate smoke (if-merge)" lake -d lean env lean --memory=8192 proofs/certs/canon_if_merge_tokens_O3.lean
if [ "$mode" = "full" ]; then
  # Tier K certificates (if-merge, loop-split refutations), one checkpoint each
  for c in canon_if_merge_tokens_O3 refute_family1_signed_max_dynamic refute_family2_unsigned_dynamic refute_licm_nsw_speculated_O2 refute_licm_nsw_speculated_O3; do
    step "Tier K certificate $c" lake -d lean env lean "proofs/certs/$c.lean"
  done
  # one real-kernel Tier K certificate with the symbolic witness (about 2 minutes)
  step "Tier K real-kernel certificate (symbolic witness)" lake -d lean env lean -DmaxRecDepth=100000000 proofs/tier_k/cutile_VectorAddition_1_O1.lean
  [ -x .venv/bin/python ] || { python3 -m venv .venv && .venv/bin/pip install --quiet numpy==2.5.5; }
  # Specification certificates (Tier N), one checkpoint each
  for c in spec_VectorAddition_0_O3 spec_Transpose_0_O3 spec_MatMul_1_O3 spec_LayerNorm_0_O3 spec_LayerNorm_2_O3 spec_AttentionFMHA_0_O3 spec_MLA_decode_O3 spec_MLA_prefill_O3; do
    mem=8192; [ "$c" = spec_MLA_decode_O3 ] && mem=14336  # MLA decoding was generated under a 14 GB cap
    [ "$c" = spec_MLA_prefill_O3 ] && mem=12288           # MLA prefill under 12 GB
    step "Specification certificate $c" lake -d lean lean "proofs/certs/$c.lean" -- --memory=$mem
  done
  step "Semantics tests" .venv/bin/python -I scripts/test_semantics.py
  step "Command-line suite (end to end)" .venv/bin/python -I scripts/test_cli.py
fi
echo "local CI ($mode) passed at $commit; log: $log"
