#!/bin/sh
# Re-check every certificate in this repository against its library, one Lean process at a time:
#   1. scripts/ci_local.sh full (build, axiom audit, test suites, the CI certificates);
#   2. every other certificate file (proofs/certs/, strict, acceptance sets, TileGym, FlashInfer, Triton,
#      full memory model, specifications), with scripts/recheck_certs.py;
#   3. the 90 Tier K real-kernel pairs (scripts/tierk_recheck.py; the two AttentionFMHA_4 pairs need
#      about 19 GB and are retried with a 24 GB cap);
#   4. the TileGym Tier K sample (scripts/tilegym_tierk.py).
# Resumable: rerun to continue where it stopped. Results and logs in experiments/out/recheck/.
cd "$(dirname "$0")/.."
O=experiments/out/recheck
mkdir -p $O
PY=".venv/bin/python -I"
[ -x .venv/bin/python ] || { python3 -m venv .venv && .venv/bin/pip install --quiet -r scripts/requirements.txt; }
if [ ! -f $O/ci.done ]; then
  scripts/ci_local.sh full > $O/ci_full.log 2>&1 && touch $O/ci.done
fi
# step 2: every theorem-bearing certificate outside the library (files without an import are
# fragments, such as the Tier K witness scratch lemmas, and are skipped; the va0_* files
# files record Tier K measurements that exceeded 8 GB or did not finish), the Tier K module sets and
# experiments/optimizer/cli_suite (whose reports CI regenerates and checks)
git ls-files '*.lean' | grep -vE '^(lean/TIV/|TIV\.lean|Main\.lean|AxiomAudit\.lean|proofs/CertsK/|proofs/tier_k/|experiments/optimizer/cli_suite/)' \
  | grep -vE '^experiments/tier_k/pairs/tierk_witness/va0_' \
  | while read f; do grep -q theorem "$f" && grep -q '^import' "$f" && echo "$f"; done > $O/files.txt
RECHECK_MEMORY_MB=14336 RECHECK_TIMEOUT=7200 $PY scripts/recheck_certs.py @$O/files.txt --out $O/files.jsonl > $O/files.log 2>&1
# step 3: start from an empty result file once, so every pair is checked again
if [ ! -f $O/tierk.started ]; then
  [ -f experiments/tier_k/runs/recheck.jsonl ] && mv experiments/tier_k/runs/recheck.jsonl $O/tierk_runs_recheck_previous.jsonl
  touch $O/tierk.started
fi
$PY scripts/tierk_recheck.py > $O/tierk.log 2>&1
$PY - <<'PY'
import json, pathlib
p = pathlib.Path("experiments/tier_k/runs/recheck.jsonl")
rows = [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
p.write_text("".join(json.dumps(r) + "\n" for r in rows if r["ok"]))
PY
RECHECK_CAP_GB=24 $PY scripts/tierk_recheck.py > $O/tierk_24gb.log 2>&1
# step 4
if [ ! -f $O/tilegym_tierk.started ]; then
  [ -f experiments/tilegym/tierk.jsonl ] && mv experiments/tilegym/tierk.jsonl $O/tilegym_tierk_previous.jsonl
  touch $O/tilegym_tierk.started
fi
$PY scripts/tilegym_tierk.py > $O/tilegym_tierk.log 2>&1
echo done > $O/all.done
