#!/usr/bin/env bash
# Gate 3: prove a change to the lookahead model is inert.
#
# The lookahead library was hoisted out of the per-dataset drivers into
# smc/models/coalescent-original-lookahead.dppl, so the generated drivers cannot
# match the old ones byte-for-byte at the source level. Instead we pin PPL_SEED
# and require the tl/sp/steps output to be identical.
#
# tl.txt and sp.txt are the deliverable -- logZ, topologies, branch lengths and
# weights -- and must be byte-identical. steps.txt is a diagnostic trace of raw
# float values printed to 12 significant digits, so it is compared numerically
# with a relative tolerance (STEPS_TOL, default 1e-9) instead: a change that
# reassociates a summation moves the last printed digit on a handful of lines
# without changing a single sampled tree, and that must not read as a failure.
# A change in the *number* or *order* of records is still a failure.
#
# Usage:  tools/verify_lookahead.sh <ref-dir>          capture a baseline
#         tools/verify_lookahead.sh <ref-dir> --check  compare against it
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$REPO/coreppl/models/tree-inference/smc/benchmarks"
REF="${1:?usage: verify_lookahead.sh <ref-dir> [--check]}"
MODE="${2:-capture}"
DATASETS="${DATASETS:-primates}"
N="${N:-200}"
SEED="${PPL_SEED:-20260908}"
ARGS="${ARGS:-3:1.0:3:0:0:0:0:0}"   # lookN:beta:m:cache:tail:ages:moves:topo -- the recommended configuration

export MCORE_LIBS="${MCORE_LIBS:+$MCORE_LIBS:}coreppl=$REPO/coreppl/src"
mkdir -p "$REF"
status=0

for ds in $DATASETS; do
  src="$BENCH/coalescent-original-lookahead-$ds.dppl"
  [ -f "$src" ] || { echo "  skip $ds (no driver)"; continue; }
  bin="$REF/bin-$ds"
  cppl "$src" --output "$bin" >/dev/null
  out="$REF/$ds"; mkdir -p "$out"
  dest="$out"; [ "$MODE" = "--check" ] && dest="$out/new" && mkdir -p "$dest"
  ( cd "$dest" && echo "$N:$ARGS:steps.txt:tl.txt:sp.txt" | PPL_SEED="$SEED" "$bin" >/dev/null 2>&1 )
  if [ "$MODE" = "--check" ]; then
    for f in tl sp; do
      if cmp -s "$out/$f.txt" "$dest/$f.txt"; then
        echo "  OK   $ds/$f.txt identical"
      else
        echo "  FAIL $ds/$f.txt differs"; status=1
      fi
    done
    if python3 "$REPO/tools/cmp_steps.py" "$out/steps.txt" "$dest/steps.txt" \
         --tol "${STEPS_TOL:-1e-9}" --label "$ds"; then :; else status=1; fi
  else
    echo "  captured $ds  logZ=$(head -1 "$out/tl.txt")"
  fi
done
exit $status
