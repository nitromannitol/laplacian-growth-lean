#!/bin/bash
# Run leanprover/comparator (Lean kernel replay and nanoda) on comparator pairs of LaplacianGrowthAudit/.
#
# Usage (from anywhere; the pairs must be built first with `lake build LaplacianGrowthAudit`):
#   bash LaplacianGrowthAudit/run_comparators.sh                 every pair
#   bash LaplacianGrowthAudit/run_comparators.sh IDLA Rotor      the named pairs
#   bash LaplacianGrowthAudit/run_comparators.sh --shard 2/4     the pairs whose index is 2 mod 4 (0-based, sorted)
# The tools are found through COMPARATOR_BIN, COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA
# (defaults: the paths of .github/workflows/comparator.yml, under ~/tools). Logs: COMPARATOR_LOGS (default
# .lake/comparator-logs). Exit 0 only if every pair run prints `Your solution is okay!`.
set -u
cd "$(dirname "$0")/.."
: "${COMPARATOR_BIN:=$HOME/tools/comparator/.lake/build/bin/comparator}"
: "${COMPARATOR_LANDRUN:=$HOME/tools/bin/landrun}"
: "${COMPARATOR_LEAN4EXPORT:=$HOME/tools/lean4export/.lake/build/bin/lean4export}"
: "${COMPARATOR_NANODA:=$HOME/tools/nanoda_lib/target/release/nanoda_bin}"
: "${COMPARATOR_LOGS:=.lake/comparator-logs}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA
for t in "$COMPARATOR_BIN" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT" "$COMPARATOR_NANODA"; do
  [ -x "$t" ] || { echo "missing executable: $t"; exit 2; }
done
mkdir -p "$COMPARATOR_LOGS"
mapfile -t ALL < <(for c in LaplacianGrowthAudit/*/comparator.json; do basename "$(dirname "$c")"; done | sort)
if [ "${1:-}" = "--shard" ]; then
  i=${2%/*}; n=${2#*/}; PAIRS=()
  for k in "${!ALL[@]}"; do [ $((k % n)) = "$i" ] && PAIRS+=("${ALL[$k]}"); done
elif [ $# -gt 0 ]; then PAIRS=("$@")
else PAIRS=("${ALL[@]}"); fi
fail=0; n_ok=0
for X in "${PAIRS[@]}"; do
  cfg="LaplacianGrowthAudit/$X/comparator.json"
  [ -f "$cfg" ] || { echo "$X: no comparator.json"; fail=1; continue; }
  # The nanoda replay is never disabled.
  grep -q '"enable_nanoda": true' "$cfg" || { echo "$X: enable_nanoda is not true"; fail=1; continue; }
  log="$COMPARATOR_LOGS/$X.log"; t0=$(date +%s)
  lake env "$COMPARATOR_BIN" "$cfg" < /dev/null > "$log" 2>&1; rc=$?
  dt=$(( $(date +%s) - t0 ))
  if [ $rc = 0 ] && grep -Fxq 'Your solution is okay!' "$log" && grep -q 'nanoda kernel accepts the solution' "$log"; then
    echo "$X: OK (${dt} s)"; n_ok=$((n_ok + 1))
  else
    echo "$X: FAILED rc=$rc (${dt} s), log $log"; tail -5 "$log"; fail=1
  fi
done
echo "comparator: $n_ok of ${#PAIRS[@]} pairs OK"
exit $fail
