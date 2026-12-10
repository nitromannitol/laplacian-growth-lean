#!/bin/bash
# Elaborate one Challenge file on its own, with the options that lakefile.lean sets for the build, and report the
# compiler's output verbatim. The expected outcome is rc=0 and one `declaration uses 'sorry'` warning per theorem of
# the challenge (the intentional targets), and nothing else.
#
# Usage (from the repository root or from LaplacianGrowthAudit/):
#   bash LaplacianGrowthAudit/check_standalone.sh LaplacianGrowthAudit/IDLA/Challenge.lean
#   bash LaplacianGrowthAudit/check_standalone.sh --headers
# The second form checks, for every pair, that Challenge.lean imports exactly its Statements module and that the
# theorem headers (`theorem <name> : <type> :=`) of Challenge.lean and Solution.lean are byte-identical, in the same
# order.
# `CXB` is an optional build wrapper used on the authors' build machine: with CXB set, Lean runs through that command
# (`$CXB <tree> env lean ...`, which prints `log: <path>` and a `BUILD MEMORY PEAK` line); unset, through plain
# `lake env lean`.
set -u
cd "$(dirname "$0")/.."
if [ "${1:-}" = "--headers" ]; then
  RC=0
  for c in LaplacianGrowthAudit/*/Challenge.lean; do
    X=$(basename "$(dirname "$c")"); s="LaplacianGrowthAudit/$X/Solution.lean"
    imports=$(grep '^import ' "$c")
    if [ "$imports" != "import LaplacianGrowth.Book.Statements.$X" ]; then echo "IMPORTS    $c: $imports"; RC=1; fi
    H1=$(grep '^theorem ' "$c" | sed 's/ sorry$//' | sha256sum | cut -d' ' -f1)
    H2=$(grep '^theorem ' "$s" | sha256sum | cut -d' ' -f1)
    n=$(grep -c '^theorem ' "$c")
    if [ "$H1" = "$H2" ] && [ "$n" -gt 0 ]; then echo "identical  $n theorems  $c  $s"
    else echo "DIFFERENT  $c  $s"; RC=1; fi
  done
  exit $RC
fi
SRC="$1"
FLAGS=(-DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true -Dlinter.deprecated=true)
if [ -n "${CXB:-}" ]; then
  RUN=$("$CXB" "$PWD" env lean "${FLAGS[@]}" "$SRC" 2>&1); RC=$?
  LOG=$(printf '%s\n' "$RUN" | grep -o 'log: [^ ]*' | head -1 | cut -c6-)
  if [ -n "$LOG" ] && [ -f "$LOG" ]; then OUTPUT=$(grep -v '^BUILD MEMORY PEAK' "$LOG"); else OUTPUT=$RUN; fi
else
  OUTPUT=$(lake env lean "${FLAGS[@]}" "$SRC" 2>&1); RC=$?
fi
printf '%s\n' "$OUTPUT"
N=$(grep -c '^theorem ' "$SRC"); W=$(printf '%s\n' "$OUTPUT" | grep -c "declaration uses .sorry.")
OTHER=$(printf '%s\n' "$OUTPUT" | grep -E '^[^ ]+:[0-9]+:[0-9]+: ' | grep -vc "declaration uses .sorry.")
echo "rc=$RC theorems=$N sorry-warnings=$W other-messages=$OTHER file=$SRC"
[ "$RC" = 0 ] && [ "$W" = "$N" ] && [ "$OTHER" = 0 ]
