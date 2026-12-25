#!/usr/bin/env bash
# The full gate: one command, one pass/fail. Runs every step even if an earlier one fails, then prints
# a summary and exits non-zero if any step failed.
#
#   1. build-coverage   every tracked .lean file is built, imported, a driver, or allow-listed;
#                       defaults cannot import gated libraries; selftests plant both quarantine regressions
#   2. lake build       LeanNCD Tests SemanticsSpec SemanticsSpecTests CategoricalSpec CategoricalSpecTests JaxEmit
#                       IndexedExecutionExperiment (explicit targets; a bare
#                       `lake build` would build only the defaults and miss the gated libraries)
#   3. lean drivers     jax_emit/check-lean-drivers.sh (runs the eight generators)
#   4. manifest-selftest / live-manifests   synthetic tooling checks, then every live manifest/source pin
#   5. hygiene          ratcheted lint (check-hygiene.py): process markers, library checks, sort comparisons,
#                       escape hatches and exact wildcard arms
#   6. sorry-ledger     every sorry/admit token is on scripts/sorry.ledger, exactly (check-sorry-ledger.py)
#   8. axiom-audit-coverage   every theorem-bearing test/Semantics module is imported by AxiomAuditTests and its
#                       namespace is under an `#audit_axioms` line (check-axiom-audit-coverage.py)
#   7. sort-fence       negative probes: the `SortAlgebra` ownership fence still refuses a rogue match, constructor,
#                       update, tag access and a `decide` about a sort, and an `Ops` missing a field; and the
#                       construction fence: every `private mk ::` checked-evidence type still refuses a
#                       structure update as private (check-sort-fence.py; needs `Plan.Executable` built)
#
# Usage: full-build.sh [--fast] [leanncd-dir]   (default dir: the directory above this script)
# --fast = the merge gate (used by the pre-merge-commit hook): steps 1, 4, 5, 6, 7 and 8 plus `lake build` of the DEFAULT
# targets (LeanNCD, Tests) plus the quarantined SemanticsSpec and CategoricalSpec libraries (they import live DSL code).
# Without it this is the stage-boundary gate (all eight libraries + drivers).

set -uo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
FAST=0
if [[ "${1:-}" == "--fast" ]]; then FAST=1; shift; fi
ROOT=$(cd "${1:-$HERE/..}" && pwd)
LAKE="${LAKE:-$HOME/.elan/bin/lake}"
[[ -x "$LAKE" ]] || { echo "Lake not found at $LAKE; set LAKE to the executable path." >&2; exit 2; }
[[ -f "$ROOT/lakefile.toml" ]] || { echo "$ROOT is not a leanncd directory" >&2; exit 2; }

LOG=$(mktemp -d "${TMPDIR:-/tmp}/full-build.XXXXXX")
cd "$ROOT" || exit 2

names=(); results=(); secs=()
build_targets() {
  local mode=full
  [[ $FAST -eq 1 ]] && mode=fast
  python3 "$HERE/check-build-coverage.py" "$ROOT" --gate "$mode" --targets "$@" || return $?
  "$LAKE" build "$@"
}

step() {
  local name=$1; shift
  local t0=$SECONDS
  echo "== $name"
  if "$@" >"$LOG/$name.log" 2>&1; then
    results+=(PASS)
  else
    results+=("FAIL (exit $?)")
    tail -n 40 "$LOG/$name.log"
  fi
  names+=("$name"); secs+=($((SECONDS - t0)))
}

step build-coverage python3 "$HERE/check-build-coverage.py" "$ROOT"
step coverage-selftest python3 "$HERE/check-build-coverage.py" --selftest
step manifest-selftest bash "$HERE/mutation-manifest-selftest.sh"
step live-manifests python3 "$HERE/check-live-manifests.py" "$ROOT/.."
step hygiene python3 "$HERE/check-hygiene.py" "$ROOT"
step sorry-ledger-selftest python3 "$HERE/check-sorry-ledger.py" --selftest
step sorry-ledger python3 "$HERE/check-sorry-ledger.py" "$ROOT"
step audit-coverage-selftest python3 "$HERE/check-axiom-audit-coverage.py" --selftest
step audit-coverage python3 "$HERE/check-axiom-audit-coverage.py" "$ROOT"
if [[ $FAST -eq 1 ]]; then
  step lake-build build_targets LeanNCD Tests SemanticsSpec SemanticsSpecTests CategoricalSpec CategoricalSpecTests
else
  step lake-build build_targets LeanNCD Tests SemanticsSpec SemanticsSpecTests CategoricalSpec CategoricalSpecTests JaxEmit IndexedExecutionExperiment
  step lean-drivers bash "$ROOT/jax_emit/check-lean-drivers.sh"
fi
# needs the built `LeanNCD.DSL.SortAlgebra` olean, so it runs after the build, and is skipped (not reported as a
# second failure that buries the build's) when the build failed
passed() {
  local i
  for i in "${!names[@]}"; do
    [[ "${names[$i]}" == "$1" && "${results[$i]}" == PASS ]] && return 0
  done
  return 1
}
if passed lake-build; then
  step sort-fence python3 "$HERE/check-sort-fence.py" "$ROOT"
else
  echo "== sort-fence (skipped: lake-build did not pass)"
  names+=(sort-fence); results+=("SKIPPED"); secs+=(0)
fi

echo
echo "full-build summary ($ROOT; logs in $LOG)"
status=0
for i in "${!names[@]}"; do
  printf '  %-16s %-14s %4ss\n' "${names[$i]}" "${results[$i]}" "${secs[$i]}"
  [[ "${results[$i]}" == PASS ]] || status=1
done
[[ $status -eq 0 ]] && echo "ALL GREEN" || echo "RED"
# What a result here does and does not establish: the Lean build and the static checks above, nothing executed
# on the JAX side and no byte-identity comparison.
echo "scope: native Lean build and static checks only. Not covered by this result:"
if [[ $FAST -eq 1 ]]; then
  echo "  - emitted bytes: the lean drivers did not run (--fast)"
else
  echo "  - emitted bytes: the lean drivers ran and generated target data; it was not compared with golden or executed"
fi
echo "  - byte identity of plans and driver outputs: bash $ROOT/golden/golden.sh check"
echo "  - target execution (JAX, binary64 and binary32): $ROOT/jax_emit/run-evalplan-*.sh and run-evalplan-maxplus.py"
echo "  - live mutants: the manifest gate checks anchors and expects, not that each mutant is still killed"
# Record the verified tree so the pre-merge-commit gate can skip a merge whose result is byte-identical to a
# tree this script already passed (a branch built in its worktree, merged into an unmoved main). Only when
# leanncd has no uncommitted changes, so the hash names exactly what was built.
if [[ $status -eq 0 ]] && ! git -C "$ROOT" status --porcelain --untracked-files=no -- . | grep -q .; then
  common=$(git -C "$ROOT" rev-parse --path-format=absolute --git-common-dir 2>/dev/null) &&
    git -C "$ROOT" rev-parse 'HEAD^{tree}' >> "$common/verified-trees" && echo "recorded verified tree $(git -C "$ROOT" rev-parse 'HEAD^{tree}')"
fi
exit $status
