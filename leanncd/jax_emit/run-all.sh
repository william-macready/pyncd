#!/usr/bin/env bash
# Run every JAX differential runner and report one verdict per runner. Exits nonzero unless all pass.
# One runner failing does not stop the others. Output of each goes to .cache/run-all/<runner>.log.
# Excluded: run.sh (fetches and builds an upstream project) and the scaling probe (a measurement).
#
# Usage: ./run-all.sh   (PYTHON selects the JAX interpreter, as for the single runners)
# A linked git worktree with no environment of its own uses the primary checkout's.

set -uo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ -z "${PYTHON:-}" ]]; then
  PYTHON="$HERE/.cache/python/bin/python"
  if [[ ! -x "$PYTHON" ]]; then
    common=$(git -C "$HERE" rev-parse --path-format=absolute --git-common-dir)
    PYTHON="$(dirname "$common")/leanncd/jax_emit/.cache/python/bin/python"
  fi
fi
# Some runners start the interpreter from another directory. A bare command name is left to PATH.
if [[ "$PYTHON" == */* && "$PYTHON" != /* ]]; then
  PYTHON="$PWD/$PYTHON"
fi
export PYTHON
LOGS="$HERE/.cache/run-all"

if [[ $# -ne 0 ]]; then
  echo "usage: run-all.sh" >&2
  exit 2
fi
# This switch makes the affine corpus runner exit 0 without its normal comparison.
if [[ -n "${JAX_CORPUS_CORRUPT_EARLIER:-}" ]]; then
  echo "unset JAX_CORPUS_CORRUPT_EARLIER: it replaces the affine corpus check with a negative control." >&2
  exit 2
fi
if ! "$PYTHON" -c 'import jax' >/dev/null 2>&1; then
  echo "JAX is not installed for $PYTHON; run ./setup-python.sh first (or set PYTHON)." >&2
  exit 1
fi
mkdir -p "$LOGS"
rm -f "$LOGS"/*.log

RUNNERS=(
  run-evalplan.sh
  run-evalplan-logic.sh
  run-evalplan-affine.sh
  run-evalplan-affine32.sh
  run-evalplan-scatter.sh
  run-evalplan-maxplus.py
  run-evalplan-einsum-corpus.sh
  run-evalplan-nonlin.sh
  run-evalplan-affine-corpus.sh
)

failed=0
summary=""
for runner in "${RUNNERS[@]}"; do
  echo "== $runner"
  case "$runner" in
    *.py) "$PYTHON" "$HERE/$runner" --python "$PYTHON" >"$LOGS/$runner.log" 2>&1 ;;
    *) bash "$HERE/$runner" >"$LOGS/$runner.log" 2>&1 ;;
  esac
  status=$?
  if [[ $status -eq 0 ]]; then
    verdict="PASS"
  else
    verdict="FAIL (exit $status, see $LOGS/$runner.log)"
    failed=1
  fi
  echo "   $verdict"
  summary+=$(printf '%-34s %s' "$runner" "$verdict")$'\n'
done

# A `run-evalplan*` script in this directory that is not listed above is reported, never skipped silently.
for path in "$HERE"/run-evalplan*; do
  name=$(basename "$path")
  case " ${RUNNERS[*]} " in
    *" $name "*) ;;
    *)
      summary+=$(printf '%-34s %s' "$name" "NOT RUN (not listed in run-all.sh)")$'\n'
      failed=1
      ;;
  esac
done

echo
printf '%s' "$summary"
exit $failed
