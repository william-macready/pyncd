#!/usr/bin/env bash
# Byte-identity gate for behaviour-preserving refactors (refactor program, Stage A2).
#
#   golden.sh capture [--no-drivers]   rewrite golden/baseline/ from the current tree
#   golden.sh check   [--no-drivers]   compare the current tree with golden/baseline/; exit 1 on any difference
#
# Captures (1) golden/GoldenCapture.lean, the plan/error/value text for the fixed corpus, and (2) the
# sha256 of each file the eight JAX drivers emit (via check-lean-drivers.sh; skipped by --no-drivers,
# which then compares only the Lean capture). `capture` is for a DELIBERATE behaviour change (a marked
# program item) and goes in the same commit as the change; never to make a refactor's diff disappear.
# It rebuilds the modules the capture imports first: a stale .olean would otherwise report a false
# empty diff.
set -uo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd "$HERE/.." && pwd)
LAKE="${LAKE:-$HOME/.elan/bin/lake}"
mode=${1:-}; shift || true
drivers=1
[[ "${1:-}" == "--no-drivers" ]] && drivers=0
[[ "$mode" == capture || "$mode" == check ]] || { sed -n 2,11p "$0"; exit 2; }

WORK=$(mktemp -d "${TMPDIR:-/tmp}/golden.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
cd "$ROOT" || exit 2

echo "== building the modules the capture imports"
if ! "$LAKE" build LeanNCD Eval.Plan.DifferentialTest Eval.Plan.CtcExampleTest Eval.Plan.ScanJaxGateTest \
      Eval.PropertyOracle.Gen Eval.PropertyOracle.ScanGen >"$WORK/build.log" 2>&1; then
  tail -n 40 "$WORK/build.log"; echo "golden: build failed"; exit 1
fi
echo "== lean capture"
"$LAKE" env lean --run golden/GoldenCapture.lean >"$WORK/capture.txt" 2>"$WORK/capture.err" \
  || { tail -n 40 "$WORK/capture.err"; echo "golden: capture driver failed"; exit 1; }
out=-
if [[ $drivers -eq 1 ]]; then
  echo "== JAX drivers"
  out="$WORK/drivers"
  DRIVER_OUT_DIR="$out" bash experiments/jax_bridge/check-lean-drivers.sh >"$WORK/drivers.log" 2>&1 \
    || { tail -n 40 "$WORK/drivers.log"; echo "golden: drivers failed"; exit 1; }
fi
python3 "$HERE/golden.py" "$mode" "$WORK/capture.txt" "$out" "$HERE/baseline"
