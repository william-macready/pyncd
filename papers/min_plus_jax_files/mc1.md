# MC-1 (v2): manual cycle, Lean-side emitter mutant killed only by the `kv_nat_empty` fixture among REAL-sort fixtures (2026-12-03)

Worktree W = `/Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-plan`, branch `proto-min-plus-v2`
(HEAD da713897 at start: T1..T5b manifests). Regenerated for the descriptor code; replaces the v1 note (which mutated
`renderAffineFields` on the `maxPlus` Bool).

MANUAL CYCLE, not run by mutation-manifest.sh (that tool only reads the `lake build` log; this mutant builds green and
dies in the Python verifier).

## 1. The edit

File `W/leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`, function `renderAffineFields`, the node-key selection.
`old` (occurs exactly once):

    let tropical := TropicalDir.ofAlgebra? a.algebra

`new`:

    let tropical := if a.terms.isEmpty then some TropicalDir.max else TropicalDir.ofAlgebra? a.algebra

Meaning: any assignment node with no terms (an empty base `X[.., 0] := ∅`) is tagged max-plus whatever its algebra. It type-checks
as written (`some TropicalDir.max : Option TropicalDir`).

## 2. Build (targeted)

    bash W/leanncd/scripts/lake-build.sh W/leanncd JaxExperiment

Observed: `Build completed successfully (8528 jobs)`; last lines `Built ScanEmptyBaseTest (14s)`, `Built ScanAffineEmitTest (14s)`,
`Built ScanIversonRefusalTest (14s)`. GREEN: no `#guard`/`run_cmd` pin sees an empty REAL-sort node tagged max-plus. Wall 54 s.

## 3. Regenerate fixtures (24 s)

    /Users/williammacready/.elan/bin/lake +leanprover/lean4:v4.30.0 -d W/leanncd env lean --run W/leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean W/leanncd/experiments/jax_bridge/.cache/generated_evalplan_nonlin_smoke64.py W/leanncd/experiments/jax_bridge/.cache/generated_evalplan_nonlin_smoke32.py

Observed: `exit=0`; last line `wrote 91 binary64 fixtures to ...smoke64.py and 82 binary32 to ...smoke32.py`.

## 4. Run the verifier (mutated tree)

    W/leanncd/experiments/jax_bridge/.cache/python/bin/python W/leanncd/experiments/jax_bridge/evalplan_nonlin_ivlift_fast.py float64 W/leanncd/experiments/jax_bridge/.cache/generated_evalplan_nonlin_ivlift_fast64.py

Observed: non-zero exit (traceback) after 6 s; the fixtures before `kv_nat_empty` in the script's list passed silently. FIRST failing
line (the last line of the traceback; the `Kh` slot 0 is `-inf`):

    AssertionError: kv_nat_empty eager Kh: non-finite value: [[-inf, -0.1510225757814367, -0.371855625166966, -0.1300837238500314, 0.2735181205578991, 0.33685124744917405], [-inf, 0.5373325558597202, ...

The fixture that died: `kv_nat_empty` (float64, eager Kh), raised in `require_close` (`evalplan_nonlin_smoke.py`, `raise AssertionError(f"{label}: non-finite value: ...")`).
A throwaway probe (scratchpad `mc1_probe.py`, not committed) running `run_fixture` for each of the 24 fast-verifier fixtures in isolation
on the same generated module (float64) gave: 22 PASS and exactly two DIED:

    kv_nat_empty: DIED AssertionError kv_nat_empty eager Kh: non-finite value: [[-inf, -0.1510225757814367, ...
    dp_min_empty: DIED AssertionError dp_min_empty eager H: +inf pattern differs from Lean: [[-inf, 0.5, 3.09, ...

`dp_empty` PASSES (already a max-plus node, the mutant changes nothing). `dp_min_empty` dies because the mutant re-tags the min-plus
empty base as max-plus (slot 0 gets `-inf`, not `+inf`). `kv_nat_empty` is the ONLY killer among the REAL-sort fixtures (the point of the cycle).

## 5. Restore and confirm

    /usr/bin/git -C W checkout -- leanncd/experiments/jax_bridge/EvalPlanCodegen.lean
    bash W/leanncd/scripts/lake-build.sh W/leanncd JaxExperiment      -> exit 0, `Build completed successfully (8528 jobs)`, 48 s
    (regenerate as in step 3)                                         -> exit 0, `wrote 91 binary64 fixtures ... and 82 binary32 ...`
    (run as in step 4)                                                -> exit 0, last line `wall 78.7s`

`git status --short` afterwards: only ` M .claude/settings.json` (not ours) and `?? papers/min_plus_jax_files/`; `git diff --stat -- leanncd papers` is empty.

## Wall time and unavoidable builds

Mutated half: edit + build 54 s + regenerate 24 s + run 6 s = about 85 s. Restore half: build 48 s + regenerate about 25 s + run 79 s = about 150 s.
Unavoidable: the mutated `JaxExperiment` build and the regeneration (the mutant changes the emitter, so the fixtures must be re-emitted) and the mutated run.
The restore build, regeneration and run are the control that the tree is back to green.

## Ready-to-paste entry (MANUAL CYCLE, not run by mutation-manifest.sh)

    {
      "label": "MC1 MANUAL CYCLE (empty node tagged max-plus through the descriptor lookup: kv_nat_empty fixture, dp_min_empty)",
      "task": "MP",
      "file": "experiments/jax_bridge/EvalPlanCodegen.lean",
      "old": "  let tropical := TropicalDir.ofAlgebra? a.algebra\n",
      "new": "  let tropical := if a.terms.isEmpty then some TropicalDir.max else TropicalDir.ofAlgebra? a.algebra\n",
      "targets": ["JaxExperiment"],
      "expect": []
    }

NOTE: `expect` is empty on purpose. The mutated build is green, so no build-log text can prove the kill; the proof is the verifier's
`AssertionError: kv_nat_empty eager Kh: non-finite value:` (step 4). `mutation-manifest.sh` would report this entry as a SURVIVOR
(mutation-cycle.sh passes only if the mutated build fails), so do NOT put it in a manifest the tool runs; keep it as this manual cycle.
