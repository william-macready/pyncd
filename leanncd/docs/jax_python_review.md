# JAX Python: review and improvement list

Reviewed at `3960b79b2`, 2026-12-31, for clarity, maintainability and extensibility against the
[design rules](design_rules.md). The rules were written for Lean; their intent is applied to Python here.

**Status, 2027-01-02:** five tasks are done: the safety net with small runtime fixes, unknown record keys (R4 with
R10 and R11), the algebra change (R7 with R8, and V20), gradient floors (V6), and verifier consolidation (V15, V16,
V13 with the rest of V3). **Next: the move-only split** (section 4). The findings in Parts A and B are as written at
the review; section 4 lists which are fixed.

## 1. Scope

Lean never launches Python. It emits plan records (or, under `einsumOnly`, standalone `jnp.einsum` code), and one
module interprets the records: [`evalplan_affine_runtime.py`](../jax_emit/evalplan_affine_runtime.py) (940 lines).

- **Part A, the runtime.** Findings `R1`-`R16`. "RT:n" is line n of that file.
- **Part B, the verifiers and drivers** in `jax_emit/` that check the rendering (about 11,000 lines). Findings
  `V1`-`V22`. "Nonlin" is `evalplan_nonlin_smoke.py` (7,577 lines).
- **Excluded:** all Python outside `jax_emit/`, plus `smoke.py`, `scaling_probe.py` and `mutation_python_manifest*.py`.

Each finding carries a size (**S** local edit, **M** one module-wide change, **L** multi-step restructuring) and how
it was established:

| Mark | Meaning |
|---|---|
| **probe** | reproduced by running code |
| **read** | checked against the cited source |
| **reported** | found by a reviewer pass and not independently re-checked |
| **suspected** | plausible, not demonstrated |

## 2. Summary

**Runtime.** No wrong number was found on any record the Lean emitter can produce. One documented contract is broken
(`scatter_mode="fast"` inside a scan, R1). The weak part is everything around the numerical core: record validation is
spread across the executors, and some omissions when adding a feature are silent.

**Verifiers.** No circular oracle was found, and every fixture in the large verifier is checked today. There are,
however, several ways a run can pass while checking less than it says, and the large verifier is too big to review.

If only a few things are done:

| # | Change | Why | Size |
|---|---|---|---|
| R4 | Refuse unknown record keys | A new Lean key that Python does not read yet changes results with no error | M |
| R6 | End the function dispatch chains with `raise` | A listed function with no branch returns `None` | S |
| R1 | Forward `scatter_mode` into scans | The documented refusal and speed-up do not happen | S |
| V1, V2, V5 | Close three false passes | A skipped fixture, any-error refusals, an inverted self-test message | S |
| V3, V8 | Check fixture and output inventories | Coverage can shrink with a green run | S to M |
| V14 | Split the 7,577-line verifier | It cannot be reviewed whole | L |

## 3. What constrains any change

- **107 live Python mutation entries are anchored by exact source text:** 101 in the runtime (18 of them in
  `_run_term`), 4 in the max-plus verifier, 2 in nonlin. All anchors match today. Editing an anchored line means
  re-anchoring and re-running that entry.
- **33 of those entries quote verifier source in `expect`** (tracebacks print source lines). The quoted `raise` and
  `assert` statements and label formats must stay byte-identical, or the entries must be observed again.
- **No automatic gate judges this code.** `golden.sh` hashes Lean driver output only, and `full-build.sh` reports that
  the JAX runners were not run. A runtime change is judged by `jax_emit/run-all.sh` (nine runners), then
  `check-live-manifests.py` and `mutation_python_manifest.py` for each manifest whose anchors moved.
- **`check-hygiene.py` scans Lean only,** so none of the design rules is enforced on Python.

---

## Part A. The runtime

### A.1 Behaviour and contract gaps

**R1. `scatter_mode="fast"` is ignored inside a scan** · S · probe · B4
RT:657 calls `_run_scan_node(node, store, dtype)` without the mode. A max-plus scratch scatter inside a scan runs under
`"fast"` although the docstring (RT:67-69) and `jax_emit/README.md` say it raises. A real one gets no vectorised
`scatter-add`. Values are still correct, and no verifier looks inside scan blocks.
*Fix:* pass the mode through `_run_scan_node` and `_run_block`, positionally (a verifier replaces `_run_block` with a
function that takes no keywords). Add real and tropical scan pins. The alternative, refusing such plans, needs a
documented new refusal.

**R2. Out-of-range placement is checked on two of four scatter paths** · S · probe · A1, A2
Checked in fast mode (RT:498) and step blocks (RT:786), not in ordered mode at top level or in a base block. Index `9`
on a 4-cell destination silently drops the write; `-1` writes the last cell. Only reachable from a malformed record
(Lean refuses first). Gather tables (`safe_index`) are never range-checked.
*Fix:* one `_check_index` call in `_run_scatter_node` before the mode split; check `safe_index` with the factor checks.

**R3. A missing result becomes `None` or is dropped** · S · probe · B4
A `materialized` slot that no node wrote is returned as `None` (RT:938-939). `zip(dests, result)` (RT:879) is not
strict, so two states with one `dests` entry drop a state. Malformed records only.
*Fix:* `zip(..., strict=True)`, and raise on a `None` materialized slot.

**R13. `run_assign` accepts nodes it does not execute** · S · probe · B4
Given a scatter node it returns the unplaced source tensor; `context_pos` is ignored (RT:885-889).
*Fix:* refuse both. Separately, the max-plus verifier calls the private `_run_scan_node`, which skips `_require_dtype`;
see V20.

**R14. A tropical read with both a cast and a unary silently drops the cast** · S · probe · A1
The Boolean branch refuses the pair (RT:300); the tropical branch (RT:292-297) does not. Not emitted by Lean.
*Fix:* refuse it in the tropical branch, with a pin beside `bool_real_to_bool_unary`.

### A.2 Extensibility

**R4. Unknown record keys are ignored** · M · probe · B4, B6
Extra keys on a factor, an assignment, a pointwise node or the plan all run and return the unmodified result. Most Lean
features arrive as a new optional key (`unary`, `include`, `mask_context_rank`, `real_to_bool`, `step_extents`), so
this is the largest gap: Lean can be ahead of Python with no error.
*Fix:* one closed key table per record kind, checked where the record is first read. It also becomes Python's single
statement of the grammar that `PlanRec.lean` owns.

```python
_KEYS = {"assign": {"dest", "output_shape", "terms", "algebra", "semantics", "context_pos"}, ...}

def _known_keys(record, what):
    extra = record.keys() - _KEYS[what]
    if extra:
        raise ValueError(f"{what} record has unknown keys {sorted(extra)}")
```

Run it after the specific checks, whose messages are pinned. Check unknown keys only; missing keys already fail.

**R5. Validation is interleaved with execution and differs by block** · L · probe, read · B2, A1
RT:779-804 re-validates step nodes because a zero-step scan never executes them; the same facts are checked again when
the step is traced. The base block gets none of those checks (a scan nested in a base block runs). An unknown `unary`
name passes at zero steps, and `mask_context_rank: 7` is accepted on a one-axis scan. A new node kind needs checks in
up to three places.
*Fix:* one `_check_node(node, num_slots, extents)` pass over every top-level, base and step node before execution;
`_run_scan_node` keeps only the base block, table stacking and `lax.scan`. Keep message texts; with two faults the
first error reported may change (rule B7).

**R6. Function names and function bodies are two separate lists** · S · probe · B6, A2
`_NONLIN_FNS` (RT:532) lists names; `_pointwise` and `_axiswise` are `if` chains with no final `raise`. A name added to
the list only yields `None` (pointwise) or an unrelated `TypeError` (axiswise).
*Fix:* end both chains with `raise`. For `_apply_unary`, a dictionary also lets names be checked before execution.

**R7. The algebra is a positional 5-tuple, classified by function identity** · S to M · read · A3
"Boolean" is `algebra[0] is _ordered_min` (RT:277), "tropical" is `algebra[4]`, and the display name is found by
matching `row[1] is algebra[2]` (RT:294). A second algebra with the same factor op would be validated as Boolean.
*Fix:* a `NamedTuple` with `name`, `reads` (`"none" | "tropical" | "boolean"`) and the four operators;
`_check_factors` branches on `reads` with a final `raise`. Keep the local names used in `_run_term` so its anchors
survive, and keep scalar construction inside `_algebra`.

**R8. "An absent unary read is `f(0)`" is decided three times** · S · read · A1
`"unary" in f and not tropical` appears at RT:353 and RT:371, and nested at RT:381-385.
*Fix:* one predicate. Six mutation entries anchor on RT:353; do this together with R7.

**R9. The `slicer` callback returns two different things** · M · read · B3
It returns `(safe_index, mask)` for a read but `(None, table)` for an Iverson factor or a mask, and consumers index
`[1]`. Stacked tables are keyed by `id(record)`.
*Fix:* a `table(record, key)` lookup that works the same at top level and inside a step. Do it only with R5.

**R10. Record defaults are re-derived at each use** · S · read · A3
`kind` is read seven times, sometimes with the `"assign"` default and sometimes without; `tag` likewise.
*Fix:* `_kind(node)` and `_is_iverson(factor)`.

**R11. Facts about a dtype live in six places** · S · probe · A1
`_nonlin_const` gives any non-float32 dtype the binary64 literal (float16 silently returned `0.798`), and an unknown
`storage` raises a bare `KeyError` (RT:106-140, 272, 527).
*Fix:* derive `_DTYPES` from `_STORAGE_DTYPES`, raise a named error, and make `_nonlin_const` test both dtypes. A
per-dtype class is not justified for two dtypes.

### A.3 Clarity

**R12. False and historical comments** · S · read · D1, D4
- RT:338-340 and RT:435-437 say zero or empty reductions yield zeros; for tropical nodes they yield ∓∞.
- RT:396 "from 1.0", RT:415 "from 0.0", and the variables `ones` and `zero`, hold only for the real algebra.
- RT:683 "states start at zeros" is contradicted by `_STATE_INIT`; RT:67-69 overstates the fast-mode refusal (R1).
- History to remove: slice, task and wave references at RT:3-12, RT:242-243, RT:653.
- Outside the file: `jax_emit/README.md` still says scans are single-axis and real.

*Fix:* correct the statements, rename to `factor_ids` and `reduce_ids`, and shorten the module docstring to what the
module owns, its input grammar (pointing at `PlanRec.lean`) and its refusals.

**R15. Dead defaults** · S · read · B4
`_run_term` has one caller that passes every argument, yet falls back to `algebra or _algebra({}, dtype)` (RT:331),
which would silently mean "real". RT:457 and RT:469 share a message for two different faults.
*Fix:* make the parameters required and split the message.

**R16. `_row` exists for a form nothing emits** · S · read
It matches by `==` so a 0-d numpy string equals a tag; only one test and one mutant construct that.
*Decision needed:* drop the pin and use `dict.get`, or keep it and state the reason.

### A.4 What silently goes wrong when the language grows

A new Lean constructor is mostly a compile error on the Lean side. These are the Python omissions that do **not** fail
loudly.

| Adding | Silent if you forget | Fixed by |
|---|---|---|
| A step kind | zero-step metadata checks; producer tracking in `_run_nodes` (NaN gradient) | R5 |
| An algebra | `_check_factors` takes the real branch; `_run_term`'s `tropical` tests. On the Lean side `semiringOf` falls back to `.real` | R7, R8 |
| A nonlinearity | missing `_pointwise` branch returns `None` | R6 |
| A factor type | slot check for step factors (RT:803) | R5 |
| A key on an existing record | everything | R4 |
| A dtype | `_nonlin_const` uses rounded constants; verifier tolerance `else` arms mean float32 | R11 |

The `semiringOf` fallback is Lean code in `EvalPlanCodegen.lean` and is a rule B6 item of its own.

---

## Part B. Verifiers and drivers

### B.1 Ways a run can pass while checking less than it says

**V1. A fixture of unknown `kind` is never run** · S · probe · B6
`evalplan_affine_smoke.py:301-317` splits fixtures into three kinds and counts only those. An extra fixture of another
kind is skipped and the run prints "eager + jit bit-identical to Dense for every fixture".
*Fix:* dispatch through a dict over all fixtures; keep the counts.

**V2. Six max-plus refusals accept any `ValueError`** · S · read · E1
`evalplan_maxplus_smoke.py:602` is `assert unknown_reason.get(name, "") in str(error)`, and `""` is in every string.
*Fix:* require `set(unknown_reason)` to equal the case names, index directly, and add the six messages.

**V3. No fixture inventory check in nonlin, scatter or affine32** · S to M · reported · B6, E5
They print a count and assert nothing. In nonlin, 11 binary64 and 6 binary32 fixtures could disappear from the
generator unnoticed. Nothing checks that a new `*_pins` function is called from `main`. `golden.sh` would show a
generator change, but the verifier would not.
*Fix:* compare fixture names with an expected set and collect pins through a registry. Good models already exist in the
logic and einsum verifiers.

**V4. `assert` checks vanish under `-O` or `PYTHONOPTIMIZE`, and PASS still prints** · S · probe · E5
About 1,180 bare asserts, 956 of them in nonlin. No current runner sets the flag.
*Fix:* refuse to start when `not __debug__`. Do not convert the asserts.

**V5. The affine corpus mutation switches can report success wrongly** · S · read · B4
`JAX_CORPUS_LAST_ONLY=1` compares only each case's last output and still prints the full pass line. With
`JAX_CORPUS_CORRUPT_EARLIER=1`, a detected corruption raises early, so "full comparison detected" is printed only when
it was **missed** (`evalplan_affine_corpus.py:163-173, 231-234`).
*Fix:* refuse `LAST_ONLY` alone; when corrupting, assert the expected mismatch count and print no pass line.

**V6. Finite-difference floors have drifted to `> 0`** · S to measure, M to unify · read · A2
About 20 copies of the central-difference block. The non-triviality floor is `1e-2` in some, `1e-3` in others and
`abs(dot) > 0` in nine. With an absolute error measure, a nearly dead input passes. Whether any check is vacuous today
was not measured.
*Fix:* print the smallest `dot` at those sites, then use one `directional_fd(..., floor=1e-3)` with explicit
exceptions. Keep random draw order.

**V7. Wrong-length data is replaced with zeros** · S · read · B4
`evalplan_affine_smoke.py:45-55`. The other two copies of `reconstruct` raise.
*Fix:* keep the strict behaviour and make any zero tensor explicit in the fixture.

**V8. Missing or extra outputs are not noticed** · S · read · B6
Nonlin loops over `f["expected"]` only (`:445`), as do affine, affine32, corpus and scatter. An export dropped in Lean
passes. The einsum and logic verifiers do compare key sets.
*Fix:* a shared `require_outputs` asserting non-empty, equal key sets.

**V9. Loops over name patterns can be empty** · S · read · B6
`evalplan_scatter_smoke.py:242-245` prints "tropical signed zero pinned" even if no name matches. Also line 163, and
unchecked `zip`s in the max-plus verifier. Not vacuous today.
*Fix:* assert the number of matches; `zip(..., strict=True)`.

**V10. Cached and partial runs look like full ones** · M · read · D4
The max-plus bundle only points at files under `--out-dir`, which can vanish. `--checked-only` skips the logic leg and
still prints PASS. Generated modules carry no stamp of their Lean source. Runners use different output names from the
mutation tool, so some entries need hand-made files or links.
*Fix:* write bundle members beside the bundle, label partial runs, stamp and check a source hash (needs one marked
golden recapture), and use one naming rule.

**V11. The "no step ran" check could stop observing** · S · suspected
Nonlin `_zero_scan_checks` (`:5237`) patches the private `rt._run_block` and does not assert the patch was ever called.
*Fix:* count calls and require the outer one.

**V12. Curated feature coverage is declared by hand** · S to M · reported · A3
`evalplan_affine_corpus.py:47-57` credits features from a table. No wrong entry was looked for.
*Fix:* emit the feature mask from the Lean driver.

### B.2 Structure and duplication

**V13. Fixture facts are spread over name lists, prefixes and label strings** · M · reported · A3, B6
`TRANSFORMER_FIXTURES` now also holds CNN, RNN, KV and graph fixtures; several more lists and name-prefix tests exist,
and `require_close` decides what to check by parsing its own label. Adding a fixture can touch about ten places.
*Fix:* one traits table, which also serves as the V3 inventory:

```python
@dataclass(frozen=True)
class Traits:
    exact_relu: bool = True
    tol: str = "default"
    inf: int = 0                          # -1, 0, +1: infinities allowed in outputs
    nan_outputs: frozenset = frozenset()
    keep: bool = False                    # retain eager and jit results for pins
    f32: bool = True
```

**V14. Nonlin cannot be reviewed whole** · L · read · A1, C1
74 pin functions, 52 NumPy models, and a `main` of about 650 lines with about 100 inline asserts.
*Fix:* first turn the inline checks into pin functions, then move code into flat sibling modules (not a package:
`mutation-impact.py` resolves only `jax_emit/<name>.py`):

| Module | Contents |
|---|---|
| `verify_common.py` | precision setup, module loading, strict decoding, bit and output comparison, refusal helper, inventory check, `__debug__` guard |
| `nonlin_harness.py` | traits, tolerances, `require_close`, `run_fixture`, shared pin helpers, pin registry |
| `nonlin_models.py` | the NumPy models; NumPy only, **never** the runtime, which makes oracle independence an import rule |
| `nonlin_pins_{attention,conv,recurrent,kv,dp,graph,runtime}.py` | pins by model family |
| `evalplan_nonlin_smoke.py` | arguments, configuration, run everything, inventory, summary |

Move only; no logic changes in the same commit. Check that stdout in both precisions is identical and every live
mutation is still killed. Only 2 of 107 entries need their `file` field changed.

**V15. Helpers are copied between verifiers and have drifted** · M · read · A2
Module loading, bit decoding, bit comparison and refusal checks each exist in several copies; V1, V2, V7 and V8 are drift
between them. Two verifiers import another verifier to get helpers.
*Fix:* `verify_common.py`. The two `require_close` functions have different tolerance rules: rename, do not merge.

**V16. Repetition inside nonlin** · M · reported · A2
A nested `scaled(a, b)` is redefined many times although `scaled_gap` exists; the Lean/eager/jit view dictionary is
rebuilt about ten times. Stdout must stay byte-identical.

**V17. The max-plus `verify` function is about 730 lines** · M · reported
Split into value, scan, gradient, refusal and logic checks (one refusal function also fixes V2). Several report fields
are literal `True`; derive or remove them.

**V18. Import-time side effects** · M · read · C1
Nonlin and scatter read `sys.argv` and set x64 at import; the fast runners depend on it. Fix with the split.

**V19. The two fast runners are near-copies with hand-kept lists** · S to M · reported
Add `--only <group>` to the main verifier; keep both file names, which 18 live mutation entries use.

**V20. Verifiers reach into private runtime names** · S · read · A1
`_run_block`, `_run_scan_node`, `_algebra`, `_ordered_min`, `_ordered_max`, `_ordered_add`.
*Fix:* declare these a supported test surface, or add public entry points. Settle this before R5 or R7.

**V21. History and stale counts in comments** · S · reported · D1
Record-section references in max-plus, numbered items in `evalplan_smoke.py`, an always-empty `JIT_SKIP` in scatter,
and driver counts in `full-build.sh` and the README that disagree with `check-lean-drivers.sh`.

**V22. No command runs all the verifiers** · S to M · reported · E5
*Fix:* a `run-all.sh` that prints PASS, FAIL or NOT RUN per runner and fails unless all pass.

---

## 4. Suggested order

### Done: safety net and small runtime fixes

All nine runners passed on unchanged code before the work and on the final code after it. No Lean file changed.

| Part | Items |
|---|---|
| Run-all command | V22: `jax_emit/run-all.sh` |
| False passes | V1, V2, V4, V5, V7, V8 (in part, below), V9 |
| Inventories | V3 in part: fixture names in scatter and affine32, a count per precision in nonlin |
| Small verifier items | V11; V6 measured only |
| Runtime | R1, R2, R3, R6, R12, R13, R14, R15 |

**One behaviour change to know about:** under `scatter_mode="fast"`, a max-plus, min-plus or Boolean scatter inside a
scan is now refused, as it already was at top level. It used to run ordered.

### Done: unknown record keys

All nine runners passed on the changed runtime (only a docstring in it changed afterwards), and no Lean file
changed.

| Item | What it does now |
|---|---|
| R4 | `_KEYS` lists the keys of every record kind, and any other key is refused. That holds in a scan step block with no step to run |
| R10 | `_kind` and `_is_iverson` own the two defaults. `_check_factors` still reads the tag itself, to refuse an unknown one |
| R11 | `_DTYPES` derives from `_STORAGE_DTYPES`; an unknown `storage`, and a constant for an unknown dtype, raise `ValueError` |

**Behaviour changes to know about:**

- A record with an extra key used to run and now raises. This includes `context_pos` on a `pointwise` or `axiswise`
  node, which was ignored.
- A new Lean record key now needs an entry in `_KEYS` as well as the code that reads it.

Each new refusal is pinned in `evalplan_affine_smoke.py` by a legal plan holding every record kind, which gets a stray
key in each of its records in turn, with and without scan steps. The hand mutants are listed in the commit message.
One live mutant, `ln7` M5, was moved to the storage comparison: the derived `_DTYPES` made its old edit fail earlier.

### Done: the algebra change

| Item | What it does now |
|---|---|
| V20 | Settled: the private names the verifiers use are a declared test surface, listed in one comment at the top of the runtime. No public entry points were added |
| R7 | `_algebra` returns an `_Algebra` named tuple. `_check_factors` branches on its `reads` rule and refuses one it does not know, so a second algebra with the Boolean factor op is not validated as Boolean |
| R8 | `_absent_is_f0` is the one statement of when an absent inline-unary read is `f(0)` |

No behaviour changed: no input is newly refused, and no Lean file changed. All nine runners passed (only comments and
docstrings in the runtime changed afterwards).

Six `guard_select` mutants were re-anchored on `_absent_is_f0`, and two parked `jax_boolean_reach` mutants, which
indexed the old tuple, now name the field. The 26 live Python mutants whose text touches this code, and two new ones
on the predicate, were all killed.

### Done: gradient floors

The nonlin verifier passed in both precisions before and after the change. Apart from the one line the new self-test
prints, its output is identical, so every reported `|dot|` range and error is unchanged. No Lean file and no runtime
file changed.

| Item | What it does now |
|---|---|
| V6 | `directional_fd` is the one central-difference check, called from all 21 sites. `\|dot\|` must exceed `1e-3`; the three sites that already required `1e-2` still do. Nine sites had required only `> 0` |
| New false pass, fixed | Sites fold errors with `max`, and `max(0.0, nan)` is `0.0`, so a NaN difference passed where finiteness was not checked. The helper refuses a non-finite difference or `dot` |

`directional_fd_selftest` runs first: a `dot` under the floor, a non-finite loss and an infinite gradient are each
refused, a right gradient passes, and a wrong gradient in a second view is reported. Seven hand mutants of the helper
are caught by it. Of the 68 live mutants that run a nonlin verifier, 67 were killed with their expected messages; the
other is the first row below.

### Done: verifier consolidation

All nine runners passed on the final code. No Lean file and no runtime file changed. Apart from one renamed canary
line in nonlin, one new self-test line in affine and timings, the verifiers print what they printed before.

| Item | What it does now |
|---|---|
| V15 | `verify_common.py` (was `verifier_checks.py`) holds module loading, strict decoding, bit comparison, the refusal check, and the inventory and output checks. The two `require_close` functions are now `require_lean_close` and `require_scale_close` |
| V13, V3 | Nonlin states each fixture's traits in one `FIXTURES` table, which is also its inventory by name. Affine checks its hand fixtures by name. Nonlin's `main` fails if a `*_pins` function was never called |
| V16 | One `scaled_gap` and one `views_of` replace the nested copies |

The einsum corpus verifier now sets x64 itself; before, that came from importing the affine corpus verifier. Oracles
did not move. The shared helpers are pinned by a self-test in `evalplan_affine_smoke.py`. Hand mutants of the
helpers, the traits table and the pin check were all killed; they are listed in the commit message. Four live
manifest `expect` strings were updated to the moved or renamed messages.

### Left open by these tasks

| Gap | Where it belongs |
|---|---|
| Live mutant `R2` of `min_plus_jax_mutations_python.json` (the `pos_inf` state init made `-inf`) survives, with or without the gradient-floor change, across all 24 fixtures of the fast runner it names. The full verifier was not tried with it, and why it survives was not investigated | V3, mutation tooling |
| `_run_scatter_node` refuses `"fast"` by comparing the tag with `"real"`, so a new algebra is refused there until someone decides otherwise. No wrong result follows | R7 |
| An output that Lean stops exporting still passes in affine and scatter: `expected` is built from the same names | V8 |
| The max-plus verifier checks its fixtures by count, so one replaced by another can pass | V3 |
| Pins still branch on fixture-name prefixes and suffixes inside their own loops | V13 |
| Four live `MAX-AD-approximate_max*` entries of `jax_maxplus_grad_mutations_python.json` are killed, but by an earlier CTC fixture comparison, not by the `point_forward` pin their `expect` names. This predates the consolidation | mutation tooling |
| Nonlin's `zip`s were not checked for short inputs | V9 |
| A `mask_context_rank` other than the scan's axis count is accepted and runs as rank 1; Lean refuses it | R5 |
| An unknown `unary` or `fn` is accepted when the extent it would apply to is empty; a non-real scatter in a zero-step scan is not refused under `"fast"` | R5 |
| `unary` names are not checked before execution | R6 |
| A top-level `safe_index` or `mask` of the wrong size has no explicit check (not probed) | R5 |
| `run_plan_positional` can still return `None` for a slot nothing wrote | R3 |
| No refusal case reaches the runtime's `unknown scan semantics` guard: the case named for it is refused earlier | V2 |
| `tropical()` in the scatter verifier looks at top-level nodes only | V9 |
| The affine32 stride default, 100, is written in the runner, the Lean driver and the verifier | V15 |
| The mutants that killed the new pins are recorded in commit messages, not in a manifest, so nothing replays them | mutation tooling |
| Entry `JS-T6-09` in a parked scatter manifest quotes a removed line | parked manifests |

### Next step: move-only split

V14 with V18, which the table under V14 lays out. No logic changes in the same commit.

- Stdout in both precisions stays identical and every live mutation is still killed. Mutation manifests name a `file`
  and quote verifier source in `old` and `expect`, so moved lines need their entries updated.
- `track_pin_calls` sees only the `*_pins` functions of the module it is in. It has to cover the sibling modules, or a
  moved pin that `main` never calls goes unnoticed.
- `verify_common.py` already holds everything V14 lists for it except precision setup.

The `semiringOf` fallback to `.real` in `EvalPlanCodegen.lean` (A.4) is still open. It is a Lean change under design
rule B6, separate from this list.

### Later tasks

1. **After the split:** V17 and V19.
2. **Only when needed:** R5 (with R9) just before the next feature that adds a node kind or a per-step table.

V10, V12, V21 and R16 can go anywhere.

## 5. Do not change

These look redundant or odd and are load-bearing.

**Runtime**
- Sequential `fori_loop` folds for factors, reductions, terms, scatter and rows: they reproduce Lean's left-fold order.
- The term fold stays separate from the reduction fold: a bare `A[i]` term is added once, not once per reduction index.
- `_ordered_max`, `_ordered_min` and relu written with `where`: `jnp.maximum` has different tie and NaN rules.
- `_ordered_add` and its custom gradient rule, which preserve IEEE signed zero.
- `_is_true` reading bits: XLA compares a subnormal equal to zero.
- The two guard selects in `_run_term`, the `1` fed to a discarded unary, the double `where` in `_axiswise`, and the
  re-evaluation of a masked step's producer: all keep NaN out of gradients.
- Refusing a second write to a slot; `step_count` alongside `step_extents`.
- Binary32 constants as bit patterns; no `jnp` scalars at module level.
- The runtime's own re-check of Lean's output (rule A4). R5 moves checks; it must not delete them.
- `jit` turning `0 + (-0)` into `-0` is a known, pinned XLA divergence.

**Verifiers**
- Independent oracles that resemble each other or the runtime. Never deduplicate an oracle with what it checks.
- The standard-library-only oracles in the logic verifier.
- Tolerance self-tests, wrong-model comparisons and non-vacuity gaps.
- The exact expected-divergence set in affine32, and one process per precision.
- Message texts quoted by mutation manifests.

## 6. Limits of this review

- No Lean build, full runner or mutation manifest was run. Effects on mutation anchors come from text matching.
- About 4,000 lines of nonlin were covered only by syntax-tree census and search, not read. A hand model there that
  copies the runtime's structure would not have been noticed.
- Only part of `EvalPlanNonlinSmoke.lean` was read, and Lean sites outside `jax_emit/` and `Executable.lean` were not
  listed for the extension cases in A.4.
- A hand-built record in which a masked softmax reads a `gelu` output gives a NaN gradient. This fits the documented
  limit that a mask guards only the assignment producing its input; whether Lean can emit that shape was not checked.
- Eager calls recompile their loops on every call (4 compilations per call on a small plan). This may explain much of
  the eager corpus runtime, which was not measured.
- `live-manifests.txt` says the parked manifests hold 9 stale entries; a reviewer count found 21.
