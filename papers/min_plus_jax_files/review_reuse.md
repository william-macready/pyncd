## Findings

### B-1 — P3: Independent NumPy gradient models still duplicate max/min logic

**File/functions:** `leanncd/experiments/jax_bridge/evalplan_nonlin_smoke.py`, `dp_empty_pins` / `dp_min_empty_pins`; also `dp_grad_pins` / `dp_min_segment_pins`.

The prefix winner-count oracle is cloned with only `argmax` versus `argmin` changed. The segmented tie-freedom model likewise duplicates its recurrence, infinity seed, candidate ordering and gap calculation. These have real second call sites; sharing them would not compromise independence from the runtime.

**Evidence command:**
```text
rg -n 'np\.arg(max|min)\(inp\["W"\]' /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec/leanncd/experiments/jax_bridge/evalplan_nonlin_smoke.py
```

**Output:**
```text
3850:            ref[j, int(np.argmax(inp["W"][j, :t]))] += float(cw[j, t - 1])
4063:            ref[j, int(np.argmin(inp["W"][j, :t]))] += float(cw[j, t - 1])
```

Read windows also confirmed the mirrored segmented models around lines 3216–3234 and 3911–3924.

**Remedy:** Small direction-parameterized NumPy helpers for these two models, retaining fixture-specific assertions and tie-free checks. Do not replace either oracle with negated max outputs. The existing min value oracle independently evaluates `min`; its additional duality check is not a finding. The owner-fixed Lean program clones are excluded.

### B-2 — P3: Emitter support documentation retains max-only assumptions

**File/functions:** `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`, `JaxCodegenError.unsupportedScanState` documentation and `renderScanNode` docstring.

**Evidence command:**
```text
rg -n 'no direction starts at yet|each "zero" or "neg_inf"' /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec/leanncd/experiments/jax_bridge/EvalPlanCodegen.lean
```

**Output:**
```text
135:  -- `+inf` state, which no direction starts at yet, is refused), and a scan over other
```

Read window 929–939 additionally says accepted markers are only `zero`/`neg_inf` and describes initialization without `pos_inf`. This contradicts `TropicalDir.initValue` (`.min => .posInf`), `stateInitMarker`, and runtime `_STATE_INIT`.

**Remedy:** Describe positive-infinity initialization and all three admitted markers; remove the obsolete refusal example. Documentation-only issue, not an execution failure.

### B-3 — P3, pre-existing: Shipped prose still contains numeric Lean locators

**Files:** `leanncd/AGENTS.md`, `leanncd/docs/test_portfolio.md`.

**Evidence command:**
```text
rg -n '\.lean:[0-9]+' /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec/leanncd/AGENTS.md /Users/williammacready/code/python/pyncd/.claude/worktrees/min-plus-exec/leanncd/docs/test_portfolio.md
```

**Output includes:**
```text
AGENTS.md:373: … (`St.lean:269-270`) …
test_portfolio.md:679: … (`DSL/Ast.lean:25-31`) …
test_portfolio.md:773:2. **`DSL/Syntax.lean:140-145`** …
test_portfolio.md:778:4. **`DSL/Pipeline/Structural.lean:237`** …
```

These are prose, not manifest expectations or diagnostic messages. Base-commit blame confirms they predate this branch.

**Remedy:** Park an identifier-only documentation cleanup, approximately one Direct dispatch. It is not needed for min-plus execution; do not expand the immutable patch scope.

## Completion and budget — outside findings

Lens B complete: all 23 changed paths reviewed; G1–G3 and conditional revalidation evidence read. Current fixture/entry counts match `gates.md`; historical record evidence was not treated as executor measurements. No builds, tests, mutations or writes performed. No turn/context breach; cumulative token total unmeasured.

## Controller adjudications

### B-1: no action (a), parked

The duplicated fixture-specific analytic gradient/tie-freedom checks do not undermine the shared production descriptor/tables or the independently direction-selected NumPy value models. This is a reuse opportunity, not a soundness or executability failure. Extracting further test helpers is not required to execute the fixed patches and would expand the agreed scope. Parked, approximately one Direct dispatch for the two helper extractions if the owner wants them. No duality substitution or source change made.

### B-2: no action (a), parked

Accepted as stale inline documentation, not an execution failure. The actual emitter matches, production admission and runtime markers are correct and pass the targeted/full/mutation gates; the five designated published docs carry the min-plus support update. Further inline-comment edits are not necessary for execution and would touch a line-sensitive patched source file. Preserve the unmodified patch result rather than broaden this slice with documentation-only source edits. Parked, approximately one Direct dispatch for these comments with the required locator-aware revalidation. The stale comments remain; this review is adjudicated, not described as finding-free.

### B-3: no action (a), parked

Verified by the reviewer as pre-existing, unrelated numeric locators. They are not needed for the min-plus goal and are not introduced by this slice. No broad historical documentation cleanup within the immutable patch scope. Parked, approximately one Direct dispatch as suggested. No source, patch, manifest or expect edit made for any Lens B finding.
