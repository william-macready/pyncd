# Final reuse and drift lens

## P3: stale renderer docstring

- File/function: `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`, `renderScatterNode` docstring.
- Evidence command: `rg -n -e '0 for both admitted real' -e 'folds each write with' leanncd/experiments/jax_bridge/EvalPlanCodegen.lean`.
- Observed output text: the docstring describes the scatter destination seed as `0 for both admitted real` and says it `folds each write with` addition.
- Contrasting evidence: `_run_scatter_node` obtains `reduce_op`/`reduce_id` from `_algebra`, seeds with `reduce_id`, and uses `reduce_op(acc[c], source[k])`. The gate now admits tropical scatter.
- Recommended remedy: describe the algebra-specific reduction identity/operator.
- Adjudication: no action in this execution. This is non-load-bearing documentation drift in a pre-existing, untouched docstring, not a runtime or gate defect. The updated bridge README, AGENTS nodes and slice record describe the actual behavior. The owner prohibits ad hoc tidying of patched files and, on this resume, any manifest rerun. Changing this manifest-input file would require the plan's targeted rebuild and affected-manifest reruns. Park a focused docstring correction for a later Direct change (about 0.5-1 dispatch plus required validation); no patch, source or expectation was edited.

## Step R rerun: PASS

- One `checkJaxScatterSupport` definition and one production call passing `.booleanReach`; renderer invokes that gate. The gate window has one shared policy call and no per-direction branch.
- Direction/algebra references in `Executable.lean` all occur outside the gate.
- `_run_node` and `_run_scatter_node` each call `_algebra(node, dtype)` once. The literal grep also matches the helper's definition; there are two call sites, not two folds or direction-specific branches.
- No direction-specific grep hit falls inside `_run_scatter_node`.
- One `for d in TropicalDir.all do` loop and one `(withDir d prog)` use.
- Exactly two corpus precision calls: `tropCorpus emit64`, `tropCorpus emit32`.
- No `minreduce` hit, per-direction program clone, per-direction table or duplicated helper.

## Documentation checks

All five requested docs otherwise match recorded evidence: 19/14 fixtures, 4+6 new mutants, Lean PASS 4/4, 6/6, 17/17, 8/8, 6/6, 8/8, and Python PASS 6/6, 16/16. Identifier checks succeeded; no numeric Lean locators in added text. Known historical attribution/count discrepancies and parked items were left as the plan requires.

## Review execution

No build, manifest run or repository edit. Reviewer reported no budget breach; tokens independently unmetered. The reviewer could not write to `/private/tmp`, so the executor persisted its inline finding and evidence on receipt, then added the adjudication above.
