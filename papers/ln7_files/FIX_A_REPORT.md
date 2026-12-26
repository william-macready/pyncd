# LN-7 fix dispatch A (code, pins, patches, manifests): report

Base 91cfcac04. Final patches regenerated mechanically from three commits on base (T1/T2/T3 final), verified to apply in
order onto base (`git apply` of all three, resulting tree byte-identical to the final commit), then `reset --hard` to base.

## Final patches

| file | lines | sha256 |
|---|---|---|
| task1-lean-record-signatures.patch | 227 | cf30a3439600a3f36948ac5b468234f16c5534b64def2c5c22f5e5772f036405 |
| task2-runtime-assert.patch | 63 | abe6a5f238a64b582261d90c8993fdace4182f52c0f5c979f5e867e5770e9c24 |
| task3-pins.patch | 126 | 57f132720c4e88c943865675b4cf6afe41f2f82566b8abd555946acbb225f7fb |

T1 = Lean production + Lean tests + hashes.tsv + live-expects.json + `papers/f32_jax_mutations_post.json` (unchanged content
vs the shipped T1 apart from the test file). T2 = runtime (`_require_signature` now also refuses `len(input_slots) !=
len(input_shapes)`) + the `empty` record in the smoke. T3 = smoke pins only. Manifests (`ln7_mutations_post.json`,
`ln7_mutations_python.json`) are edited in place under `papers/ln7_files/` (untracked, not in a patch).

## Final counts (for the plan text)

- T1: **7** re-pointed guards (3 `ntRender` text, retag guard, `f64OneNodeRaw` guard, `PlanRec.encode` literal guard,
  `ScanAffineEmitTest` (b) guard); **2** new `#guard`s at end of `EvalPlanCodegenTest.lean` (named f32 record pins the
  full `"storage": "float32", "input_shapes": [[2]], "required_inputs"`; slot-not-position guard). Mutation cycles: 5 (L1-L5).
- T3 `check_input_signatures`: **12** explicit `expect_refusal`s, **7** accepted neighbours (plain calls that must not
  raise), + the real-graph loop (1 refusal per input, 2 inputs, so 14 refusal executions). "Each refusal has its
  accepted neighbour on the line above" is NOT true as written; drop it. Mutation cycles: 11 (M1-M11).
- T2 fixtures: 1 refusal added (length mismatch, pinned in T3: `fewer shapes than slots`), still 0 fixtures in T2 itself.
- Golden: T1's hashes.tsv changes **8** lines (`git diff --numstat`: 8/8); `golden.sh check` on the final set prints
  `golden check: EMPTY DIFF (3907 hashes)` (148.8 s wall). The patched baseline is therefore correct; no recapture needed.

## IMPORTANT deviation found while building the slot pin (plan text must change)

`checkPlan` requires input slots strictly ascending (`PlanError.inputSlotsNotOrdered`) and every non-input slot must be
written, so the requested `inputSlots := #[2, 0]` fixture is unreachable. The guard uses `inputSlots := #[0, 2]`: slot 0
`[2, 3]`, slot 1 (written slot between them) `[2, 3]`, slot 2 `[3]`; expected text
`"input_slots": [0, 2], "storage": "float64", "input_shapes": [[2, 3], [3]]`. A position-reading mutant yields
`[[2, 3], [2, 3]]`, so it still separates slot from position. Consequence: "slot order" == "position order" for any legal
plan; the plan's phrase "in `input_slots` order" stays true but a reordering mutant is not a distinct, reachable case.

## Manifest entries (observed; all PASS, `--control end`, control build exit 0)

`ln7_mutations_post.json` (Lean; `expect` strings are `File.lean:LINE:0: Expression`, lines in the T1+T2+T3 final tree):
- L1 storageName arms swapped: 9 guards: ScanAffineEmitTest 247, EvalPlanCodegenTest 1078, 1412, 1417, 1421, 1425, 1901, 1908, 1916.
- L2 positional lowerer `inputShapes := #[]`: 1412, 1417, 1421, 1916 (three `ntRender` + slot guard).
- L3 named lowerer `inputShapes := #[]`: 1908 (f32 named guard).
- L4 NEW `lowerInputShapes` reads by position (`inputSlots.zipIdx.mapM fun (_, slot) =>`): 1916 only (slot guard).
- L5 NEW named lowerer `inputShapes := #[#[]]` (wrong shape content; kills I3): 1908 only.
Failure text of each pin: `error: jax_emit/EvalPlanCodegenTest.lean:<N>:0: Expression ... did not evaluate to `true``.

`ln7_mutations_python.json` (`--observe --control end`, then re-run without `--observe`: 11/11 killed, restored):
- M1-M4 unchanged (expects as before: `AssertionError: zero-node same element count`, `binary32 call on a binary64 record`,
  `zero-node same element count` (M3), `named zero-node same element count`).
- M5 `_STORAGE_DTYPES["float32"]` = float64: killed by the binary32 accepted neighbour (uncaught `TypeError` at the
  raise line + traceback line `rt.run_plan_positional({**two, "storage": "float32"}, [f32(2)], dtype=jnp.float32)`).
- M6 shapes paired with `required_inputs` order: killed by the permuted-bindings accepted neighbour (false rejection;
  expect = raise line + traceback line `rt.run_named(permuted, {"A": f64(2), "B": f64(3)})`).
- M7 `run_named` checks only first bound input: `AssertionError: named permuted bindings, wrong first input`.
- M8 sorted-dims compare: `AssertionError: transposed shape`.
- M9 `run_named` passes the record's own storage as dtype: `AssertionError: named binary32 call on a binary64 record`.
- M10 length check off: expect = `expect_refusal(ValueError, "plan has 2 input slots but 1 input shapes", "fewer shapes ...` line.
- M11 float32 record never compares storage: killed by `binary64 call on a binary32 record`.
M5/M6 die by an uncaught exception from an accepted neighbour, not by an `AssertionError` label (the runner records the
raise line); I added the traceback source line as a second `expect` so an unrelated earlier failure cannot satisfy them.

## Item 5: pins red at base (apply only the T1 `*Test.lean` hunks at base, `lake-build.sh JaxEmit`, observed)

RED (5): the three `ntRender` text guards (base lines 1412, 1417, 1421), the `PlanRec.encode` guard (compile error: `storage`/
`inputShapes` are not fields of `PlanRec`, 1901/1902), and the new f32 named-record guard (1908).
GREEN at base (3): the `f64OneNodeRaw` guard, the `ntRender` retag guard, `ScanAffineEmitTest` (b) guard (the `.replace` is
a no-op because base text has no `"float64"` token). I dropped the claim rather than change them: plan step 1 should say
"5 pins red, 3 weakened guards stay green at base; STOP if the 5 are not red". (ScanAffineEmitTest built green at base.)

## Item 4: affine corpus runner

`run-evalplan-affine-corpus.sh` on the final tree: exit 0, 688.2 s wall (eager 641.7 s). Last lines: `corpus:
source_cases=3832 eager_mismatches=0 ... jit_cases=65`, `full Wave C affine corpus -> ordered JAX reference -> Dense
agreement passed`. It has NO baseline log; expectation for T3: exit 0 and that last line. Run in the BACKGROUND (~11.5 min).

## Item 6 results (final tree = T1+T2+T3 final)

- `check-live-manifests.py <worktree>`: `29 listed, 29 green, 0 failing` (J12 expect unchanged by this dispatch; no
  `--update-expects` run). J12 OBSERVED by `mutation-manifest.sh ... f32_jax_mutations_post.json J12`: PASS,
  `error: jax_emit/EvalPlanCodegen.lean:1094:25: Type mismatch`. Final J12 line = `EvalPlanCodegen.lean:1094:25`.
- `golden.sh check`: `EMPTY DIFF (3907 hashes)`, 148.8 s. hashes.tsv diff vs base: 8 lines.
- `check-hygiene.py`: `hygiene OK: 161 baselined hits in 62 (rule, file) pairs, none new`.
- Runners (primary venv symlink, exit 0 all): affine 57.5 s (printed the new `input signatures:` line); affine32 64.8 s
  (56 binary32 fixtures, 160 checks); scatter 57.1 s; logic 31.3 s; corpus 688.2 s. Not run here: maxplus, einsum
  `run-evalplan.sh`, nonlin (~33 min), per task scope. The affine run included a full 18,828-job `lake build` (green).

## Not done / parked

- Pre-LN-7 records lacking `"storage"`/`"input_shapes"` still raise bare `KeyError` (parked, ~0.5 dispatch; no pin, so the
  README's "raises `KeyError`" is an unpinned statement: say "undefined" or park a pin).
- `.claude/settings.json` was shown modified in the initial gitStatus; my `git reset --hard 91cfcac04` (the requested end
  state) reverted it. If that modification mattered, it needs restoring from the owner's copy.
- Lean slot-order is unreachable (see deviation above); no `#[2, 0]` guard exists.

## Edits to FINDINGS.md / observed.md

- observed.md "Pins in the committed smoke": counts changed to 12 refusals + 7 neighbours + loop.
- FINDINGS.md "Task split": added bracketed "superseded by the fix dispatch" notes for the T1 counts (7 re-pointed, 2 new
  guards, L1-L5) and the T3 counts (12/7/loop, M1-M11).
