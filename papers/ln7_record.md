# LN-7 authoring record (live plan: `docs/superpowers/plans/2026-12-26-ln7-jax-input-signatures.md`)

Base `91cfcac04`. Authoring dispatches: (a) explore + prototype (`papers/ln7_files/FINDINGS.md`, `observed.md`),
(b) the plan write-up from those artifacts, then two plan reviews (`papers/ln7_review_fidelity.md`,
`papers/ln7_review_soundness.md`), fix dispatch A (code, patches, manifests; `papers/ln7_files/FIX_A_REPORT.md`) and fix
dispatch B (plan and record text). Close-out of the executed slice is appended below by its controller.

## Authoring budgets (Rule 6, surfaced)

All turn and token figures are ESTIMATES from each dispatch's own count or usage line. The measured Rule 6 numbers come
from `python3 .claude/skills/slice-plan/token-report.py <session-id>`, which has not been run for authoring; run it at
close-out and replace this table. Authoring total against the ~50M target: not measured.

| Dispatch | Turns / tool calls (estimate) | Cap | Verdict |
|---|---|---|---|
| (a) explore + prototype | ~100 turns as reported by the agent (an earlier draft said ~95), 172 tool uses, ~227k subagent tokens | ~60 turns | BREACH. About 20 turns were waiting on the nonlinearity runner (should have been a background run with no polling) |
| (b) plan write-up | ~50 turns, 114 tool uses | 45 turns | BREACH (~5 turns): three re-reads of SKILL/script usage text, a regenerated patch set (T2 absorbed the hand-record hunk so the smoke stays green per commit), a J12 re-anchor that needed two mutant runs because the error line is the line after the anchored text (1094, not 1093) |
| review 1 (fidelity) | ~55 turns, 99 tool uses | 40 turns | BREACH (the brief said 40; an earlier draft of this record wrongly gave a cap of ~60) |
| review 2 (soundness) | ~48 turns, 61 tool uses | 40 turns | BREACH (same correction) |
| fix A (code, patches, manifests) | ~85 tool calls by its own count; its usage line reports 133 tool uses | 50 turns | BREACH on either count (both numbers reported) |
| fix B (plan and record text) | ~40 turns, 78 tool uses | 35 turns | BREACH (estimate); context stayed under ~150k |
| verification round (ran the plan's commands; 0 Critical, 0 Important, 9 Minor) | ~75 tool calls by its count; its usage line reports 98 | 40 turns | BREACH; context stayed under ~150k |

The nonlin runner takes about 25 minutes at base (baseline log wall clock 1504 s, 2026-12-23) and about 33 minutes on the
prototype with LN-7 (one run, FINDINGS); an earlier draft of this record said 25 for the prototype run.

## Verification table (slice-plan authoring checklist)

| Item | Evidence |
|---|---|
| Lean blocks compiled | No Lean block is embedded in the plan: code ships as patch T1. `lake-build.sh JaxEmit` green with T1-T3 applied (fix A: the affine runner's full 18,828-job `lake build` was green) |
| Post-edit forms re-verified | Final patches regenerated mechanically from three commits on base, applied in order onto base, resulting tree byte-identical to the final commit (fix A); sizes 227/63/126 lines (re-counted with `wc -l` in fix B) |
| Asserted values observed | Error texts, hash counts, live-manifest result, mutant failure lines are copied from runs (`observed.md`, `FIX_A_REPORT.md`) |
| Regression fixtures mutation-tested | Python M1-M11 (`ln7_mutations_python.json`, `--observe` then plain run, 11/11 killed, runtime restored), Lean L1-L5 (`ln7_mutations_post.json`, all PASS, control build exit 0), J12 re-anchor re-run (PASS at `1094:25`) |
| Index/locator/order fixtures distinguish readings | zero-node `(1,2)` vs `(2,)` (same element count), `(0,)` vs `(2,)` (empty buffer), permuted named bindings with distinct shapes (separates `input_slots` order from `required_inputs` order, M6), a transposed `(3,2)` vs `(2,3)` (M8), a Lean slot-not-position guard (inputs `[0, 2]`, shapes `[2,3]`, `[3]`; L4). The real-graph loop alone does NOT separate input 0 from input 1 (both `(2,)`). A reordered `inputSlots := #[2, 0]` fixture is unreachable (`checkPlan` requires ascending slots), so slot order equals position order for any legal plan |
| Pins in both precisions | binary32 record accepted at both entry points, refused on a wrong shape and on a binary64 call; binary64 record refuses a binary32 call; M5 covers `_STORAGE_DTYPES`, M11 a record that never compares storage. The smoke is float64-gated, so the binary32 cases are zero-node records |
| Pins red before | 5 of the 8 classified pins are red at base (three `ntRender` text guards, the `PlanRec.encode` guard, the named binary32 record guard); 3 stay green at base and are not used as before-checks (`f64OneNodeRaw` guard, retag guard, `ScanAffineEmitTest` (b) guard: their `.replace` is a no-op on base text). Observed by fix A. The slot-not-position guard (9th test guard: 7 re-pointed + 2 new) was not classified separately |
| Prose claims diffed | "reads from the plan's own tables": `lowerInputShapes` uses `c.raw.tensorSigs`/`c.storageKind` (patch T1); "Adapter already checks": FINDINGS (i) cites `InputBindingError`/`storageKindMismatch` (read by (a), not re-read here); "free at runtime / no jaxpr change": NOT observed, only argued by construction (the trace-time refusal under `jit` was observed); "pre-LN-7 record raises `KeyError`": true today but unpinned, so the plan and README say "not a supported input" |
| Paths `ls`-ed | fix B: every path the plan names exists (see Mechanical check below) |
| Inherited gap lists re-derived | live manifests run with all patches by fix A: `29 listed, 29 green, 0 failing` (the earlier "28 green, 1 failing" was before the re-anchor joined T1's patch); FINDINGS' "3 fail" corrected to 1 before that |
| Moved numbers value-grepped | `3907`, `input_slots`, `storage`, `input_shapes`, "arity" over `leanncd/AGENTS.md`, `jax_emit/README.md`, `refactor_program.md`, `08-jax-emission.md`: 3907 stays 3907; no doc describes the plan-level record keys; `08-jax-emission.md` is a history review. No `jax_emit/AGENTS.md` exists. The earlier claim that the `3907` grep over `leanncd/docs` hits only `refactor_program.md` history rows was false (it also hits `design_rules.md`, `getd_audit.md`, `h2_probes.md`, `plan_ir_design.md`, `lean_architecture_reassessment.md`); the value does not move, so none is edited |
| No `File.lean:NNN` in shipped text | the `1094:25` strings live only in the J12 live-manifest `expect` and `live-expects.json` (located-expect gate format), not in comments or docs |
| Sibling table | in the plan; fix B changed or added three cells (length mismatch closed, pre-LN-7 undefined, extra-name dtype note); copied into this file at close-out |
| Fixture donors named | T1 (slot guard: `ntPlainRaw`), T3 (zero-node: `empty`; named: P4; loop: `positionalGraph`) |
| Task boundaries | reviewer test stated in the plan; T2 absorbed the hand-built record so each commit leaves the smoke green |
| Risk table counts | T1: 7 re-pointed guards + 2 new, L1-L5. T3: 12 refusals + 7 accepted neighbours + real-graph loop (2 inputs), M1-M11. Re-derived by counting the patch text: re-pointed hunks, `expect_refusal(` calls in `check_input_signatures`, plain calls, manifest `label`s |
| Global constraints exact | error texts, key order, 8 hash lines (`numstat` 8/8), `golden check: EMPTY DIFF (3907 hashes)`, 29 manifests |
| Discoverability | no new file tree; README section `Input signatures` + AGENTS row |
| `identifier @ file` lists | each task header |
| AGENTS injection <= 3k | measured: Patterns 234 + Global Pitfalls 516 + Global Invariants 347 = 1,097 chars; file 12,385 chars total |
| Mutation manifests, `--check` | `mutation-manifest.sh --check` on `ln7_mutations_post.json` (5 entries); the Python manifest is run by `mutation_python_manifest.py` (no check mode), 11 entries |
| Live plan <= 800 lines | see Mechanical check below |
| Authoring as dispatches; patches apply in order | yes; sequential `git apply` of T1, T2, T3 onto base verified by fix A |
| Unreachable arm | `lowerInputShapes`'s `none` arm cannot be reached: `checkStepGraph` bounds every input slot against the slot count before a `CheckedEvalPlan` exists (`Adapter.lean` says the same of its own `tensorSigs.getD`). No pin; recorded in the plan's Design |

## Live manifests with all patches

`check-live-manifests.py <worktree>` on the final tree (T1+T2+T3): `29 listed, 29 green, 0 failing` (fix A). The single
anchor that moves is `papers/f32_jax_mutations_post.json` J12; its re-anchor (manifest + `leanncd/scripts/live-expects.json`)
ships inside the T1 patch. J12 re-run on the final tree: PASS, `error: jax_emit/EvalPlanCodegen.lean:1094:25: Type
mismatch` (the error is on the `aggregated := rfl` line after the mutated one, so 1094, not 1093). Other live anchors in
the touched Lean files exist (`BR-T2-*`/`JS-L-*` in `ScanAffineEmitTest.lean`, J10-J15/`JN-T1-*` in `EvalPlanCodegenTest.lean`);
they stay valid because every T1 edit above them is line-neutral and the net-added hunks are at end of file.

## Mutation observations (final tree, fix A)

Python (`--observe --control end`, then re-run without `--observe`: 11/11 killed, restored): M1 -> `AssertionError: zero-node same
element count`; M2 -> `binary32 call on a binary64 record`; M3 -> `zero-node same element count`; M4 -> `named zero-node same
element count`; M5 and M6 die by an uncaught exception from an accepted neighbour (the manifest quotes the raise line and
the traceback source line); M7 -> `named permuted bindings, wrong first input`; M8 -> `transposed shape`; M9 -> `named binary32
call on a binary64 record`; M10 -> the `fewer shapes than slots` refusal is missing (raise line quoted); M11 -> `binary64
call on a binary32 record`.
Lean (`--control end`, all PASS, control build exit 0): L1 9 guards; L2 4 (three `ntRender` + slot guard); L3 the named
binary32 guard; L4 the slot guard only; L5 the named binary32 guard only. Cost per run not recorded for the 5-mutant and
11-mutant manifests (earlier: Lean ~5 min for 3 mutants, Python ~3 min for 4).

## Not measured (stated, Rule 12)

- `check-live-manifests` on T1 alone (observed on the final T1+T2+T3 tree only; the gate reads Lean/manifest text, which
  T2/T3 do not touch). The slot-not-position guard is red at base (verification round), so six T1 pins are red at base.
- (Closed at execution: every runner, including nonlin and the corpus runner, ran on the final committed tree and exited 0;
  see the close-out section.) The corpus runner has no baseline log. Max-plus records are not covered by golden (its driver
  output is a stub of paths), so the max-plus runner is their only check.
- The runners at T2 (only the affine runner is run at T2; the others first see the runtime at T3).
- Whether `run_named` extra names are passed by any runner (the decision to park them rests on not having measured it).
- "No jaxpr change / free at runtime": argued by construction, not measured.
- `token-report.py` for any authoring dispatch (closed at execution: see the Rule 6 line below).

## Mechanical check (fix B, final)

Run by fix B on the final plan text: `rg -n "\.lean:[0-9]+"` hits only the J12 gate strings (T1 step 6 and the T1
mutation table), all `EvalPlanCodegen.lean:1094:25`, equal to `FIX_A_REPORT.md`. A grep for `DIFF: 0`, `6 re-pointed`,
`7 refusals`, `28 green`, `10 assertions`, `M1-M4`, `L1-L3` finds nothing in the plan (the plan's one hit for the
phrase "Each refusal has its accepted neighbour" is the T3 step that deletes it from the docstring). `ls` of every
source, script, runner, doc and skill path the plan names succeeds; the plan is 376 lines (limit ~800).

## Sibling table close-out and Rule 6 total

Cases x classes after the slice. R = required (refuses), F = forbidden by construction, **S = silently ignored**,
**U = undefined (not a supported input)**. Before -> after where it changes.

| site | shape | rank | dtype vs record | dtype vs arg | count | storage kind |
|---|---|---|---|---|---|---|
| `run_plan_positional` | S -> R | S -> R | S -> R | R (`_require_dtype`) | R (arity) | S -> R |
| `run_named` | S -> R | S -> R | S -> R | R | missing name R (`KeyError`, pinned in the follow-up); extra name S -> R (follow-up, `_require_named_inputs`); `required_inputs` not a one-to-one cover of `input_slots` S -> R (follow-up) | S -> R |
| record `input_shapes` vs `input_slots` length | n/a | n/a | n/a | n/a | S (zip truncates) -> R (length check, pin `fewer shapes than slots`; the longer-list direction uses the same `!=`, unpinned) | n/a |
| record from before LN-7 (no `storage`/`input_shapes`) | U -> R (follow-up: `ValueError` naming the missing key, pinned at both entry points) | U -> R | U -> R | R | R | U -> R |
| `_run_term` source flatten | cause; guarded upstream only | | n/a | n/a | n/a | n/a |
| `_run_term` empty-source branch | S -> R via the shape check (pins P2, P6) | | | | | |
| zero-node plan | S -> R | S -> R | S -> R | R | R | S -> R |
| scan captures / state inputs; scatter sources | n/a: internal slots derived from plan-level inputs | | | | | |
| `run_assign(node, store)`, `_run_scan_node` | **S (parked)** | **S** | **S** | R | n/a | **S** |
| logic / max-plus / nonlinearity runners | no entry of their own: call the two above | | | | | |
| einsum `forward(inputs)` (other emitter) | R already | R | **S (dtype not asserted; storage gated binary64-only)** | | | |
| `jax.jit` of either entry | R at trace time (pin `named under jit`) | | | | | |

Still silently ignored (parked, none introduced by this slice): header-less node records (trigger: a caller needs
signatures on a store). The einsum `forward` dtype item was dropped afterwards: the einsum lowering refuses binary32 by
design (`einsumStorageAdmitted`), so generated code never reaches the einsum runtime with float32. Closed by this slice: the
input-list length mismatch. Closed by the follow-up on the runtime guards: records from before LN-7, extra `run_named`
names, a `required_inputs` set that is not a one-to-one cover of `input_slots`, a repeated input slot in the named entry.

Parked additions from the whole-branch reviews and the follow-up review (each Minor, none blocking): a future `vmap`
over an entry point would see `BatchTracer.shape` without the batch axis, nothing vmaps an entry point today. The two
hand-edited-record gaps (positional entry with a repeated `input_slots`, so `[0, 0]` silently overwrote the first input;
`required_inputs` repeating a name across two slots) are closed, see the slot-hygiene section below.

Correction (measured during the follow-up): the branch review claimed a string `dtype` such as `"float32"` passes
`_require_dtype` and is then refused by `_require_signature`. It is not so: `"float32" in (jnp.float64, jnp.float32)` is
False, so `_require_dtype` already refuses a string with `ValueError: unsupported reference dtype`, before
`_require_signature` runs. There is no string-dtype gap and no item to park.

### Execution results (final committed tree, HEAD `a38a1dcc3` and the record commit)

- Branch commits on base `91cfcac04`: T1 `e557b97e`, T2 `7bf428661`, T3 `dc34819e5`, review follow-up `a38a1dcc3`
  (the smoke refuses a non-float64 PRECISION; `PlanRec` and `storageName` doc comments).
- T1: `JaxEmit` build green; `golden check: EMPTY DIFF (3907 hashes)`; `hashes.tsv` diff 8/8; `mutation-manifest.sh --control
  end` L1-L5 PASS, control build exit 0; J12 PASS at `EvalPlanCodegen.lean:1094:25`; `check-live-manifests.py`: 29 listed,
  29 green; `check-hygiene.py`: OK, none new. T1 step 1 (pins red before) was not re-run at execution; it was observed in
  fix A and the verification round.
- T2: `probe.py` printed the plan's exact texts; `run-evalplan-affine.sh` exit 0.
- T3: Python manifest M1-M11 all killed, runtime restored; Lean manifest `--check` OK (5 entries).
- Runners on the final tree, all exit 0: affine, affine32, scatter, logic, einsum, max-plus (`PASS max-plus32: 158 checked
  views, ...`), the full affine corpus (`corpus: source_cases=3832 eager_mismatches=0`), and nonlin (both precisions; `jit(grad)
  finite and non-trivial` printed for each).
- Controller `bash leanncd/scripts/full-build.sh` on the final tree (HEAD `a38a1dcc3`): ALL GREEN, exit 0 (hygiene PASS).
- Slice execution measured total: 85.3M cumulative input tokens for the whole session (`python3
  .claude/skills/slice-plan/token-report.py 37f75de6-700e-4283-8d26-1ca4b2236c77`, controller 17.3M, peak 235k, 105 turns);
  budget 175M; no overrun. Of that, the seven authoring dispatches (explore 18.6M, write-up 7.3M, two plan reviews
  3.9M + 6.9M, fix A 12.5M, fix B 5.4M, verification round 8.1M) are 62.7M against the ~50M authoring target: an
  overrun of about 12.7M before counting the controller's own authoring turns. Causes: the explore dispatch waited out the
  25-minute nonlin runner (118 turns, 18.6M) and every authoring dispatch exceeded its turn cap (Rule 6 breach, recorded
  in the dispatch table above). Execution proper (controller turns after the plan was verified, plus the two branch
  reviews at 4.2M + 1.0M) is the remainder, under 25M.
- Whole-branch reviews (read-only, two lenses): over-rejection 0 Critical / 0 Important / 3 Minor (every plan in the
  generated corpora checked, 0 mismatches); diff-vs-plan and pins 0 / 0 / 3 Minor (two fixed in `a38a1dcc3`, one parked).

### Follow-up on the runtime guards (branch `ln7-followup-guards`, base `20373f1cb`, Direct path, no plan document)

- Items: (1) a record without `storage`/`input_shapes` is refused with a `ValueError` naming the key (was a bare
  `KeyError`), once in `_require_signature`; (2) `run_named` refuses an extra input name and a `required_inputs` set that
  is not a one-to-one cover of `input_slots` (`_require_named_inputs`), and a repeated input slot; (3) the Lean and
  Python mutation manifests are registered in `live-manifests.txt` (family `jax`; 16 source pins added to
  `live-expects.json`; `check-live-manifests.py`: 31 listed, 31 green). The claimed string-`dtype` gap was measured and
  does not exist (see the correction above), so it was dropped.
- Pins: both keys at both entry points; extra name and swapped name (same count); omitted, foreign, doubly bound and
  duplicated slots; a same-count wrong slot and the missing-name `KeyError` were added after the diff review found a
  length-only cover mutant surviving. Python mutants M12-M21 (ten) all killed with `--control end`; M21 was added for the
  survivor, and the missing-name pin was checked by hand (a `ValueError` for a missing name placed after the extra-name
  check fails the pin as `ValueError: missing input` where `KeyError: 'B'` is expected). `--observe` was NOT used for the
  final manifest: it shortened the `expect` of several existing entries (dropped the traceback line), so the committed
  expects stay the two-line ones.
- Blast radius of the extra-name guard, measured: the diff review swept every `run_named` call site and checked every
  generated fixture (no extra names, one-to-one cover everywhere); on the final tree the fast runners, einsum, max-plus,
  the affine corpus (3832 cases, 0 eager mismatches) and nonlin (both precisions) all exit 0; `full-build.sh` ALL GREEN.
- Diff review of the follow-up: 0 Critical / 0 Important / 4 Minor (`papers/ln7_followup_review.md`): the length-only cover
  mutant (fixed: pin plus M21), the missing-name `KeyError` unpinned (fixed: pin), the positional duplicate-slot gap and a
  name repeated across slots (parked, hand-edited records only; closed by the slot-hygiene change below).

### Slot hygiene (branch `ln7-slot-hygiene`, base `8d25df909`, Direct path, no plan document)

- Items: (1) the repeated-`input_slots` check moved from `_require_named_inputs` into `_require_signature`, the one
  owner both entry points call, so the positional entry refuses `[0, 0]` too (commit `cac2815f7`); (2) `_require_named_inputs`
  refuses a name repeated across `required_inputs` slots, after the cover check and before the extra-name check
  (commit `55628b54d`).
- No measurement of generated records was needed: Lean already makes both unreachable from checked plans (strictly
  ascending, duplicate-free input slots in `Block.lean`; `checkBindings` refuses a repeated name and requires the slots to
  be a permutation in `Prepared.lean`), so the guards only mirror those invariants for hand-edited records.
- Pins (red first): `positional duplicated input slot` and `named repeated input name`; accepted neighbours are the
  zero-node `two` record and `permuted` (names A, B). The named `twice` pin still passes through the shared check. Python
  manifest: M19 retargeted to the new location (its first failing pin is now the positional one), M22 added (with the check
  off the repeat is caught late as a shape error `input A expected shape (3,), got (2,)`, so the pin tells the readings
  apart); 22 entries all killed, `--observe` not used.
- Controller checks on the final tree: affine, affine32, scatter, logic, einsum and max-plus runners exit 0;
  `check-live-manifests.py` 31 listed, 31 green.
