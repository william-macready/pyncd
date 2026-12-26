# LN-7 verification round (fix A + fix B) — findings

(Appended as I go; severity Critical/Important/Minor. Worktree base 91cfcac04.)

## Check 1: original findings closed?
Fidelity: F1 baseline-log compare -> CLOSED (T3 step 3 table compares only named lines; all 14 cited strings exist in
`.cache/baseline/*.log`, last-line claims true: affine 712, affine32 708, scatter 125, logic 96, einsum 111, maxplus 52,
nonlin 2072). F2 golden string -> CLOSED (T1 step 4 prints EMPTY DIFF). F3 slot-vs-position -> CLOSED in substance
(slot guard `#[0,2]` + permuted-binding Python pins; deviation from `#[2,0]` stated and correct). F4 corpus runner -> CLOSED
(row in T3 step 3). F5 both precisions -> CLOSED (binary32 neighbours, M5, M11). F6 counts -> CLOSED (7+2, 12/7: recounted
in patches). F7 -> CLOSED (5 red observed by me, below). F8 -> CLOSED. F9 -> CLOSED. F10 -> CLOSED (README anchor exists once
at README:226; AGENTS row exists at :94; fix-guide row exists at :47). F11 -> mostly CLOSED (see V3, V4). F12 unreachable arm
-> CLOSED (argument verified: `EvalPlan.lean:112/166` n = tensorSigs.size, `Block.lean:135-137` bounds every input slot).
Soundness: I1 CLOSED (slot guard, L4), I2 CLOSED (M6-M9, permuted record, transposed, named storage), I3 CLOSED (L5, full
`[[2]]` substring), M-a CLOSED (README paragraph + Global constraints), M-b / fourth cell CLOSED (length check, pin, M10,
sibling-table row), M-c CLOSED (wording "not a supported input"/undefined, Parked 6), M-d CLOSED-ish (plan Decisions 2 notes
extra-value dtype check; the sibling table row says only "extra name S"), M-e CLOSED, M-f n/a, M-g plan text CLOSED
(plan:47-48 "not measured"). Q7 'free at runtime': plan fixed; `papers/ln7_files/FINDINGS.md:104-105` STILL says "free at
runtime ... No jaxpr change" (see V5).

## Check 2: plan run literally (Critical 0, Important 0, Minor 6 in total, below)
RAN and matched the plan's strings: T1 step 1 (test-only hunks apply; build RED at exactly 1412/1417/1421, 1901 (+compile
errors 1902:25/46), 1908, AND 1916: the five named pins red, plus the slot guard red at base, which the plan/record say was
"not separately recorded"); T1 step 2 apply; JaxEmit build green; `golden.sh check` -> `golden check: EMPTY DIFF (3907
hashes)`; `git diff --numstat HEAD -- hashes.tsv` 8/8; `mutation-manifest.sh --check` -> `5 entries ... unique`; Lean manifest
`--control end` L1-L5 all PASS (~5 min), control build exit 0, tree restored; J12 PASS at `EvalPlanCodegen.lean:1094:25: Type
mismatch`; `check-live-manifests.py` -> `29 listed, 29 green, 0 failing` (plus a `; 64 history manifests not examined`
suffix); `check-hygiene.py` -> `hygiene OK: 161 baselined hits in 62 (rule, file) pairs, none new`; T2 apply, probe.py new ->
P1/P3/P4 texts exact; `run-evalplan-affine.sh` exit 0, last line exact, no `input signatures:` line yet (right: T3 adds it);
T3 apply; Python manifest `--control end` 11/11 killed + restored; smoke with leading `float64` argument prints
`input signatures: wrong shape, empty buffer and wrong storage refused at both entry points`; affine32, scatter, logic,
einsum, max-plus runners exit 0 with every table line present (max-plus `PASS max-plus32: 158 ...` exact).
Counts verified by reading patches: 7 re-pointed + 2 new guards; 12 `expect_refusal`, 7 plain accepted calls, 1 loop; M1-M11,
L1-L5; patch lines 227/63/126 (`wc -l`); hashes.tsv 8 lines.
NOT run: corpus (688 s) and nonlin (33 min) runners; T3 step 4 doc edits; `full-build.sh`.

- V1 (Minor) Plan T3 step 3 / my brief say "confirm the command line via --help": none of the runner scripts handle
  `--help`; `run-evalplan-affine-corpus.sh --help` ignores the flag and starts the full lake build + 688 s run (I stopped
  it). The plan does not say `--help`, so no plan defect, but the corpus row would benefit from "do not pass flags".
- V2 (Minor) T1 step 1 prose: "The slot-not-position guard ... base status was not separately recorded" and the record's
  "Not measured" first bullet: observed now: RED at base (`EvalPlanCodegenTest.lean:1916:0`). The "STOP if the five named
  pins are not red" rule is still right; the sentence can say six are red.

## Check 3: slot guard and permuted bindings (readings must differ)
- Lean slot guard (`inputSlots := #[0,2]`, sigs [2,3],[2,3],[3]): slot reading gives `[[2, 3], [3]]`; position reading
  gives `[[2, 3], [2, 3]]`; the guard text pins `[[2, 3], [3]]`. L4 (`zipIdx ... fun (_, slot)` binds the index) observed:
  fails exactly 1916, matching the manifest expect. Distinct readings: OK. The `#[2,0]` fixture is unreachable
  (`Block.lean:141` `inputSlotsNotOrdered`): the deviation text in the plan is correct.
- Python permuted record (`input_slots [0,1]`, shapes [[2],[3]], `required_inputs [(B,1),(A,0)]`): slot-keyed reading
  accepts {A:(2,),B:(3,)}; the required_inputs-order reading maps B->(2,), A->(3,) and falsely rejects: M6 observed killed
  by the accepted neighbour. Refusal `A (2,1)` vs `B (2,)` kill first-only (M7). OK.
- Remaining non-separation, stated by the plan: the real positional graph (slots [0,4], both `(2,)`) cannot separate inputs.

## Check 4: text claims
- Baseline-log lines all exist (`rg --no-ignore`), last-line claims true; wall column (53 s etc.) matches `Wall clock:` lines.
- README anchor `### Current rendering and evidence boundary` exists once (README:226); the preceding section is the
  binary32 corpus text, so `### Input signatures` there sits inside `## Ordered affine reference and full corpus`: coherent.
  AGENTS row at `leanncd/AGENTS.md:94`; fix-guide row at `docs/refactor_fix_guide.md:47` (its note column reads
  `PY-6/PY-7b/LN-7 need a plan; ...`, plan elides it with `...`: fine).
- `lowerInputShapes` `none` arm unreachable: `EvalPlan.lean:112` n = tensorSigs.size, `:166` `checkStepGraph n raw.inputSlots`,
  `Block.lean:135-137` throws `slotOutOfRange` for any input slot >= n. Holds.
- "Which artifacts are committed": every named file exists; `papers/min_plus_jax_files/` exists.
- V3 (Minor) T3 step 3's runner table gives commands as `bash run-evalplan-affine.sh` under a column header "command under
  `<W>/leanncd/jax_emit/`", and the sentence says "Run each runner from its absolute path": the executor must compose the
  absolute path; the scripts do work when invoked by absolute path (I did). "saving output under the scratchpad" has no
  command (a `>` redirect would be a compound/redirect shape the matcher may prompt on).
- V4 (Minor) The Preparation text says "every command in this plan is one simple command"; several steps pack two
  commands in one step (T1 step 1: apply, build, checkout; T3 step 2: `cp` then python). They are separable but the
  one-per-call instruction is by implication only. No `&&`, `;` or `$VAR` in any command step (read in full).
- V5 (Minor, Q7) `papers/ln7_files/FINDINGS.md:104-105` still says "Works and is free at runtime ... No jaxpr change." The
  plan and record now say "not measured"; FINDINGS is shipped in the record commit and contradicts them. Fix: reword.
- V6 (Minor) Sibling table, `run_named` row, count column: the extra-name cell does not mention that an extra value is still
  dtype-checked (soundness M-d); it is in Decisions 2 only. Acceptable; flag only.

## Check 6: record vs reported dispatches
Record row labels it "(estimate)" and total "not measured": good. Mismatches against the reported figures:
- V7 (Minor) explore: record says ~95 turns (FINDINGS' count), brief says 100; tool uses 172 matches.
- V8 (Minor) The table header is "Turns / tool calls" but only explore (172) and fix A (85 vs 133) list tool uses; write-up
  (114), fidelity (99), soundness (61) and fix B (78) tool-use counts are missing.
- V9 (Minor) This verification dispatch is not in the table (expected: add after it ends). My own run: far over its 40-turn
  budget (about 75 tool calls; context stayed under ~150k).

## Totals
Critical 0, Important 0, Minor 9 (V1-V9; V1, V2, V6 informational). All original Important findings are closed.

