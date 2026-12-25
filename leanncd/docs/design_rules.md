# Rules against code deterioration (leanncd)

Status: adopted by the owner 2026-12-20; the reviewer's checklist (section F) is Rule 15 of the root `CLAUDE.md`. Each rule comes from a defect the
[architecture assessment](lean_architecture_assessment.md) measured or from a Stage A-E refactor; none is generic advice.
Section references (T1-T6, section 10) are to that assessment.

**The diagnosis the rules answer:** the code was not badly designed, it was badly *owned*. Each feature added a copy of an existing decision instead of
calling its owner, and left its history in the comments (assessment section 1). Roughly: one decision had many owners (T1), parallel worlds grew that
nothing consumed (T2), process residue filled the tree (T3), boundaries were kept by convention (T4), imports pointed up the tower (T5), and the gates that
should have caught all of it were conventions (T6).

**How to read a rule.** *Rule* (what to do), *Why* (the measured cost), *Check* (the mechanism that enforces it today, or `convention` where none exists).
A rule marked `convention` is a candidate gate, not yet a gate: per the cruft guard, a gate is added only when a measured gap justifies it.

## A. Ownership: one decision, one owner

**A1. Find the owner before adding a branch.** Before changing behaviour, `rg` for the decision's other sites (its constructor, its predicate, the string it
renders). If it is decided in more than one place, you are about to add to the problem.
*Why:* the semiring of a statement was chosen in 4 places with 2 priority orders and recognised from field shapes in 3 more; adding a semiring touched about 10 sites in 5 files; adding a
nonlinearity touched 8 files while the checklist listed 2 (T1). *Check:* convention.

**A2. Never write the second copy; extract at the second real call site.** Copying a block "because the other one is guarded by tests" is how statement emission came to exist 3 times and the compile phase
list 6 times. One real second use is enough to extract; a single use is not (no abstraction for single-use code).
*Why:* each copy then drifts: at least 6 of the last 40 scan commits only re-aligned the reference and the plan (T1). *Check:* convention; reviewers ask "which function did you call instead?".

**A3. A classification is one total function into a sum type, consumed everywhere else.** The owner has a private constructor and one eliminator (a record of per-case data). Other code asks the owner
for a predicate or a field; it does not `match` the cases again, re-derive them from field shapes, or compare against constants.
*Why:* a type fences a constructor, not a decision: `== SortAlgebra.bool` slipped past the type checker four times (assessment Amend 2). *Check:* `check-hygiene.py` rule `sort-compare` and `check-sort-fence.py`
for sorts (errors must point into the rogue body and the legal neighbour must elaborate); convention for new classifications (add the lint rule when you add the owner).

**A4. Share the function, not the call.** An independent re-check of compiler output is deliberate (the evidence discipline of `CheckedScanPlan`, the reference oracle's own loops, `checkStepGraph`); do not
"deduplicate" it. Share the pure function that two sites both need; keep each site's check. Before deleting anything that looks redundant, read the register in assessment section 10; if the deletion proves
it load-bearing, add it there.
*Why:* the register lists what past bugs, mutation guards and proofs depend on. *Check:* convention.

**A5. New features land as a denotation-preserving rewrite that the unchanged checker re-verifies,** not as a new branch inside the checker or the evaluator (desugar-before-core). If the rewrite needs a marker
that outlives its phase, the phase is in the wrong place (`scanSeeds` was deleted when `desugarStateScatter` moved after `finalizeScans`).
*Why:* each new feature added a branch to one copy of the statement emitter (T1), and `compileScan` reached 590 lines with 26 mutable variables (assessment section 1). *Check:* review.

**A6. One phase list, composed once.** Pipelines are built from named prefixes (`toChecked`, `toFinalized`, `toScan`, `compileToScheduled`); tests start from a named prefix, never from a hand-listed sequence.
*Why:* 3 of 4 tests omitted a phase production ran (T1). *Check:* convention.

## B. Boundaries and types

**B1. Make a boundary a type only where two modules already reconstruct it.** Publication by instruction adjacency, scope by bare `Nat`, the `""` base-axis placeholder were each rebuilt in two places: those
deserve types. A boundary that is reconstructed once is adequate; a wrapper there is ceremony.
*Check:* convention.

**B2. Parse, don't validate.** Evidence has a private constructor and records the context it was checked against (signatures, extents); a later stage consumes the evidence and does not re-run the checker to find
out what it already proved.
*Why:* the JAX gate re-ran the checker because evidence carried no table; `PreparedPlan` had a public constructor (T4). *Check:* the private constructors themselves.

**B3. No placeholder values in data.** `uid := 0` for "unassigned", `""` for "base axis", a `-1` index: use `Option` or a sum constructor, so an unset value cannot be mistaken for a real one.
*Recorded exception (owner, 2026-12-22):* `AxisSpec.uid = 0` before `assignUIDs`. Measured cost of removing it: the type is shared by 13 AST types and read at 82 post-assignment boundaries (66 produce a value), so `Option UID` would add an unwrap or a failure case at each, which is the B4 problem moved downstream; a UID-free raw/assigned AST split touches 13 types, 13 traversals, 11 owner files and the assignment proofs. Both were judged not worth it for 6 writes in `DSL/Elab.lean`. The guard is `freshNonZero` plus `test/DSL/Pipeline/StructuralTest.lean`: the plain matmul pin, a scan with declaration-only ordinary/iteration axes and name-to-UID identity checks, fresh-zero constant-slot lowering and state-threaded synthetic-axis disjointness, and every node/statement/declaration axis after `toFinalized`. Concrete UID 0 remains valid in hand-built downstream programs; the guard concerns front-end outputs. Revisit (UID-free split first) if a bug traces to an unassigned UID, or if a second placeholder appears in the same structure.
*Check:* the assignment/lowering/finalized fixtures and concrete-zero scheduled control in `test/DSL/Pipeline/StructuralTest.lean`.

**B4. No silent defaults on data that can be wrong.** A `getD` or `| _ =>` that invents a value (`.lit 0`, `.external 0`, `.contract`, `.tiled`) is a decoder or compiler hiding a failure. A default must be
unreachable by construction (say why in one line) or a documented semantic, never a recovery. Prefer `Except` and fail loud.
*Recorded exception (owner, 2026-12-22):* `Bridge/AcsetCodec.lean`'s `lookupName` maps a present normAxis name entry with `.lit`, `.add`, `.sub`, `.mul` or `.div` to nameless, indistinguishable from absence. The decode stays total: the [consumer audit](refactor_program.md) finds no real reader of Lean-written acset CSV, and making it partial would restate about 1,300 round-trip proof lines, including `toThreadedComposed_fromThreadedComposed`, for a codec with no such consumer. Encoded name entries contain only `.var` or are absent (`encodeAxisSizes`, `lookupName_from`). Revisit when a real consumer of Lean-written acset CSV appears; the E11 entry point applies.
*Why:* the codec decoder had 15 silent defaults in 94 lines; `compileScan` had 79 `getD` defaults (assessment section 4, 06 F5). *Check:* convention. (D11 records why the codec decoder itself was left total.)

**B5. Closed families have producers.** Every constructor of an error or step family has a producer, or a named future producer written next to it. A constructor justified by a consumer that does not exist
(a serializer, a "future carrier") is deleted.
*Why:* 9+ producer-less error constructors were kept for a serializer that never existed; Stage E9 deleted them. *Check:* convention (E9 was manual); a producer count per constructor is the candidate gate.

**B6. A new constructor must be a compile error at every consumer.** Do not end a `match` on a closed family with `| _ =>` where a new case should force a decision; keep enumerations as `.all` lists with a
law test, so the checklist for "add a nonlinearity" is the list of compile errors, not prose.
*Recorded exception (owner, 2026-12-22):* the 12 exact `| _ =>` arms in quarantined `LeanNCD/Semantics/` (10 audit class B, 2 class A) stay as written. `SemanticsSpec` is a nondefault specification/independent-oracle tower with no production import; a constructor added there cannot silently change the compiler. Expanding these matches changes equations used by proofs and risks the independent oracle ([register, section 10](lean_architecture_assessment.md#10-register-of-things-that-look-redundant-and-must-not-be-changed)). Their per-file counts are baselined under `wildcard-arm`, so an increase fails the hygiene gate. Revisit if Semantics leaves quarantine through a production consumer, or when its proofs are next restructured.
*Why:* a hand-written checklist named 2 of 8 files. Before removing a constructor, `rg` the trailing `| _ =>` arms (a catch-all swallows the removal). *Check:* `check-hygiene.py` rule `wildcard-arm` ratchets per-file counts of the audit's exact lexical `| _ =>` population. Legitimate new open-shape arms need a reviewed baseline bump; closed families name constructors. Variants, inline/named catch-alls, count-neutral replacements and new-constructor exhaustiveness remain review obligations.

**B7. Error order is behaviour.** First-failure order is pinned by fixtures (101 test assertions). When merging validators, keep an explicit ordered list and keep those fixtures.
*Check:* the fixtures.

## C. Layering and scope

**C1. Imports point down the tower, and a module imports what it names.** IR data does not import workers; production does not import tests, harnesses or experiments; a type module does not import a policy module for one
helper. An import that points up needs a reason in the module doc.
*Why:* `RawStep` (pure IR) reached the dense workers; `Structural` imported `Eval.Contract` for unconsumed lemmas; `Semantics` imported the backend through its harness (T5). *Check:* `check-build-coverage.py` enforces default/nondefault isolation; other layer boundaries remain convention. B6's narrow imports are measured
(cold default build 110.7 s).

**C2. Code with no execution path and no theorem does not enter the library.** It goes to a quarantined library with a stated role, or it is not written. Every default or full build target reaches what ships.
*Why:* about 55% of the library (20k of 37k lines) had no theorem and no path from the compile pipeline (T2). *Check:* `check-build-coverage.py` (unbuilt files), `full-build.sh`.

**C3. State the role of a new representation, and its relation to the existing ones, when you create it.** A new IR, view or tower says in its owning AGENTS node whether it is specification, production, oracle or
history, and how it is tied to its neighbours: a theorem, a differential test, or an explicit "none". Two independent derivations of the same data are a drift risk until one of those exists.
*Why:* `route` and the plan compiler derive the same wiring and reindexing matrices independently and agree only by luck of construction (the plan-IR design, probe P3); "agreement proved" was easily misread as a
claim about the compiler (T2). *Check:* convention.

**C4. Subtract before adding.** When you touch an area, delete what no path and no proof consumes if it is yours; if it is not yours, park it with a one-line cost note (Rule 14). Consolidating the decision you are about to
add a branch to is in scope; consolidating unrelated code is not.
*Check:* convention.

## D. Process residue

**D1. Code states the present contract; history lives in git and in slice records.** No slice, task, finding or wave IDs, dates, "was previously" or bug-hunt narrative in comments, docstrings or AGENTS nodes. A module
doc states what it owns, its input language, its output language and its refusal class.
*Why:* comment lines were 46-71% of the main backend files and mostly narrated slices (T3). *Check:* `check-hygiene.py` rule `process-marker` (ratcheted: it fails on new residue and on an improvement not yet locked in).

**D2. Library files contain no tests; tests contain no production logic.** `#eval`, `#guard`, `#guard_msgs` and `run_cmd` belong under `test/`. Harness code that needs the library is in `test/`, not
`LeanNCD/`. *Check:* `check-hygiene.py` rule `library-check`.

**D3. An escape hatch needs a reason in review.** `unseal`, `semireducible`, `unsafe`, `implemented_by`, `extern` each defeat a fence or the kernel; the baseline is empty. *Check:* `check-hygiene.py` rule `escape-hatch`.

**D4. Documentation is code: a stale claim is a bug.** A change that moves a capability boundary value-greps the whole repo for the numbers that moved (`9 accepted`, `== 9`), not just the vocabulary. AGENTS nodes hold
contract, not narrative (about 150 lines). The sorry census is generated, not written.
*Why:* about 120 wrong or historical statements were found in comments and AGENTS files (assessment section 11). *Check:* `check-sorry-ledger.py` for sorries; convention otherwise.

## E. Verification

**E1. Every behaviour change ships a pinning fixture, its nearest legal neighbour, and a mutation that fails the fixture.** The mutation bypasses ONE kind of case, not a shared guard (a shared guard makes every mutant look
killed). *Check:* review; the Direct-path recipe in `slice-plan` section 0.

**E2. A refactor is judged by golden; a behaviour change is a marked recapture in the same commit.** `golden.sh check` must be EMPTY over the 3907 hashes for a behaviour-preserving change. An intended change is
captured deliberately, with the changed hashes named in the commit. *Check:* `golden/golden.sh`.

**E3. A green `Tests` build is not proof.** The first green run has hidden a pinned-semantics regression. Run golden and the law mutants (`laws-mutants.py`, 11/11) before saying a refactor is behaviour-preserving, and run
`check-live-manifests.py` when an anchor line moved. A free-text mutant `expect` must occur whole in a tracked `.lean` under `test/`, `LeanNCD/`, `jax_emit/` or `experiments/` (at least 12 characters, at most 20 occurrences there) or be listed in
`scripts/live-expect-text.allow` (class `diagnostic`, `rendered` or `token`, with a reason; a `token` is a short or common string whose reason names the `.lean` file it occurs in); a quoted test expression once went stale unseen (GC14: its `expect` quoted a rewritten test expression until the mutant was next run). *Check:* `full-build.sh`, `golden.sh`, `check-live-manifests.py`, `laws-mutants.py`.

**E4. Measure the premise before building on it.** State what the change assumes, then grep or run it. Several Stage D slices (D1, D3, D4, D6) recorded a corrected premise when it was measured; "looks orthogonal" is
dangerous. *Check:* convention; the plan records "premise corrected" when it happens.

**E5. A convention violated twice becomes a mechanism, or is accepted in writing.** The gates that exist (hygiene ratchet, including `wildcard-arm`; golden, build coverage, live manifests (anchors, source pins, free-text `expect`), law mutants, sorry ledger, sort fence) each
came from a measured gap. Do not add a gate without one, and do not leave a twice-violated convention unenforced without saying why. *Check:* this rule is the process.

## F. Reviewer's checklist (ask of every diff)

1. Which decision does this touch, and who owns it? Did it call the owner or add a copy? (A1, A2)
2. Does it re-derive a classification or compare against a constant? (A3)
3. Does it add a `| _ =>`, a `getD` default, or a placeholder value? (B3, B4, B6)
4. Does every new constructor have a producer? Does every new enumeration fail to compile where it is incomplete? (B5, B6)
5. Does it add an import that points up, or a file nothing reaches? (C1, C2)
6. Do the comments narrate when or why it changed, rather than what it is? (D1)
7. Is there a pinning fixture, a nearest legal neighbour and a mutation that fails it? Is golden EMPTY, or the recapture marked? (E1, E2)
8. Were the AGENTS node and the numbers that moved updated? (D4)

## G. Gaps: rules with no mechanism today

Candidate gates, in order of the damage they would have prevented. Add one only when a measured gap says so (cruft guard).

**Addressed:** `check-hygiene.py` rule `wildcard-arm` enforces the exact lexical census:
44 arms in 18 files, including 12 Semantics arms. The baseline retains legitimate/class-A
and quarantined arms; reviewed open-shape additions need a deliberate baseline bump.
This per-file count ratchet does not classify closed families or track arm identity.

| Rule | Candidate gate | Measured gap |
|---|---|---|
| B6 | broader catch-all and constructor-extension checks | the exact lexical population is ratcheted. Inline, variant and named catch-alls, count-neutral replacements within one file, and proof of exhaustiveness on a new constructor are not checked. Temporary constructor probes and behavioral/golden suites do not replace those obligations |
| B5 | a producer count per error constructor | the full re-scan (699 constructors) found 5 producer-less ones, now deleted, and 7 fixture-only ones accepted in writing; too few to justify a gate yet. A gate needs a compiler-resolved producer count (a text scan cannot tell a pattern from a use), S to M |
| C1 | an import-direction check against a declared layer list | 6 inversions listed in T5 |
| A2 | a duplicate-block detector over `Eval/Plan` | not measured; T1 lists the known copies |

## H. Status of the current code (baseline: `main` at `90f2a8965`, 2026-12-20)

A starting point for cleanup, not a verdict on every line. Verdicts: **met** (gate green or measured clean), **partly** (the owner exists but residue remains),
**not met** (measured violations), **unmeasured**. Every row names how it was measured so the baseline can be re-taken. Library counts are over `leanncd/LeanNCD/**/*.lean`
unless stated; the quarantined libraries (`CategoricalSpec`, `SemanticsSpec` and their tests) are called out where they dominate.

### H1. Rule by rule

| Rule | Verdict | Evidence | Re-measure with |
|---|---|---|---|
| A1 one owner | partly | Semiring owner is `SortAlgebra`; `algebraForAgg`, `algebraForAggF32`, `algebraForDest`, `admittedAlgebras*` are thin derivations (`ofSort`, `forDtype`). Not re-verified for the other T1 rows (scan refusals, emission, phase list); Stage C and D landed fixes for them | `rg "def (algebraFor\|admittedAlgebras)" LeanNCD` |
| A2 no second copy | unmeasured | T1 copies were addressed by Stages C-D (`emitChain`, `scatterPlanOf`, `sizeSchedule`, `analyzeScan`); no detector exists, so recurrence is unobserved | review only |
| A3 classification consumed as a sum type | met | `check-hygiene.py` rule `sort-compare` clean; constant uses of sort values outside the owner: 4, all in `Eval/Contract.lean` | `python3 -I scripts/check-hygiene.py .`; `rg "SortAlgebra\.(real\|bool\|maxPlus\|minPlus)" LeanNCD` |
| A4 share the function, keep the re-check | met by design | the register (assessment section 10) is the guard; no violation measured | review |
| A5 desugar before core | met | D12 moved `desugarStateScatter` after `finalizeScans` and deleted `scanSeeds` | `Pipeline` docstrings |
| A6 one phase list | unmeasured | `compile` is `compileToScheduled >>= route`; whether every test starts from a named prefix was not re-checked | `rg "toChecked\|toFinalized\|toScan" test` |
| B1 type a boundary only when rebuilt twice | unmeasured | per-change judgement | review |
| B2 evidence is parsed, not validated | met | about 15 evidence structures use `private mk` (`CheckedAssignPlan`, `CheckedScatterPlan`, `CheckedScanPlan`, `CheckedEvalPlan`, `CheckedPlanBlock`, `PreparedPlan`, `CheckedScheduledProgram`, the JAX evidence, ...) | `rg "where private mk" LeanNCD` |
| B3 no placeholder values | partly (guarded recorded exception) | The 6 Elab unassigned writes stay. `StructuralTest` covers plain matmul, scans with declared/iteration and declaration-only axes, fresh-zero constant lowering plus disjointness, and all finalized node/statement/declaration axes; a scheduled concrete-UID0 control remains legal. M1/M2 kill the new fixtures but not the old matmul; M3 kills both. Guard: `freshNonZero`; revisit for an unassigned-UID bug or a second placeholder in the structure | `rg "uid := 0" LeanNCD/DSL`; `bash scripts/lake-build.sh <checkout>/leanncd DSL.Pipeline.StructuralTest` |
| B4 no silent defaults | partly (recorded lookupName exception) | [getD audit](getd_audit.md), conversion status: 159 executable uses, A in range 150 / B documented semantics 9 / C invents a value 0. Per file: Compile 71 (A69/B2), Scan 77 (A77), Structural 11 (A4/B7). Matching lines are 67/60/11 (138 total), with 167 literal occurrences including 8 comment mentions. The audited files have no inventing fallback. Outside that population, the malformed-present-name `lookupName` case is accepted under B4: no real Lean-written CSV consumer, intentional total decode and an encoder-only round trip. Revisit when such a consumer appears, via E11 | `rg -c "getD" LeanNCD/Eval/Plan/Compile.lean LeanNCD/Eval/Plan/Scan.lean LeanNCD/DSL/Pipeline/Structural.lean`; occurrence census and conversion status in the audit; B4 exception |
| B5 closed families have producers | partly | The 3 placeholders left by the heuristic scan (`PlanError.unaryNotAdmittedForDtype`, `PositionalInputError.unaryNotAdmittedForStorage`, `CompileError.overlappingScatter`) are deleted, as is `CompileError.scatterInScan` with its self-equality guard; none had a library producer, render arm or `renameScratch` arm, and nothing serializes these types. `PlanError.dtypeMismatch`, `ScanPlanError.stateDtypeNotAdmitted` and `captureDtypeNotAdmitted`, which the Plan AGENTS node used to list, each have a throw site (`Check.lean`, `Scan.lean`). Full re-scan: a *producer* is an expression-position use in `LeanNCD/` or `jax_emit/`, resolved by family with refreshed Lean indexes (699 constructors in 138 inductives); patterns, `render`/`renameScratch`/equality arms, `deriving` and comments do not count, and Prop-valued relations (`Measure.lean`'s `Trace`) are out of the definition because their constructors are inference rules used in proofs. Deleted, with the compiler as the guard: `Diagnostic.unusedBinder`, `outputContext`, `emptyOperands`, `outputOnly` (`Semantics/Source/Context.lean`) and `DType.nat` (`Base/Br.lean`); no use anywhere. Accepted in writing, fixture-only producers (the library only matches them): `ImplErr.allocFail` and `kernelFault` (fault injection, `Semantics/Plan/Faults.lean`), `Primitive.reciprocal` and `square`, `Expr.iverson`, `Resolved.const`, `JaxRenderProfile.maxPlus`; deleting one means changing tests and its production pattern arms, an owner decision. Method: candidate by text, then delete-and-build | `rg "unusedBinder\|emptyOperands\|outputOnly\|scatterInScan\|unaryNotAdmittedForDtype\|unaryNotAdmittedForStorage\|overlappingScatter" LeanNCD --glob "*.lean"` (expect no hits) |
| B6 new constructor breaks every consumer | partly (recorded quarantine exception; exact census ratcheted) | [Wildcard conversion status](wildcard_arm_audit.md#conversion-status): all 61 authorized B arms are converted (48 exact, 13 variants). The 12 exact Semantics arms (10 B, 2 A) are accepted while the specification tower stays quarantined; production imports are fenced by coverage, and all per-file counts are ratcheted by `wildcard-arm`. Revisit for a production consumer or proof restructuring. Exact totals stay 44 arms/18 files (A34/B10/C0), combined hygiene 164 hits/62 pairs; variants stay separate at 81 arms/27 files (A78/B2/C1). Broader forms, count-neutral replacements and new-constructor exhaustiveness remain uncovered (section G) | `python3 -I scripts/check-hygiene.py .`; `python3 scripts/check-hygiene.py --selftest`; `rg -c "^\s*\| _ =>" LeanNCD` |
| B7 error order is behaviour | met | 101 pinned assertions (assessment); no merge of validators since | the fixtures |
| C1 imports point down | partly | fixed: `Semantics` no longer imports `Eval`, `Structural` no longer imports `Eval.Contract`, `SizeExpr` no longer imports Mathlib. Remaining: `Eval/Plan/Compile` imports `Eval.Contract`, `Eval.Scatter`, `Eval.Scan`, `Eval.CollectorShape` (deliberate sharing of one definition each); `DSL/Ast` imports `Target`. `Eval/Plan/RawStep` no longer reaches `Plan/Nonlin`, `Plan/Carrier` or `Eval.Nonlin`: the import closure of `Eval/Plan/Graph` is 5 `Eval` modules (`Graph Kernel RawNonlin RawStep Types`) | `rg "^import" LeanNCD/Eval/Plan/RawStep.lean LeanNCD/Eval/Plan/Compile.lean LeanNCD/DSL/Ast.lean` |
| C2 nothing unconsumed ships | partly | `check-build-coverage.py`: 554 files, 0 unexplained; categorical tower, Semantics and indexed experiment are gated libraries. `LeanNCD/Semantics/` contains 60 source modules / 12,999 lines (61 / 13,007 including the facade), owned by nondefault `SemanticsSpec`; `SemanticsSpecTests` owns all 92 test roots including 11 harness modules. Default `Tests` has 123 roots; the default targets reach 181 files, 0 gated. Coverage rejects default imports or globs reaching nondefault roots. Both gates validate the actual Lake target arguments: full requires every TOML library; fast requires all libraries with the same `srcDir` as a default library. Cache-qualified probe timings remain in [h2_probes.md](h2_probes.md) section B | `python3 -I scripts/check-build-coverage.py .`; `python3 scripts/check-build-coverage.py --selftest` |
| C3 relation to neighbours stated | partly | `DSL.Pipeline.RoutePlanDifferentialTest` in nondefault `CategoricalSpecTests` pins independently derived wiring and read maps: 7 equal fixtures, exact scatter output-rank divergence, 2 route-refused/plan-accepted groups, and scan non-projection. The DSL node states the relationship; no theorem connects route and the plan. The Semantics nodes state its specification/independent differential-oracle role, nondefault targets, full/fast audit and test gates, and specification-only Carrier consumers. No theorem connects `Semantics.Plan` to the compiler's plan IR; D2 parked | `bash scripts/lake-build.sh <checkout>/leanncd DSL.Pipeline.RoutePlanDifferentialTest`; `rg "SemanticsSpec\|theorem" AGENTS.md LeanNCD/Semantics/AGENTS.md lakefile.toml` |
| C4 subtract before adding | partly | E9, E11, E12 and Stage D deleted dead code; remaining items are parked (below) | the parked list in `refactor_program.md` |
| D1 present contract, no history | partly | Cleanup completed 2026-12-21: hygiene baseline locked from 202 hits in 48 (rule, file) pairs to 122 in 44. Process markers: `Eval/Plan/Compile` 41 → 0, `Eval/Plan/Error` 15 → 0, `Eval/Plan/Executable` 13 → 0, `DSL/Pipeline/Structural` 11 → 0; `Eval/Plan/Check` 9 and `Eval/Plan/Dense` 9 remain. All four files preserve noncomment code/string tokens and pass wrapper typechecks. One live diagnostic anchor (`E-g`, `TropicalDir.mem_all`) re-anchored and killed with restored control green; live manifests 26/26. Full-build ALL GREEN, golden EMPTY over 3907 hashes including drivers, law mutants 11/11 KILLED. Compile comment starters are 398 of 1781 (22.3%; continuation lines excluded); premise corrected: before editing, 411 of 1816, not 420 | `python3 -I scripts/check-hygiene.py .`; `scripts/hygiene.baseline`; `rg -c '^\s*(--\|/-)' LeanNCD/Eval/Plan/Compile.lean` |
| D2 no tests in the library | met | `library-check` baseline: 4 hits (`Bridge/AcsetCodec` 3, `Eval/Plan/Compile` 1) | same |
| D3 escape hatches justified | met | baseline empty | same |
| D4 docs are code | partly | sorry ledger re-verified (14 files, 34 tokens). Root `leanncd/AGENTS.md` is 164 lines of contract; old document pointers inventoried across every node, missing active/evidence pointers restored, stale `realize.md` deliberately omitted; hygiene/coverage green. Semantics root/Plan nodes and the sorry inventory state nondefault membership; moved counts swept across the whole repository, dated evidence left intact. Other node sizes: `experiments/indexed_execution` 153, `Eval/Plan` 127, `DSL` 137. DSL guidance has no dated narrative or lines over 120 characters; detailed boundary/fixture contracts live in its linked `AGENTS_REFERENCE.md`, and its scan-record link resolves to `papers/semantics/jax_scan_record.md`. Other documentation remains unaudited | `check-sorry-ledger.py`; `rg -c "" --glob AGENTS.md leanncd` |
| E1 fixture, neighbour, mutation | met on recent work | D1-D12 each recorded its pins and mutants; per-change otherwise | commit bodies |
| E2 golden is the refactor judge | met | `golden.sh check` EMPTY over 3907 hashes at every Stage D/E merge | `bash golden/golden.sh check` |
| E3 a green build is not proof | met | `full-build.sh` ALL GREEN, 26 live manifests, 11/11 law mutants at the last code merge (D12) | `scripts/full-build.sh`, `check-live-manifests.py`, `laws-mutants.py` |
| E4 measure the premise | met in practice | Stage D slices D1, D3, D4, D6 each recorded a corrected premise | slice records |
| E5 a twice-violated convention becomes a mechanism | partly | gates exist for D1-D3, A3, C2, sorries, manifests and the exact B6 wildcard census (`wildcard-arm`). The coverage checker enforces the C1 default/nondefault boundary and actual full/fast library targets; its selftest runs in both gates. B3-B5, broader B6 obligations, other C1 boundaries and C3 remain without mechanisms (section G) | section G; `python3 scripts/check-hygiene.py --selftest`; `python3 scripts/check-build-coverage.py --selftest` |

### H2. Cleanup candidates, in the order I would take them

Sizes follow the program's S/M/L. Each is a separate change on the Direct path unless noted; completion is recorded per row. Re-run H1's command first, since counts move.

| # | Candidate | Rule | Size | Notes |
|---|---|---|---|---|
| 1 | Delete `CompileError.scatterInScan` (and any render arm) | B5 | S | DONE 2026-12-20: constructor and self-equality guard removed; no producer or render arm; remaining placeholders unchanged |
| 2 | Classify wildcard arms by family (read-only), then convert the closed-family ones | B6 | S to classify, M to convert | **Authorized B conversion complete:** groups 1–5 and 7 remove 48 exact arms and 13 variants (61 total); `checkMasks` and `retainedAxisPos` reuse `freeUID?`. Current exact 44/18 files (A34/B10/C0), variants 81/27 files (A78/B2/C1). The 12 exact Semantics arms are accepted under B6 with quarantine/proof-restructuring revisit triggers and per-file ratchet protection; codec `lookupName` C is accepted under B4 until a real CSV consumer appears. Other unconverted variant/codec B rows stay unchanged. No new rejection, check reordering, proof repair or C conversion; [function-by-function status](wildcard_arm_audit.md#conversion-status) preserves the pinned inventory |
| 3 | Triage the `getD` uses in `Eval/Plan/Compile` and `Eval/Plan/Scan`: keep the bounds-checked lookups with a one-line reason, replace the inventing ones with `Except` | B4 | M | **Conversion complete:** unused `mixedRadixRank` deleted (no source, proof, test, driver or live-manifest caller); `ScanAnalysis.assemble` returns `Except CompileError (List ScanStmt)` and refuses recurrence-free components with `emptyScanOutputs`, after `ScanAnalysis.check`. Base-only and base-plus-intermediate source programs reach that refusal; the nearest recurrence-bearing node is unchanged. Current census: 159 executable uses (A150/B9/C0), 138 matching lines, 167 literals. Bounds-checked A lookups, semantic B defaults and `ScanNode.ofParts`' name lookup stay unchanged; the codec malformed-name case is a recorded B4 exception with the E11 consumer trigger. [Conversion evidence](getd_audit.md#conversion-status) |
| 4 | Replace `uid := 0` with `Option UID` | B3 | L | **Recorded B3 exception; guard widening complete.** The 6 Elab sentinel writes stay: the recorded migration probe measures 82 downstream boundaries (66 value-producing) against those writes, and the UID-free split spans 13 AST types/traversals and 11 owner files. `StructuralTest` guards plain matmul, a scan with declared/iteration and declaration-only axes, fresh-zero constant-slot lowering with state-threaded disjointness, and every finalized node/statement/declaration UID; a concrete downstream-UID0 control stays legal. M1/M2 kill only the new guards; M3 also kills the old pin; restored controls pass. Revisit the UID-free split for an unassigned-UID bug or a second placeholder in the structure. [h2_probes.md](h2_probes.md) section C preserves the unlanded migration experiment and its costs; the sentinel representation is unchanged |
| 5 | Shrink process markers in `Eval/Plan/Compile`, `Error`, `Executable`, `Structural`, then `--update` the baseline | D1 | S to M | **MERGED 2026-12-21:** all four marker counts zero (41/15/13/11 removed), comments/docstrings only, no executable/string/guard changes. Module contracts and non-obvious invariants retained; noncomment-token equality checked against the pre-cleanup implementation. Hygiene baseline 202/48 → 122/44; full-build ALL GREEN, golden EMPTY over 3907 hashes with drivers, live 26/26, laws 11/11 KILLED. Existing `E-g` diagnostic re-anchored and rerun: expected failure, byte restoration and control pass. The wildcard audit's 187 anchors remain frozen to snapshot `313b6d11a` |
| 6 | Trim the root `leanncd/AGENTS.md` to contract | D4 | S | **DONE 2026-12-20:** 327 → 150 lines; commands, cache/toolchain/worktree pitfalls, gates, boundaries, ownership/tower and adopted rules retained. Current node: 162 lines with restored active/evidence pointers, source-pin gate guidance and nondefault Semantics entry points. History dropped (recoverable in git); subsystem contracts already in child nodes, so no moves or archive. Hygiene and coverage pass; docs-only, no build |
| 7 | Pin `route` against the plan (option R1 of `docs/plan_ir_design.md`) | C3 | S | DONE 2026-12-20: `RoutePlanDifferentialTest` reuses all 11 probe fixtures, pins 7 equalities and the scatter/B5/scan exclusions; plan read-bias and route coefficient mutations fail the new guards, restored controls pass; no production changes or default imports |
| 8 | Quarantine `Semantics` and its tests outside the default library | C2, C3 | M | **DONE 2026-12-21:** nondefault `SemanticsSpec` owns 61 modules / 13,007 lines including the facade (60 / 12,999 below it); `SemanticsSpecTests` owns the same 92 roots in order, including 11 harness modules and both audits. Paths, source/test bodies and defaults (`LeanNCD` + `Tests`, now 123 roots) stay unchanged; default import closure is 180 local modules with 0 Semantics sources/tests. Actual full/fast gates ALL GREEN; golden EMPTY over 3907 hashes; live 26/26; laws 11/11 KILLED with known `A4-L1: KILLED (LeanNCD build exit 1)`; hygiene/coverage/sorry ledger green. Unlisted tracked-test mutation fails coverage. The two quarantine gaps are closed: root re-export now fails coverage with 61 gated modules; omitting `SemanticsSpecTests` makes the actual fast gate RED. Bypassing either guard fails the new coverage selftest; transitive/default-test imports, overlapping globs, legal comments/strings and every fast/full target omission are pinned. Expectations derive from TOML, not a second registry; gate membership is checked on the actual build arguments. Carrier consumers are specification-only, documented in its node. [h2_probes.md](h2_probes.md) section B preserves dated probe/timing evidence, not an unbiased cold-test-share claim. D2 translation validation remains separate |
| 9 | Remove the upward imports of `RawStep` and `Ast` | C1 | M | **`RawStep` part DONE 2026-12-23** as step L0 of `plan_ir_design.md`: `Plan/RawNonlin` owns the two raw nonlinearity records; the closure of `Eval/Plan/Graph` went from 13 `Eval` modules to 5 and excludes `Plan.Carrier`, `Plan.Nonlin` and `Eval.Nonlin`; golden EMPTY. The `Ast` to `Target` import is not examined and stays parked. `Compile`'s four reference imports are deliberate sharing; leave them unless the definitions move |

### H3. What this baseline does not cover

A2, A6, B1 and E1 on code older than the program; whether each T1 duplicate listed in the assessment is fully gone (Stage C and D claim so; not re-verified here); the test tree (`test/`), which these rules were
not applied to; and the quarantined libraries beyond the counts shown.
