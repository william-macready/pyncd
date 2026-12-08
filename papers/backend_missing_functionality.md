# Backend missing functionality

Living inventory of what the **checked `EvalPlan` backend** (`LeanNCD/Eval/Plan/`) does not yet
support. Scope is the static compiler backend only — the reference dense interpreter (`LeanNCD/Eval/`)
already evaluates most of the constructs listed here, so nearly every row is a *backend-parity* gap
(the checked plan compiler has not caught up to the reference semantics), not a missing semantic.

> **S3b update (tropical sorts, `papers/semantics/additive_s3b_record.md`).** `maxreduce`/`minreduce` are
> max-plus `(+, max, −∞, 0)` / min-plus `(+, min, +∞, 0)` in both backends, a top-level tropical scatter folds
> collisions with its sort's ⊕ from `0_K`, and a bare out-of-range read pads with `0_K`. CLOSED gaps: the
> multi-factor (`×` versus `+`) divergence, the scatter-fill gap (`scatterFillNotIdentity` and
> `scatterOptsNotAdmitted` are deleted; nonlinear, predicate-destination and out-of-range
> `max`/`min` scatters are still refused) and the padded-`0` interaction.
> S3b-ii (merged to local main as 349b6127: `additive_s3bii_plan.md`) closes the top-level tropical multi-writer
> gap (an all-max or all-min writer group is collected; mixed groups stay refused with `multiWriterAlgebra`) and
> makes `real -> bool` reads coerce (stored `!= 0`; the rejection is superseded, not pending). STILL OPEN: in-scan
> multi-writer collection (refused), scan-local collisions (the REFERENCE now sums and errors out of range, F3-a,
> landed; checked-path support for multi-axis scan slots, F3-b stage 2, is still open; constant scan slots landed as stage 1) and JAX/Python
> tropical execution. B5 now admits bounded native real/tropical multi-writer scatter with exact
> post-inference shape equality, relaxed by B5b to fit-inside for a declared destination whose every
> axis is pinned (`papers/semantics/additive_b5_record.md`, `additive_b5b_record.md`), and by B5c to a single non-identity writer (`additive_b5c_record.md`); predicate, explicit-constant
> and multi-axis groups remain refused, and public `route`/JAX execution do not widen.
> Oracle per-tensor sorts landed separately; B5 adds independent SOURCE/SHAPED predictions and
> actual four-leg value rows. Mentions of the superseded blanket refusals below are history.

> **The "Hard" Scatter row below has been audited in depth. Start at
> `papers/scatter_affine_lhs_writes.md`** — it is the current authority and supersedes
> `post_audit_roadmap.md` Section B, which is now a stub. `pre_scatter_backend_audit.md` remains the
> findings record (224-cell predicate table, 21 findings, twelve reproducible spikes); read its
> superseding banner before quoting it.
>
> **Two corrections to an earlier version of this banner, both measured 2026-09-09:**
>
> 1. It said *"one scope question gates the whole thing (are affine LHS writes wanted in `base`
>    blocks or step-only?)"*. That is **not** the gating question. A scatter-shaped LHS combined
>    with an iteration slot is rejected at DSL phase 7 by `checkScatterNoScan` in base and step
>    alike, so both options are unreachable from surface syntax and the decision governs a deferred
>    slice. The real question is whether checked-backend parity is the goal now.
> 2. The row is **two nearly-disjoint slices**, not one: top-level scatter (`Out[2*i] := X[i]`),
>    which compiles through the whole DSL and dies at a single checked-plan barrier over a *missing
>    IR node*; and strided writes into scan state, which are blocked at the DSL and have no
>    reference semantics anywhere. Top-level scatter is sequenced first — it has a reference
>    implementation to differential-test against.
>
> The hardening slice this banner recommended **has landed** (Slice 1, `post_audit_roadmap.md`
> Section A), so a new write-row kind now fails to compile at nine sites rather than being silently
> exempted. That tripwire serves the *deferred* slice.
>
> **Update (S-A shipped):** top-level scatter — the first of the two slices above — has since landed
> end to end (`scatter_affine_lhs_writes.md`, Tasks 1-6: IR node, checker, dense worker, source
> reachability, and a curated parity corpus). It is now recorded under "Already closed" below, and
> the Hard row has been narrowed to the still-open second slice (strided writes into scan state, S-B).
> The two 2026-09-09 corrections above are left as written — they accurately describe what was true
> before S-A landed.
>
> **Supersession (S-B shipped, 2026-09-13):** the second slice has now landed too. The two corrections
> above remain historical measurements; the Hard row they described has moved to “Already closed.”

## Contents

- [Authoritative source — re-derive, don't trust this copy](#authoritative-source--re-derive-dont-trust-this-copy)
- [Missing capabilities](#missing-capabilities)
  - [Difficulty ranking rationale (hardest → easiest)](#difficulty-ranking-rationale-hardest--easiest)
  - [Scan-geometry limits (not `CapabilityError` rejections)](#scan-geometry-limits-not-capabilityerror-rejections)
- [Already closed (do not re-list as missing)](#already-closed-do-not-re-list-as-missing)
- [Related documents](#related-documents)

## Authoritative source — re-derive, don't trust this copy

Every syntactically visible rejection the backend can make is one constructor of the closed enum
[`CapabilityError`](../leanncd/LeanNCD/Eval/Plan/Error.lean). There is no `unsupported : String`
escape hatch, so the enum is the whole boundary. It is thrown from inside `prepareEvalPlan`
([`Compile.lean`](../leanncd/LeanNCD/Eval/Plan/Compile.lean)) at **three pre-construction sites**,
all ahead of Step D's plan construction, **plus one live site inside Step D itself**:

1. `capabilityPreflight` (Step A) — the dtype-blind pass (decls in order, then statements in order,
   first failure wins). This was the only pre-construction site until the f32 slice.
2. `prepareEvalPlan`'s Step 0b storage derivation — `scheduleStorageKind` disagreement, i.e. a
   schedule mixing `f32` and `f64` real tensors. Not part of `capabilityPreflight` because that
   function is dtype-blind by construction; only Step 0b knows the schedule's derived storage kind.
3. `f32CapabilityCheck` (Step 0c) — the binary32 source fragment, run for a `.float32` schedule only
   and placed before `capabilityPreflight` so an f32 program outside the admitted fragment reports
   its own f32 reason rather than a generic capability one.
4. **Step D, `scatterFillOrFail`** (HISTORY: gone since S3a; S3b deleted the constructor it raised) — a top-level scatter whose source-level `fill` is not the
   destination algebra's own reduction identity, which needs the algebra Step D selects and so
   cannot be decided in preflight. Live: a top-level `maxreduce`/`minreduce` scatter passes
   `capabilityPreflight` and is rejected here as `scatterOptsNotAdmitted "{nm}: fill"` (its identity
   is `∓∞`, which no `Int` fill denotes).

Step D also has **defensive** `CapabilityError` throws that preflight makes unreachable —
`freeUidOrFail` and `assignPartsOrFail` in the plain-statement branch, `scanPartsOrFail` inside
`compileScan`, and the `.scanPre` arm (`recurrenceOrCallback`). They add no producer family: each
re-raises a constructor site 1 already produces for the same construct.

This document is a prose reproduction of that enum and will decay exactly as any carried-forward
claim does. **Before trusting a row, re-derive it against those sites on the current branch**
— read the `throw` sites, do not assume this table is current. Two rows of the sibling
`wave_f_capability_manifest.md` table went stale this way when the nonlinearity thread closed
nonlinear scans and updated the proposal but not the manifest's copy.

Last re-derived against the tree: **2026-09-30** (F32-C, re-derived in its Task 3 and again independently by its final whole-branch review; the counts below are unchanged, and `unsupportedDtype`'s only remaining producer is Step 0b's mixed-storage check — see the F32-C update below). Previously 2026-09-23 (f32 slice final-review fix wave; the 2026-09-21 counts were re-checked and unchanged, and the Step D site above was added).

Static throw-site inspection at that date finds **10 live producer families** —
`scatterOrAffineLhs`, `unsupportedLhsSlot`, `unsupportedNonlin`, `multiAxisScatterLhs`,
`scatterOptsNotAdmitted`, `recurrenceOrCallback`, `noAdvancingAxis`, `predicateScatterDest`,
`unloweredScatterAssign`, and `unsupportedDtype` — out of the enum's **16 constructors**; the other
**6** (`scanNode`, `maskOrPredicate`, `unaryFactor`, `unsupportedAgg`, `booleanOutput`,
`dynamicShape`) are retained producer-less or are structurally unreachable. Removing a producer never
removes a constructor.

`unsupportedDtype` is the newest live family: it was producer-less until the f32 slice, which made it
the producer of every binary32 rejection — the mixed-storage schedule (site 2) and each deferred f32
construct (site 3). The pre-slice boundary was 9 live / 7 producer-less over the same 16
constructors.

F32-B (`f32b_evalplan.md`) admits binary32 nonlinearities and inline unary factors end to end, but
this moves no `CapabilityError` count: those two payload shapes (`"{nm}: f32 nonlinearity"`,
`"{nm}: f32 unary factor {ti}:{fi}"`) simply stop being produced under the still-live
`unsupportedDtype` constructor, which keeps its other producers (mixed storage, f32 scan — the
latter closed by F32-C, see below). The 10 /
16 / 6 split above is unchanged after F32-B. What DOES change, outside this
enum: `PlanError.unaryNotAdmittedForDtype` and `PositionalInputError.unaryNotAdmittedForStorage`
both become producer-less (retained, not deleted — F32-A's rule), and
`PositionalInputError.unaryDomain32` becomes newly live (`float32Ops.applyUnary`, `Dense.lean`), the
binary32 sibling of `unaryDomain`.

**Update (F32-C shipped, `f32c_evalplan.md`):** native binary32 scans (including scan-local scatter)
are now admitted end to end too. The `"{nm}: f32 scan"` payload shape has no producer left — Step 0c
(`f32CapabilityCheck`), the one-payload-per-deferred-construct producer, is deleted entirely — so
`unsupportedDtype` keeps two live producers now: the mixed `f32`/`f64` schedule check
(Step 0b), and `checkDecl`'s rejection of a complex (`complex64`/`complex128`) element type. Re-derived, not assumed: the 10 / 16 / 6 split above is still unchanged after F32-C —
`unsupportedDtype` was already counted as one live FAMILY regardless of how many producer sites fed
it, and Step 0b's mixed-storage throw keeps that family live.

## Missing capabilities

Each row names the `CapabilityError` constructor that rejects it, the site that throws, and
whether the reference dense interpreter already evaluates it (a `✓` means the gap is purely
backend-side). **Rows are ordered hardest → easiest to implement.** The difficulty column is a
grounded *estimate* (judgment from the plan-IR structure, using the nonlinearity thread as the
yardstick), not a measured figure — see the rationale below the table.

| Difficulty | Missing capability | `CapabilityError` | Throw site | Ref. interp. does it? |
|---|---|---|---|---|
| Foundational / modeling-contradiction | **`.scanPre` + recurrence / callback morphisms** — the pre-built step-morphism escape hatch | `recurrenceOrCallback` | `checkScanStmt` / `checkStmt` | partial (`Stmt.recurMorphism`) |
| Foundational | **Dynamic / value-dependent shapes** — extents that are not statically known | `dynamicShape` (producer-less/unreachable) | no throw site exists; the whole compiler resolves extents at compile time, so there is nothing yet to reject *at* | n/a (no surface syntax) |
| Foundational (scalar-domain decision first) | **`complex64` / `complex128`** — complex-valued tensors | none yet; a complex declaration has no source spelling to reject | n/a | ✗ |
| Bounded per construct | **Binary32 beyond the assignment fragment** — now fully closed. F32-B closed the nonlinearity/inline-unary-factor pair, F32-D closed top-level scatter, and F32-C closes the last member, every scan form including scan-local scatter — see "Already closed". | `unsupportedDtype` (producer-less for this row now; the constructor itself stays live for the unrelated mixed-storage producer, Step 0b) | none — `f32CapabilityCheck` (Step 0c), the one-payload-per-deferred-construct producer, is deleted | ✗, permanently — the reference dense interpreter is binary64-only and refuses **any** f32 graph (`EvalError.unsupportedDtype`), so this row never had a reference oracle to differential-test against |
| Bounded, contingent | **Mixed `f32`/`f64` in one schedule** — an explicit precision conversion | `unsupportedDtype` | `prepareEvalPlan` Step 0b, on `scheduleStorageKind` disagreement | n/a (no conversion semantics anywhere) |

### Difficulty ranking rationale (hardest → easiest)

The recurring cost pattern: to land a construct you generally need a raw plan type → a new
`PlanStep`/`BlockStep` case or a `ContractionAlgebra` extension → a checker producing `Checked*`
evidence → a Dense worker → source residualization in `Compile.lean` (plus preflight admission) →
wiring into the step graph and the differential corpus. How much of that chain a construct forces is
what the ranking tracks.

1. **`.scanPre` + recurrence / callback morphisms** — hardest, and arguably *not a bounded feature*.
   These carry an opaque pre-built step morphism. Giving an arbitrary externally-supplied function a
   *checked* meaning contradicts the reason the checked plan exists (no opaque steps); the proposal
   keeps it explicitly as the escape hatch. Landing it means designing a whole new structured surface
   for what the callback expresses, not writing a lowering — you cannot validate an opaque function.
2. **Dynamic / value-dependent shapes** — foundational and wholly open. The whole checked plan
   assumes statically-known extents (shape inference, geometry, write maps, corpus gates all resolve
   sizes at compile time), so value-dependent shapes mean symbolic extents pervasively. This is the
   deepest single change on the list, and it is dtype-independent: it was bundled with `f32` in an
   earlier version of this table, and the two turned out to share nothing. The f32 slice closed its
   half without touching shapes at all.
3. **`complex64` / `complex128`** — foundational for a different reason: an unresolved *semantic*
   decision, not an unbuilt lowering. Five things are open and none is plumbing. (a) **Scalar
   domain**: the categorical route erases a real precision annotation because `f32` and `f64` are
   representations of the same real scalars; complex values are a different scalar domain, so
   erasure is unavailable and the categorical semantics must either be extended or complex
   declarations rejected before categorical lowering. (b) **Machine carrier**: the installed
   Mathlib `Complex` is a pair of mathematical `Real`s and is noncomputable in the ways that matter
   here — it is not a native machine-complex runtime, so executable `ComplexF32`/`ComplexF64`
   component carriers have to be defined outright. (c) **Operation admission**: sum-product extends
   directly, but `min`/`max` and the tropical algebras have no ordering on ℂ and must stay rejected
   until someone supplies explicit semantics; the Boolean tag's identities in a complex graph
   (real Boolean storage, or the carrier's exact `0+0i`/`1+0i`?) is a separate open decision the
   f32 slice's precision-neutral Boolean rule deliberately does not cover. (d) **Conversions**:
   real↔complex and complex precision conversions do not exist and are not implied by the dtype.
   (e) **JAX parity**: `jnp.complex64`/`complex128` exist, and `complex128` additionally requires
   JAX x64 — but **JAX's ability to store a complex array is not Tensor Logic support for complex
   tensors** and must never be reported as such. Bit-level parity would also require measuring
   XLA's own operation order before any claim of agreement.
4. **Binary32 beyond the assignment fragment** — now fully closed. F32-B (nonlinearity and inline
   unary), F32-D (top-level scatter), and F32-C (every scan form including scan-local scatter) have
   all landed (`f32b_evalplan.md`, `f32d_evalplan.md`, `f32c_evalplan.md`). Each was genuinely
   bounded because the carrier, the checked evidence, the algebras, the storage-kind gates at every
   worker/adapter/JAX door, and the named public boundary already existed; what each slice added was
   that construct's own binary32 numerics plus its fixtures. The cost was not plumbing but
   *numerical truthfulness*: routing an f32
   value through the existing binary64 helper would have been false f32, so each slice needed its own
   bit-level fixtures.
5. **Mixed `f32`/`f64` in one schedule** — contingent, not merely deferred. The project invariant is
   that a graph selects one real precision, so mixed precision is *rejected rather than converted*
   and no conversion plan step is planned. If that invariant is ever changed, explicit conversions
   are a slice of their own (F32-E). Boolean tensors already follow the graph's real carrier and
   need no conversion to coexist with either precision.

Scatter + affine LHS writes formerly occupied a rank here and is now closed for S-A plus S-B's
bounded scan-state subset; see “Already closed.” General data-dependent gather/scatter and the
rejected scan geometries below remain separate capabilities.

### Scan-geometry limits (not `CapabilityError` rejections)

These are rejected deeper in `compileScan`/`checkScanPlan` (via `ScanCompileError`), once inferred
sizes and lowered affine maps exist, rather than at preflight — but they are real backend limits
(proposal §5.1):

- **Multi-face full-boundary writes** — the standard n-D tabulation-DP pattern (e.g.
  row-0-plus-column-0), which always overlaps at the origin.
- **Genuinely overlapping writes with no declared precedence.**

Both need an offset/restricted-range or conflict-resolving base-write geometry beyond the current
pin-plus-full-free fragment. The first checked scan remains the rectangular uniform all-axis `+1`
fragment.

## Already closed (do not re-list as missing)

- **Unary factor functions** — admitted end-to-end (top level and inside scan `base`/`recur` blocks).
  `checkFactor` admits `.unaryFn`; `residualizeAssignment` lowers it to the same `ReadPlan` a `.read`
  produces with a new `unary : Option UnaryOp` field, and Dense's `gatherFactorWith` applies the function
  *after* the `zeroPad` out-of-bounds pad in a real or Boolean statement — so an out-of-bounds read
  contributes `f(0)`, matching the reference `gather`; in a tropical (max/min) statement an out-of-bounds
  unary read is the statement's `0_K`, unapplied (c0867dd9). The math and domain partiality live once in `UnaryOp.applyChecked`, which the
  reference `applyUnaryFn` also wraps (`log`/`sqrt`/`recip` fail loud — the checked path as
  `PositionalInputError.unaryDomain`, the reference as `EvalError.unaryDomain`). No new `PlanStep`,
  geometry, or dtype. The `unaryFactor` constructor is retained producer-less, like `scanNode`. Closed
  by `unary_factor_functions.md`.
- **max / min aggregation** — admitted end-to-end (top level and inside scan `base`/`recur` blocks).
  `checkAggOp` admits `.max`/`.min`; `algebraForAgg` selects the tropical algebra
  (`admittedAlgebraMax`/`admittedAlgebraMin`) in the *existing* `ContractionAlgebra` reduction slot —
  no new `PlanStep`, geometry, or dtype — and Dense reduces with `max`/`min` seeded at `−∞`/`+∞`. The
  `zeroPad` pad stays `0.0` (a factor value, not the reduction identity), matching the reference
  `Combine.max`/`Combine.min` oracle. `unsupportedAgg == 0` in the `DifferentialTest.lean` scan
  corpus; the constructor is retained producer-less, like `scanNode`. Closed by
  `max_min_aggregation.md`.
- **Pointwise + axiswise nonlinearities** — admitted at top level (`checkNonlinTopLevel`) and inside
  scan `base`/`recur` blocks (`checkNonlinScanBlock`), residualized into an `assign → pointwise` /
  `assign → axiswise` chain. `unsupportedNonlin == 0` in the `DifferentialTest.lean` scan corpus.
  Closed by the nonlinearity plan (`nonlinearity_split_pair_direct_lowering.md` §3.6–§3.7).
- **Masks / predicates / Iverson factors** — admitted end-to-end (top level and inside scan
  `base`/`recur` blocks). A *positional* (UID-free) predicate IR (`PosBoolExpr`/`PosPredArith`/
  `PosAffine`) plus an ordered `FactorPlan` (`read | iverson`) replace `TermPlan`'s read array;
  `checkAssign` width-checks each predicate leaf against `iterationShape` (reusing
  `affineWidthMismatch`), and Dense evaluates the predicate per contraction coordinate (`true` ⇒
  `1.0`, `false` annihilates the term). Source `BoolExpr` lowers to the positional form through one
  private recursive core reached only via `lowerFactorPredicate` (basis `context ++ output ++
  reduction`, real pins) and `lowerMaskPredicate` (local non-seeded output basis, empty pins; since 2026-11-26 a scan STEP statement's
  mask also sees the enclosing scan's iteration axes through the block context, `maskContextRank`; the
  JAX renderer renders such a step-aware mask as a stacked step-major include table with a `mask_context_rank` marker; `axiswiseContextMask` now only refuses a rank > 0 node with no step contexts).
  Axiswise `where=` masks add `RawAxiswisePlan.mask : Option PosBoolExpr`, with the `Eval/Nonlin.lean`
  row worker refactored around a shared `included?` callback so one `softmax`/`normalize`/`l2`
  serves both the source wrapper and the checked adapter. Every filtered read traversal keeps the
  original all-factor index; `maskOrPredicate` and `NonlinCompileError.maskedAxiswiseNotSupported`
  are retained producer-less, like `scanNode`. Boolean/predicate *declared outputs* are now closed
  too (see the row above). **Caveat:** a scan `where=` mask's basis (`lowerMaskPredicate`,
  `Compile.lean`) is deliberately the statement's non-seeded output axes only — it cannot reference
  the scan's own `.iterAt`/`.iterNext` iteration axis, which densifies to a constant 0 instead. A
  scan recurrence expressing causal masking via `where= j <= l` (the pattern this repo's CLAUDE.md
  points at as the replacement for the reverted `causal_softmax` operator) therefore does NOT see
  the live step `l` here — it compiles and runs, silently wrong, not rejected. Closed by
  `predicate_boolean_backend_parity.md`.
- **Boolean / predicate declared outputs** — admitted end-to-end (top level, scan state, scan
  scratch, published histories, and downstream reads). `ScalarDType.bool` is a **semantic
  algebra/signature tag over unchanged Float-backed storage**, not a native carrier: no `Array Bool`,
  no bit-packing, no truth-value validation, no coercion step. A predicate destination selects
  `admittedAlgebraBool` (factor `min` with identity `true`, contracted-coordinate and term `max` with
  identity `false`), mirroring the reference `Combine.bool`; the carrier's `ScalarKernelOps.decodeConst` (`floatOps` here) decodes `.bool
  true`/`.bool false` to `1.0`/`0.0` and the ordinary Float `min`/`max` run, so a non-binary value
  keeps literal min/max behavior rather than being coerced or rejected. Algebra admission is
  destination-specific (`admittedAlgebrasFor`): real sum-product plus the two tropical semirings for
  `f64`, Boolean min/max only for `bool`, nothing for `f32` — a binary32 graph uses the separate
  `admittedAlgebrasForF32` table instead, added by the f32 slice; the two are deliberately not merged
  (see the binary32 row under "Already closed"). Source/destination dtype EQUALITY was
  deliberately removed as an assignment obligation — the destination selects the algebra and
  gathering is dtype-blind — so a `bool` source may feed an `f64` destination and vice versa;
  `PlanError.dtypeMismatch` was retained producer-less by that slice (nonlinearity checking keeps its
  own separate `NonlinPlanError.dtypeMismatch`) and has since acquired exactly one producer: the f32
  slice's `checkAssignCore` reports an `f64` read inside a binary32 graph as
  `dtypeMismatch .f32 .f64`, a precision *disagreement* between two known sides rather than an
  unimplementable tag. The Boolean rule above is unaffected — it is about `bool` versus a real dtype,
  not about two real carriers. Declarations are authoritative: `buildDeclEnv` rejects a repeated
  tensor-bearing name (`CompileError.duplicateTensorDecl`), `InputSignature.ofDenseInputsForDecls`
  labels declared predicates `bool`, and an explicit input signature contradicting the declaration is
  rejected (`InputSignatureError.dtypeMismatch`), never silently rewritten. Scans carry full
  `TensorSignature`s (`CompiledScan.stateSigs`) through state destinations, captures, base/step
  results, scratch, and published histories, and `checkWrites` enforces write-dtype equality
  (`ScanPlanError.writeDtypeMismatch`) BEFORE rank/geometry. `booleanOutput` is retained
  producer-less, like `scanNode`. `f32` was rejected everywhere when this row closed; it is no longer
  (see the binary32 row below), and the precision-neutral Boolean rule that slice added means a
  `bool` tensor now follows whichever real carrier its graph selected. **Not** included: JAX Boolean
  execution —
  the experimental `jax_bridge` backend now REJECTS a Boolean destination, a Boolean source, tropical
  algebra, a unary read (by default; since 2026-11-04 `affineReference` assignments render it, the rest still refuse), and a CONTEXTFUL assignment (non-empty `AssignPlan.contextShape`) with
  located typed errors before emitting Python or stamping evidence, plus — in `einsumOnly` mode only
  — a zero-padded read whose source extent disagrees with its own iteration extent
  (`labelExtentMismatch`) (see `jax_evalplan_architecture.md`). Closed by `boolean_predicate_output_evalplan.md`.
- **Top-level scatter statements + affine/diagonal LHS writes** — admitted end-to-end at top level
  (`Out[2*i] := X[i]`, `Y[i, i] := V[i]`, and their 2-D/offset/RHS-only-axis variants). `Compile.lean`'s
  `lowerArith` reclassifies an affine or diagonal LHS into a `Stmt.scatter`; `checkScatter`
  (`Check.lean`) validates its placement map, `destShape`, `fill`, and collision policy plus the
  nested compute half's own `checkAssign` obligations, producing `CheckedScatterPlan` evidence; the
  outer graph carries a `PlanStep.scatter` (whose `CheckedPlanStepEvidence.scatter` arm holds that
  evidence), and `runDenseScatter` (`Dense.lean`) executes it source-driven, placing each computed
  value through `outCoeffs`/`outBias` into a `fill`-initialized destination and rejecting coincident
  writes. **Closure is scoped to a REAL-sum-product destination** (`agg = .sum` on an `f64` or
  undeclared destination): the reference `evalScatter` (`Eval/Scatter.lean`) then selected its
  algebra from `rhs.agg` alone and never consulted `decls`, so a Boolean/predicate-declared scatter
  destination silently diverged from the reference (checked backend selected `admittedAlgebraBool`;
  reference computed real sum) and was REJECTED at capability tier as `predicateScatterDest`,
  same way a tropical fill is refused — the honest report that no reference match existed, deferred
  to a future slice where the reference is taught to be dtype-aware (done by the reference-alignment
  slice; see the update below). The parity gate is the curated
  `scatterPrograms` corpus (`DifferentialTest.lean`, 9 accepted programs), checked bit-for-bit
  against the reference `Eval/Scatter.lean` evaluator over the real sum-product algebra. Still
  rejected, deliberately: a collision policy other than reject-on-collision
  (`scatterOptsNotAdmitted`), a non-identity nonlinearity on a scatter (`unsupportedScatterNonlin`),
  and a Boolean/predicate destination (`predicateScatterDest`); a tropical-algebra scatter's
  unwritten cells used to diverge from the reference (fill 0, not `∓∞`) and was not a parity-corpus
  entry (S3b: both backends start the cells at `0_K`, `∓∞`, and the closed form is the same). **Update (scatter-geometry slice A):** a top-level constant-affine slot (`Out[3]`) and a multi-axis slot (`Out[i+j]`) are now ADMITTED (`lowerArith` places a constant on a synthetic size-1 axis; a multi-axis row takes the exact-reach extent); both stay refused in scan-local scatter (`scatterOrAffineLhs`, `multiAxisScatterLhs`), and are not yet admitted in multi-writer groups (`multiWriterScatter`), nor collected into a declared box as a boxed single writer (such a writer runs with its derived shape and ignores the pinned declaration), nor in surface syntax (slice B). **Update (reference-alignment slice):** the reference now REJECTS a top-level
  `maxreduce`/`minreduce` scatter too (`scatterFillNotIdentity`), so the divergence is closed by a
  shared refusal, and `evalScatter` is now dtype-aware for predicate destinations (`combineFor`);
  the checked `predicateScatterDest` rejection is kept until the checked Boolean scatter is verified.
  (Update 2026-12-07, Slice B1: verified, and the rejection and its constructor are gone; see
  `papers/boolean_dest_scatter_record.md`. The live-producer count below predates that.)
  The experimental `jax_bridge` backend rejects a `.scatter` step categorically (`unsupportedStep`)
  — there is no JAX scatter execution. (Superseded by the JAX scatter slice: `affineReference`
  now renders and runs scatter steps; `einsumOnly` and the evidence path still refuse them. Since the
  tropical-scatter slice, 2026-12-06 (`papers/tropical_scatter_record.md`), real, max-plus and min-plus
  scatter with plain or Boolean-source reads run on JAX; since Slice B2, 2026-12-07, a Boolean destination does too.)
  (Superseded 2026-12-07, Slice B1: Boolean/predicate scatter destinations are admitted.) **Not** included at the time: Boolean/predicate scatter destinations — deferred, rejected at capability tier
  as `predicateScatterDest` rather than admitted; closing them required teaching the reference
  `evalScatter` to be dtype-aware (done), and now needs the checked Boolean scatter verified.
  Closed by `scatter_affine_lhs_writes.md`.
- **Affine scatter writes into scan state (S-B)** — positive one-axis affine placement with
  nonnegative bias is admitted in non-advancing state dimensions in both base and recurrence phases.
  The block computes a dense `AssignPlan` (including contraction) and `StateWriteMap` performs
  placement; no `BlockStep.scatter` exists. Multiple base contributions must be proven disjoint
  (equal-scale/different-residue is the new proof), recurrence still permits exactly one write per
  state, fill is zero, and collision policy is reject. Context-affine, multi-axis, scratch-scatter,
  predicate/nonlinear, non-default reduction, sign, extent, and overlap forms remain typed
  rejections. `DifferentialTest.scanScatterPrograms` pins seven source-generated cases across checked
  plan, legacy evaluator, and independent scan-free oracle. Closed by
  `2026-09-12-lhs-scatter-in-scans.md`.
- **Genuine binary32 (`f32`) execution of the scan-free assignment fragment** — admitted end to end,
  from source syntax to native materialized outputs. `tensor f32 X(i, j)` elaborates to the single
  extensible AST constructor `Decl.typedTensor TensorElementType String (List AxisSpec)`, which is
  tensor-bearing everywhere `Decl.tensor` is. A schedule selects ONE real precision
  (`scheduleStorageKind` over used names; `bool` contributes no constraint and an undeclared external
  is real `f64`), so an `f32` graph may contain Boolean tensors but never `f64` ones. `checkAssignF32`
  and `checkAssign` are two thin applications of one private `checkAssignCore`, differing at exactly
  four clauses — destination dtype admission, algebra table (`admittedAlgebrasForF32`), source dtype
  rule, and inline-unary admission — and the storage kind they record on `CheckedAssignPlan` /
  `CheckedEvalPlan` is what every worker and adapter door then refuses to cross.
  **`f32` means independently rounded binary32 at every primitive operation, never a binary64 run
  with a narrowed result**: values are `Float32`, constants decode from `ScalarConst.f32` via
  `Float32.ofBits`, and factor/reduction/term folds run through a carrier-specific `ScalarKernelOps`
  (`float32Ops` beside the existing `floatOps`) in the shared traversal. `runDenseAssignAt32` /
  `runDenseAssign32` / `runDensePlan32` execute it; `pack32` / `unpack32` / `runPreparedDense32` are
  the public named boundary over `DenseTensor32`, returning an `EvalReport32`. The container
  generalizations (`DenseTensorOf`, `NamedDenseEnvOf`, `EvalReportOf`) keep every existing Float alias
  and field name, so no Float API changed. Boolean tensors are an algebra tag over the *selected*
  carrier: the same non-binary min/max behavior, with `true`/`false` decoded to that carrier's exact
  one/zero rather than coerced.
  **Every other door is closed, fail-loud, and fixture-pinned**: the Float-backed workers, `pack` /
  `unpack` / `runPreparedDense`, and the block checker reject `.float32` evidence; the f32 workers
  and adapter reject Float-backed evidence (`storageKindMismatch`), each guard placed before its
  function's own pre-existing shape/arity/binding checks; the reference dense interpreter refuses any
  f32 graph permanently (`EvalError.unsupportedDtype` at `evalScheduled`, `evalAssignDtypedSeeded`,
  `evalPlain`, `evalStmtSliceSeeded`, `evalScan`); and the experimental `jax_bridge` backend rejects
  a `.float32` plan at all eight candidate/generator/renderer entries *before* node iteration,
  binding validation, evidence aggregation, or any Python emission — the zero-step, all-input f32
  plan is the case that makes a plan-level gate necessary, since every per-node check is vacuous
  there and the empty evidence fold is `orderedReference64`.
  **Update (F32-JAX shipped, `f32_jax_evalplan.md`):** the `affineReference` mode now runs binary32 (`orderedReference32`); `einsumOnly` stays refused at every door.
  **Update (F32-B shipped, `f32b_evalplan.md`):** f32 pointwise/axiswise nonlinearities and inline
  unary read factors are now admitted end to end too, natively in binary32 (native libm
  transcendentals, exact binary32 constants, same operation tree as the binary64 formula — never a
  binary64 run narrowed once). `checkAssignF32` admits the inline unary read; `prepareEvalPlan`'s
  Step D emits a real `.pointwise`/`.axiswise` two-step chain with the destination's own
  dtype/algebra; `checkPointwiseF32`/`checkAxiswiseF32` and `runDensePointwise32`/
  `runDenseAxiswise32` are the binary32 checker/worker siblings. A binary32 domain violation
  (`log`/`sqrt`/`recip`) raises `PositionalInputError.unaryDomain32 op bits slot`, the value's own
  bits at its own slot, newly live; `PlanError.unaryNotAdmittedForDtype` and
  `PositionalInputError.unaryNotAdmittedForStorage` (this row's own retired producers) are now
  producer-less rather than live. The `CapabilityError.unsupportedDtype` payload shapes
  `"{nm}: f32 nonlinearity"` and `"{nm}: f32 unary factor {ti}:{fi}"` have no producer left —
  `checkF32Stmt`'s nonlinearity match and factor loop that threw them are both deleted
  (`checkF32Stmt` itself deleted by F32-D) — but the constructor itself stays live for mixed
  storage (and, until F32-C closed it, f32 scan), so the 10/16/6 count above is unchanged.
  **Deliberately still rejected, with its own located `CapabilityError.unsupportedDtype`**: a
  schedule mixing `f32` with `f64` (F32-E, contingent — see the rationale above). Top-level scatter
  is admitted since F32-D; every scan form, including scan-local scatter, is admitted since F32-C
  (`f32c_evalplan.md`). The JAX backend's `affineReference` mode runs binary32 since F32-JAX (`orderedReference32`); `einsumOnly` stays binary64-only. **F32-JAX finding (F32-B §1.1):** on the authoring platform, native
  binary32 transcendentals (`expf`/`logf`/`sinf`/`cosf`/`tanhf`) are measurably NOT correctly
  rounded — they disagree with correctly-rounded binary64-then-narrow on up to ~1.7% of inputs by
  one ulp (`sin` the worst, `log` the best short of `sqrt`/`recip`, which are exact in both). F32-B
  chose native routines anyway (decision D1), because that is what real binary32 hardware and
  PyTorch actually run. This means "bit-exact parity with XLA" for a future F32-JAX transcendental
  cannot mean "matches a correctly-rounded reference" — XLA's own native float32 ops carry the same
  kind of libm-dependent rounding, so parity there has to mean "matches XLA's own native op",
  measured directly, not derived from a portable formula. Closed by `f32_evalplan.md` and, for
  nonlinearity/unary, `f32b_evalplan.md`.
- **Scan nodes** with at least one advancing axis — `scanNode` has no producer left in the compiler.
  Only `noAdvancingAxis` (an empty advancing-axis list) is still an error, and that is a genuine
  input error, not a capability gap.
- **Top-level and scan `.freeNorm`** LHS slots (a `·`-marked reduction axis).

## Related documents

- [`wave_f_capability_manifest.md`](wave_f_capability_manifest.md) — the Wave-F scan boundary in full
  (accepted / rejected scan constructs, corpus coverage).
- [`wave_c_capability_manifest.md`](wave_c_capability_manifest.md) — the scan-free `EvalPlan`
  boundary.
- [`wave_f_scanplan_proposal.md`](wave_f_scanplan_proposal.md) §1 — the "functionality still missing"
  table this inventory expands, kept current by the thread that changes the boundary.
- [`eval_ir.md`](eval_ir.md) — the eval-IR pipeline and backend-execution reference.
- [`predicate_boolean_backend_parity.md`](predicate_boolean_backend_parity.md) — detailed design and
  task division that closed the predicate-factor and axiswise-mask rows (Slice 5). Its own Task 4
  sketch for Boolean declared outputs is superseded by
  [`boolean_predicate_output_evalplan.md`](boolean_predicate_output_evalplan.md), the plan that
  actually closed that row.
- [`unary_factor_functions.md`](unary_factor_functions.md) — the plan that closed the unary-factor row.
- [`max_min_aggregation.md`](max_min_aggregation.md) — the plan that closed the max/min-aggregation row.
- [`f32_evalplan.md`](f32_evalplan.md) — the plan that closed the binary32 assignment row, split the
  old combined “`f32`; dynamic shapes” entry in two, and made `unsupportedDtype` a live family. It is
  also the authority on what binary32 does *not* yet cover (slices F32-B/C/D/E/JAX) and on why
  complex support is a scalar-domain decision rather than another dtype.
- [`boolean_predicate_output_evalplan.md`](boolean_predicate_output_evalplan.md) — the plan that
  closed the Boolean/predicate declared-output row and made the experimental JAX backend reject
  Boolean, tropical, unary, and contextful semantics rather than stamping them with reference
  evidence.
