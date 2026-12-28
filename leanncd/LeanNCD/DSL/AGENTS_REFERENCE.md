# DSL contract details

The [owner node](AGENTS.md) holds the summary. These details preserve boundary cases, consumer relationships and
fixture entry points needed when changing the DSL. They describe contracts, not pipeline history.

## Declarations and storage

`Stmt` is assign/scatter. `LHSSlot` is free/freeNorm/iterAt/iterNext/affine; `Nonlin` is identity,
pointwise or axiswise with an optional mask. `AxisSpec` carries a name and a UID.
`Decl` includes tensor, typedTensor, predicate, linear, typedLinear, axis and iter.
`TensorElementType` is f32/f64/complex64/complex128. `typedTensor` and `typedLinear` carry the element type;
introducing a new element type does not require another declaration constructor.

Read [f32_evalplan.md](../../../papers/f32_evalplan.md), sections 1.1–1.3, before extending element types.
Precision changes real representation; complex changes the scalar domain and cannot safely be erased by routing.
`buildDeclEnv` first calls `rejectComplexDecls`, used or unused (`unsupportedElementType name spelling`).
Forged environments are outside that invariant; placeholder complex arms of `storageConstraintOfDecl`/`dtypeOfDecl`
are not meaningful semantics. Direct declaration-reading doors also reject: `physicalizeForRoute`, `Eval.evalScatter`
and capability preflight. `routeCore` and environment-taking helpers are the named unguarded gaps.
The case-by-entry fixtures are `test/DSL/ComplexElementTypeTest.lean`.

`storageConstraintOfDecl` maps tensor/linear and their f32 forms to float32, explicit f64 forms to float64,
and predicates to none. Undeclared external real names also default to float32 (`storageConstraintOfName?`,
`dtypeOfDecl`). Predicate-only storage defaults remain float64. `scheduleStorageKind` visits used names in
`orderedExternalNames` order, reads then writes, scan scratch included, and reports the first conflict.
Unused declarations do not constrain it; a stray unused f32 declaration cannot reject an f64 program.

Four boundaries matter for unannotated real programs: no binary32 einsumOnly evidence; Float adapters reject a
float32 plan with storageKindMismatch; Float signatures can fail dtypeMismatch/storageKindMismatch; the binary64
reference evaluator refuses f32. Use `ofDenseInputs32ForDecls`/`runPreparedDense32`, or declare every real external f64.
See `../Eval/Plan/AGENTS.md`, `checkAssignF32`, `Dense32.lean` and `Adapter32.lean`.

The `tl_elem_type` category has `(behavior := symbol)` and `&"f32"`/`&"f64"`/complex keyword forms.
Preserve both: tensor/definition names may themselves be f64 or complex128.
Update spelling/isComplex, storageConstraintOfDecl, Eval/Plan/Signature.dtypeOfDecl, Syntax and Elab together.
Iteration axes require `iter l = N`; `axis l : ℕ = N` is not a scan declaration (`IterDeclTest`).
`declaredAxisSizes` reads optional axis sizes and iter sizes. Both `: ℕ` and `: ℝ` elaborate to the same axis declaration.

## Sorts and slot geometry

`SortAlgebra` has private tags/construction, opaque constants and one `ops` eliminator.
Its `display`, `stateAgg`, `destClass` and neutral contraction fields have no defaults.
`SortAlgebra.select` gives annotation priority: max/min select tropical sorts even into predicate destinations;
sum permits a predicate destination to select bool (`test/Eval/ContractTest.lean`).
`AggOp.algebra`, `isTropical`, `isPredicate`, and the admission/contraction tables derive from that owner.
Do not compare sort constants or branch on display to reconstruct a decision; `check-sort-fence.py` and the
sort-compare hygiene rule protect the boundary. Sort proofs/rfl stay in the owner; external checks use guards.
A new sort is automatically included in derived admission: `test/Laws/ContractionOwnerTest.lean` stays literal.

`Stmt.isSortNeutral`/`ownAlgebra?` and `writerVotes`/`writerSort?` own writer agreement.
Neutral empty sums abstain beside non-neutral writers; all-neutral groups vote by non-sum annotations.
Conflicting max/min or tropical/sum votes are not silently coerced.
`scanStateSorts`/`scanStateAlgebra`/`scanStateStmts` adopt the state's sort for neutral writers.
A nonlinear statement or colliding multi-axis LHS is not neutral.

`LHSSlot.view` returns free UID/norm, iterAt UID/literal, iterNext UID, normalized row or const.
`normalizeCoeffs` combines duplicate UIDs, drops zero coefficients and sorts by UID.
`placedUids`, `slotsRepeatAxis`, `affineWithoutSource`, `isIterNext`, `isScanSlot`, `slotsCarryIterSlot`,
plan scanOutputUids/scanPlacementUids and reference baseDimsSeparate consume it.
`idxDensify` instead preserves first-seen basis order, while agreeing numerically with normalization;
`test/DSL/SlotViewTest.lean` pins both properties.
Raw constants count as source-free affine slots; surface constants are lowered before state-scatter rewriting.

`LHSSlot.toReadIdx` erases affine slots and iteration distinction, so nonlinear scatter/iteration doors cannot split.
`producerSlots` removes freeNorm only from a nonlinear producer; the consumer retains it.
The only norm-value reader is Eval/Slots.normAxisUidOf, used before any physicalization.
Adding a later norm reader invalidates that safety argument. End-to-end normalization fixtures live in
`test/Eval/Plan/NonlinCompileTest.lean`.

## Scan contracts

`ScanStmt` is plain or node; `ScanStmt.scan` is a match-pattern alias, not a third constructor.
`ScanNode` carries name, axes, base, recur and isAffine; `stateNames` owns state discovery.
`ScanStmt` owns writes/outputs/reads/sourceStmts/inputReadFactors; `Stmt.readNames` and `idxToRow` live in Ast.
`finalizeScans` calls `analyzeScans`, `ScanAnalysis.check`, then `ScanAnalysis.assemble`.
Assembly returns `Except`: a recurrence-free component is `emptyScanOutputs`, named by its first base.
Roles plain/base/state/inter/straddle/post derive from statement shape, not stored annotations on each step.

A non-iter statement is per-step only if fed by a scan component whose axes it depends on.
Fed-ness is per component: a finished-state read used only by a later scan is not scratch of the earlier scan.
Other scan-dependent non-iter statements are post-scan publications; their free/pinned reads, contractions over
the finished scan axis and output-axis masks remain legal. A post statement cannot read per-step scratch.
The component loop's missingBaseCase/causalityViolation/inconsistentScanAxes/multi-component shapeMismatch
precede readsPerStepIntermediate. A fed statement spanning two components is shapeMismatch.
scanProjectionUnsupported applies to per-step statements whose own LHS carries the scan axis.
A different scan's base/step cannot read block-local scratch; preserve StructuralTest's
postTwoReadsInterStep/postTwoReadsInterBase and loweredStateReadByOtherScan exemption fixtures.
The `prec*` fixtures protect multi-defect priority.

Masks bind own free/freeNorm output axes and, only in a step body, the enclosing scan's live iteration axes.
Contracted/unbound axes and a base statement's pinned iteration axis fail maskAxisNotOutput, even when pinned at 0.
Post-scan masks over a free scan axis and a prior scan axis free in a later state are legal.
An Iverson factor or a data-mask input is separate from the axiswise where-mask form.
EvalPlan records maskContextRank and JAX stacks live-step include tables; hand-built contextual masks with no
step context remain refused. Multi-axis `affineReference` scans visit step rows in Dense order.
StructuralTest fixtures include maskBaseAtOne/maskContractedAxis/maskUnboundAxis,
maskInterScanAxis/maskStepScanAxis/maskOwnAxisAfterScan; ScanCompileTest.seededAxisZero pins live-coordinate use.

`propagateStepMasks` runs on both compilation paths before scheduling.
It appends a producer's complete mask as the final Iverson factor only for an identity/sum consumer reading scan
state, with no existing Iverson, no unary state read, identical read-index tuple, one producer and only free slots.
It is identity off that trigger and leaves causality to the unchanged checker.
Fixtures: `test/DSL/Pipeline/MaskPropagationTest.lean`, `jax_emit/ScanIversonRefusalTest.lean`.

State scatter rewrites each ScanNode.recur after scan grouping.
Trigger: a state writer has a multi-axis/repeated-axis row, or the state has multiple recurrence writers.
One scratch is emitted per non-commit writer, then one commit sums scratches and linear identity-row terms in
the state's own sort. A lone shifted/strided writer remains native. Linear states and mixed sorts are untouched.
Source-free affine rows also remain untouched: the reference refuses them and rewriting would admit them.
Surface `[=n]` is already a sourceful unit-axis row and is not that raw-constant case.
External-only scratch, or scratch reading another scan's finished state, must stay inside the current step.
Moving the rewrite before grouping would hoist it out and contract its iteration axis; treating every external
iteration-indexed read as scan-dependent would instead break legitimate contractions.
Causality checks the original recurrence, so the rewrite needs no look-ahead test.
`ScanNode.ofParts` derives name/affinity from the rewritten body.
Semantic test snapshots use `resolvedOf` in `test/Semantics/SourceSnapshotBuilder.lean`.
Record: [jax_scan_record.md](../../../papers/semantics/jax_scan_record.md), sections 37–43 and 45.

`readsIterAhead` tests net affine forms, not syntax: `2*t-t+1` is a future read like `t+1`.
For scan states the check concerns advancing dimensions; scaled affine state reads there are refused.
Scaled external reads and non-advancing state dimensions remain legal. Plan-only causality fixtures may need a
hand-built schedule (`test/Laws/LawsTest.lean`, handAhead).
Scratch diagnostics use recorded scratchOwners, never name suffix inference; a user may legitimately use
`Z__scatter`. Wrappers evalScheduled/prepareEvalPlan rename all failure/warning payloads once.
CompileError channels and invalidPlan are intentionally exempt. Keep renameScratch exhaustive across the shape,
reference, scan, nonlinearity, capability, signature, binding and compile-cause families;
free text uses renameIdents. See the sweep in `test/Eval/Plan/ScatterSurfaceTest.lean`.

## Collection and routing

Collection rewrites each writer T to private T#k followed by one full-domain collector in the agreed sort.
`Stmt.withAgg` adopts the sort for neutral writers; conflicts are multiWriterAlgebra.
Legacy bare groups retain positionwise UID agreement (writerShapeMismatch).
Bounded real/tropical groups admit normalized affine, multi-axis and lowered-constant rows through
scatterAffineClass/LHSSlot.collectable; predicates, raw constants and unlowered scatter-shaped assigns refuse.
`writerGroupBasis` selects distinct declared axes or the first ordinary bare assign, never an explicit scatter;
missing/duplicate basis errors remain multiWriterNeedsDeclaredShape/multiWriterRepeatedBasis.
`collectorShapeObligations` retains original shapes and whether every declared destination axis is pinned.
Pinned boxes permit fit-inside; otherwise extents agree exactly after inference.

`writerIndex` is the one association-list pass used by scanWriterConflict?, writerGroups, boxedSingleGroups and
scheduleAlgebras; frozen cbv certificates cannot reduce string hashing.
`WriterGroup.needsB5` is stored at discovery; `checkWriterGroup` returns a CheckedWriterGroup with group/sort/basis.
Scan conflicts, freshness and single-writer identity remain unchanged.
A single non-identity writer of a declared pinned box is collected by boxedSingleGroups/collectDefinitions.
Exclude unpinned/undeclared or predicate destinations, raw constant slots and destinations whose declared axis
is used as a source axis (`tensor Out(i); Out[2*i]` keeps derived reach, including transposed/identity forms).

`validateScheduled` rebuilds declarations, checks scheduled read ranks, then per-statement axis/predicate/tropical
rules in source order (scan base then recur), scan algebra agreement, sort casts, topology and collection.
checkPredicateOutput orders predicateNonlin, predicateAgg, predicateNonBoolean; checkTropicalOutput is shared with
source dtype validation. Workers use source sorts and neutral rewriting, not the schedule's test/validation table.
Source compile/route reject tropicalNonlin, not schedule-only scanStateAlgebraMismatch/sortCastUnsupported.
Direct hand-built route skips all three. Source `schedule` establishes readiness; capabilityPreflight and
orderedExtNames run only beyond the checked execution boundary.
Both execution doors consume collected statements and erase private names from results/bindings.
`CheckedScheduledProgram.privateNames` records those hidden writers; `shapeObligations` survives desugaring.
Readiness requires all writers; publication advances once per node, not for scratch writes.
A plain self-reader is cyclic; scan-internal recurrence is legal.

`route` uses desugarMultiWriters without a pinned box, not collectDefinitions/validateScheduled.
`PhysicalRouteProgram.logical` stores the collected schedule; private T#k steps remain in the routed diagram.
routableInOrder remains its topology gate. A plain writer plus reader-visible scan scratch is cyclic through
validateScheduled and multiWriterScan through direct desugaring.
Boxed writers whose reach exceeds the declaration may route yet fail native writerExtentExceedsBox, including
constant and multi-axis writers. Routed collectors retain no term structure or sort casts;
A+B and A*B can share a categorical presentation. The checked plan, not route, owns numerical semantics.
`PropertyOracle.independentRun` has a valid-source precondition and reaches shared validation through evalScheduled.
Record: [additive_s3b_record.md](../../../papers/semantics/additive_s3b_record.md).

Physicalization copies identity assign/scatter, splits ordinary pointwise/axiswise assigns into producer/consumer,
rejects nonlinear scatter/iteration-slot forms, and copies scans opaquely.
The exhaustive fragmentClass table and physicalizeOne_length_eq_fragmentWidth theorem protect accepted widths;
success-conditional proofs cannot protect rejection doors. Keep RouteWeaveTest fixtures 13–16 and scan F7/F8/F9,
plus test-side SplitRegression.splitStmt/splitNonlins as the independent route-equality leg.
Reference: [nonlinearity_split_pair_direct_lowering.md](../../../papers/nonlinearity_split_pair_direct_lowering.md).

## Surface placement and empty bases

Single-axis affine slots include `n*x`, `x+n`, `n*x+m`; multi-axis terms accept x or n*x with optional numeral bias.
Repeated coefficients are combined; zero coefficients remain syntactically legal.
`a+a` behaves as 2*a, and `0*a+b` places by b while summing collision axis a.
Lone `S[0*a]` refuses (zero extent); an all-zero multi-axis row can compile but fails range checks at execution
because its reach is the bias and it places at that bias. `[=k]` instead has extent k+1.
Surface constants lower to synthetic size-1 axes whose #const names are display-only.
Inside scans, constants require matching base/step extents; multi-axis placement refuses multiAxisScatterLhs.
Mirror new slot-form questions in `test/Semantics/Harness/Differential.lean` (declaredShapeWins) and OracleSortRules.

`∅` elaborates to an empty sum with identity nonlinearity, legal only when an iterAt slot is present.
The state sort supplies real zero, tropical negative/positive infinity or Boolean false; the marker itself cannot
choose tropical sort. A default-sum recurrence therefore gives real zero. Empty bases do not infer missing sizes.
Two empty writers with an unsized non-iteration axis still fail shape inference.
Hand-built ASTs can bypass the elaborator restriction; omission of the base remains missingBaseCase.
An empty key/value-cache base occupies a real zero slot that participates in a mask including slot zero;
softmax can assign it weight. ScanEmptyBaseTest pins routing equality to explicit bases with one fewer external.
Routing preserves neither scan body values nor initial-state semantics.

## Proof boundaries

`ThreadedComposed` carries steps, routing and nExternal; Wire distinguishes external/internal producer references.
`StMatP` carries domLen/codLen, coeffs and bias, with wellFormed/validate checks.
Load-bearing proofs include dedupByUid_uid_nodup, reindexing_wellFormed, buildNameToStep_lt/_slot_lt,
routeCore_routable, buildStep_wires_mapM, buildStep_inputWeaves, buildStep_output_fixedAxes,
buildStep_output_reducesOnlyContracted, buildExtIndex_injective/_lt_card.
`buildStep_output_fixedAxes` uses outputAxesConsistent and fixedAxesP_mapWeave_pos.
`buildStep_reindexings_codLen_eq_inputRank` needs upstream ScanStmt.readArityOk.
`outputAxesConsistent` compares coupled outputs, not base/recurrence slot order; changing slotWeave affects
Bridge/Agreement.wf_typeMatch/compile_wellFormed.
`assignUIDs_mapUID_covered`/`assignUIDs_eq_inline` preserve metadata and the full FreshM computation/error/state;
they are not a global freshness/injectivity theorem.
