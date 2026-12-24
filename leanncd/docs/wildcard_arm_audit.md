# Wildcard-arm audit

Read-only classification against local `main` at `313b6d11a`, measured 2026-12-20.
The authorized predecessor merges incorporate the `CompileError.scatterInScan`
deletion and root AGENTS trim; no
inventoried arm or its anchor changed from the initial `4445565fd` census.
No Lean source, default, UID, or plan representation is changed.

## Census and interpretation

`rg -c '^\s*\| _ =>' leanncd/LeanNCD` measures **92 arms in 26 files**,
unchanged from the brief. This is a lexical census, not all catch-alls:
inline arms and named catch-all variables are outside it.

Separately, **95 variants in 32 files** have a whole wildcard at a
comma-separated scrutinee position, or different whitespace around a single
wildcard. They include dependent type indices and unused proof arguments, not
only recovery branches. Their inventory is the non-exact lines matching
`^\s*\|\s*(.*?)\s*=>` with at least one comma-separated component equal to `_`
after stripping whitespace. Constructor payload binders (`.read _`, `cons _`)
and structured patterns (`_ :: _`, `_ + 1`) alone are not catch-all components.
This definition makes both inventories reproducible and disjoint.

**A — legitimate:** an open-value/shape case, or a deliberate uniform operation
on all remaining cases. **B — convert:** a closed-family consumer should force
a decision on a new constructor. **C — hides failure:** invalid data is
indistinguishable from a successful default. A default by itself is not evidence
of C: caller checks, documented semantics, and failure propagation matter.

Every B row below gives the *remaining patterns*, not the constructors of the
whole type. Its behavior-preserving expansion assigns **the identical current
RHS to each listed pattern**, preserving pattern precedence and existing inner
checks. For mixed types it also lists the open-shape alternatives needed for
coverage. “Same RHS” never authorizes a new rejection. C's behavior risk is
stated separately. A is not a request to convert.

## Type key (declared constructors, not classifications inferred from names)

Paths in the tables are relative to `leanncd/LeanNCD/`; line anchors name the
actual wildcard arm in this immutable source snapshot.

| Key | Scrutinee structure and constructors |
|---|---|
| L | Closed `LHSSlot`: `free`, `freeNorm`, `iterAt`, `iterNext`, `affine`; `DSL/Ast.lean` declaration. `affine` contains closed `IdxExpr`: `axis`, `const`, `scale`, `shift`, `affine`. |
| V | Closed `LHSSlotView`: `free`, `iterAt`, `iterNext`, `row`, `const`; `DSL/Ast.lean`. `row`'s coefficient list is open-length. |
| D | Closed `Decl`: `tensor`, `typedTensor`, `predicate`, `linear`, `typedLinear`, `axis`, `iter`; `DSL/Ast.lean`. |
| OD | `Option D`: closed `none`/`some` shell **and closed D payload**. Not classified as open merely because it is optional. |
| S | Closed `Stmt`: `assign`, `scatter`; `DSL/Ast.lean`. |
| N | Closed `Nonlin`: `identity`, `pointwise`, `axiswise`; `DSL/Ast.lean`. `axiswise` contains `Option BoolExpr` (`none`, `some`); `AggOp`: `sum`, `max`, `min` (`DSL/SortAlgebra.lean`). |
| F | Closed `Factor`: `read`, `iverson`, `unaryFn`; `DSL/Ast.lean`. |
| SC | Closed `ScanStmt`: `plain`, `node`; `DSL/Pipeline/Types.lean`. `.scan …` is a match-pattern alias for `.node …`, **not another constructor**. |
| R | Closed `ScanRole`: `plain`, `base`, `state`, `inter`, `straddle`, `post`; `DSL/Pipeline/Structural.lean`. |
| PS | Closed `PlanStep`: `local` (a `BlockStep`), `scan`; `Eval/Plan/RawStep.lean`. |
| BS | Closed `BlockStep`: `assign`, `pointwise`, `axiswise`, `scatter`; `Eval/Plan/RawStep.lean`. |
| CP | Closed `CheckedPlanStepEvidence`: `local` (a `CheckedLocalEvidence`: `assign`, `pointwise`, `axiswise`, `scatter`), `scan`; `Eval/Plan/EvalPlan.lean`, `Eval/Plan/Block.lean`. |
| W | Closed `WriteRowKind`: `pinned`, `free`, `advancing`, `strided`; `Eval/Plan/Scan.lean`; `Option W` additionally has `none`/`some`. |
| PA | Closed `PosPredArith`: `affine`, `mul`, `iabs`; `Eval/Plan/Kernel.lean`. |
| RR | Closed `ReadyResult`: `notReady`, `evaluated (Option V)`; `Semantics/Readiness.lean`. The nested `Option` has `none`/`some`, with generic scalar payload. |
| RO | Closed `ReadOutcome`: `at`, `const`, `reject`; `Semantics/Types.lean`. `Resolved` is separately `at`/`const`. |
| ANN | Closed `Ann`: `acc`, `pub`, `initZero`, `retire`; `Semantics/Plan/Syntax.lean`. `Command` is an open-length `List Ann`, not another enum. |
| PO | Closed `PlanOutcome`: `done`, `failed`, `stuck`; `Semantics/Plan/Step.lean`. |
| OUT | Closed executor `Outcome`: `complete`, `failed`, `blocked`, `exhausted`; `Semantics/ReferenceExecutor.lean`. |
| CE | Closed `CompileError`: `shapeMismatch`, `missingBaseCase`, `causalityViolation`, `overlappingScatter`, `undeclaredName`, `rankMismatch`, `predicateNonlin`, `predicateAgg`, `predicateNonBoolean`, `tropicalNonlin`, `scanStateAlgebraMismatch`, `sortCastUnsupported`, `cyclicDataflow`, `inconsistentScanAxes`, `emptyScanOutputs`, `scanProjectionUnsupported`, `readsPerStepIntermediate`, `maskAxisNotOutput`, `unsupportedNonlinScatter`, `unsupportedNonlinIterSlot`, `scanAxisNotIter`, `duplicateTensorDecl`, `unsupportedElementType`, `multiWriterScatter`, `multiWriterNeedsDeclaredShape`, `multiWriterRepeatedBasis`, `routeUnsupportedMultiWriter`, `multiWriterAlgebra`, `multiWriterScan`, `writerShapeMismatch`, `reservedNameCollision`; `Exec/Uid.lean`. |
| SY | Lean `Syntax`: `missing`, `node`, `atom`, `ident`; syntax-node kinds, strings, and child trees form an **open** grammar universe. A typed syntax quotation does not make these a Lean constructor enumeration of the DSL grammar. |
| SZ | Closed `SizeExpr`: `lit`, `var`, `add`, `sub`, `mul`, `div`; `Base/SizeExpr.lean`. |
| AT | Closed `AxisType`: `rawAxis`, `normAxis`, `natAxis`; `Acset/SBrInstance.lean`. |
| EX | Closed indexed `Expr`: `lit`, `read`, `iverson`, `binary`, `reduce`, `tab`, `at`, `prim`; `Semantics/Expr.lean`; indices are `Γ : Type`, `τ : Ty S`, valuation `Γ`. |
| COORD | `Shape = List Axis` (open length); `Coord [] = Unit`, `Coord (a :: sh) = Fin a.extent × Coord sh`; `Semantics/Types.lean`. |
| SLOTS | Indexed closed `Slots`: `nil`, `cons`; `Ref`: `here`, `there`; `Semantics/Source/Context.lean`. Empty shape excludes a reference by index. |

`Option Nat`, `Option Int`, optional arrays, and optional tensor records have
closed `none`/`some` shells but open payload values; a tuple is inspected component
by component. A list's `nil`/`cons` constructors do not make its length or numeric
elements a finite semantic enumeration.

## Exact-pattern inventory

### First: `Eval/Plan/Compile`

`prepareEvalPlanCore` validates the schedule and calls capability preflight before
`compileSteps`/`compileScan`. `checkScanBlockStmt` distinguishes assignments from
scatters: ordinary affine assignments are rejected, scratch scatter rows have
their own check. `analyzeScan` is also public and does not encode that preflight
in its argument type. Consequently its three `pure ()` arms are B, **not evidence
of a currently swallowed failure**: they perform narrowly targeted slot checks,
and geometry/placement checks follow.

| File:line | Enclosing function | Scrutinee type / closedness | Return | Verdict | Reason; exact expansion / behavior risk |
|---|---|---|---|---|---|
| `Eval/Plan/Compile.lean:885` | `analyzeScan` base slot loop | L, closed | `pure ()` | B | Remaining `.free`, `.freeNorm`; retained outputs do not violate this base pin/affine-context check. Expand those two with same RHS; no behavior change. |
| `Eval/Plan/Compile.lean:903` | `analyzeScan` recurrence slot loop | L, closed | `pure ()` | B | Remaining `.free`, `.freeNorm`, `.iterNext`; `.iterNext` is classified for state/scratch immediately afterward. Same RHS for all three; no behavior change. |
| `Eval/Plan/Compile.lean:940` | `analyzeScan` scratch retained-axis loop | L, closed | `pure ()` | B | Remaining `.iterAt`, `.iterNext`, `.affine`; earlier recurrence discipline rejects `iterAt`, advancing-scratch check rejects `iterNext`, affine checks have their own rule. Same RHS; no behavior change even at public direct calls. |
| `Eval/Plan/Compile.lean:741` | `retainedAxisPos` | L, closed | `false` | B | Remaining `.iterAt`, `.iterNext`, `.affine` are not retained output axes. Same RHS; no behavior change. |
| `Eval/Plan/Compile.lean:1791` | `prepareEvalPlanCore` | closed `EvalError` | throws shape-tagged `solveFailure`, retains warnings | B | Remaining `compile`, `unknownTensor`, `invalidSeed`, `unaryDomain`, `invalidNormAxis`, `scatterWriteOutOfRange`, `unsupportedScatterNonlin`, `invalidScanNode`, `unsupportedDtype`, `baseWriteNotAtBoundary`, `baseWritesOverlap`, `duplicateStateResult`, `duplicateScratchProducer`, `inconsistentStateExtent`, `scanWriteRowNotAdmitted`, `scanSeededAxisAsOutput`, `stateReadInBaseBlock`, `plainStatePinOutOfRange`, `unmarkedReductionAxis`, `multipleMarkedReductionAxes`, `inputIsDefined`. Current sizing producers are all `.shape`; this is a loud backstop, not successful recovery. Same throwing RHS for each; no behavior change. Future non-shape producers need their own reporting decision. |

### Remaining exact arms

| File:line | Enclosing function | Scrutinee type / closedness | Return | Verdict | Reason; exact expansion / behavior risk |
|---|---|---|---|---|---|
| `Bridge/AcsetCodec.lean:106` | `brOpOfIdx?` | `Nat`, open values (`zero`, `succ`) | `none` | A | Rejects tags outside 0–13; optional failure is preserved. The separate total `brOpOfIdx.getD .contract` is outside this arm. |
| `DSL/Ast.lean:294` | `buildDeclEnv` | D, closed | duplicate check, else insert declaration | B | `.tensor`, `.typedTensor`, `.predicate`, `.linear`, `.typedLinear`; complex types already rejected by `rejectComplexDecls`. Same check/insert RHS for each; no behavior change. |
| `DSL/Ast.lean:459` | `LHSSlotView.placedUids` | V, closed | `[]` | B | `.iterAt`, `.iterNext`, `.const`; no output-source UID. Same RHS; no behavior change. |
| `DSL/Ast.lean:469` | `LHSSlotView.sourceFree` | V with open coefficient list | `false` | B | `.free`, `.iterAt`, `.iterNext`, `.row _ (_ :: _)`; const and empty row handled. Same RHS; no behavior change. |
| `DSL/Ast.lean:476` | `LHSSlotView.isConst` | V, closed | `false` | B | `.free`, `.iterAt`, `.iterNext`, `.row`; not literal-constant slots. Same RHS; no behavior change. |
| `DSL/Ast.lean:482` | `LHSSlot.isIterNext` | V, closed | `false` | B | `.free`, `.iterAt`, `.row`, `.const`; not advancing. Same RHS; no behavior change. |
| `DSL/Ast.lean:488` | `LHSSlot.isScanSlot` | V, closed | `false` | B | `.free`, `.row`, `.const`; no iteration slot. Same RHS; no behavior change. |
| `DSL/Ast.lean:570` | `LHSSlot.collectable` | L, closed | `false` | B | `.iterAt`, `.iterNext`; raw constant affine is separately rejected. Same RHS; no behavior change. |
| `DSL/Ast.lean:618` | `LHSSlot.outExtent.affineExtent` | `List (Int × UID)`, open length/numeric values | `some legacy` | A | Only empty normalized coefficients remain after singleton and length ≥2 arms. All syntactic source axes were sized first; this is documented legacy constant-row extent, not recovery from a missing size. |
| `DSL/Ast.lean:652` | `DeclEnv.declAlgebra` | OD | `.real` | B | `none`, `some .tensor`, `some .typedTensor`, `some .linear`, `some .typedLinear`, `some .axis`, `some .iter`. Declared default sort for undeclared/non-predicate names, not an invented error recovery. Same RHS; no behavior change. |
| `DSL/Ast.lean:688` | `Stmt.isSortNeutral` factors match | `List F`, open length, closed elements | `false` | A | Empty or length ≥2 factors are not the single-read neutral writer, regardless of factor constructor. |
| `DSL/Ast.lean:689` | `Stmt.isSortNeutral` terms match | `List ProdTerm`, open length, record payload | `false` | A | Length ≥2 terms combine values and are not neutral; empty and singleton handled. |
| `DSL/Ast.lean:696` | `Stmt.ownAlgebra?` | OD | neutral → `none`, else `some (s.algebra env)` | B | `none`, `some .tensor`, `some .typedTensor`, `some .linear`, `some .typedLinear`, `some .axis`, `some .iter`; votes deliberately delegate to sort owner. Same RHS; no behavior change. |
| `DSL/Elab.lean:56` | `elabTLAxisSpec` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects non-axis-spec syntax; no guessed axis. |
| `DSL/Elab.lean:61` | `elabTLNamedShape` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects unsupported named-shape syntax. |
| `DSL/Elab.lean:70` | `elabTLLinearItem` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects unsupported linear-item syntax. |
| `DSL/Elab.lean:77` | `elabTLAxisDeclItem` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects unsupported axis-declaration syntax. |
| `DSL/Elab.lean:82` | `elabTLIterDeclItem` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects unsupported iteration-declaration syntax. |
| `DSL/Elab.lean:106` | `elabTLDecl` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects every unknown declaration production. |
| `DSL/Elab.lean:137` | `collectIdxTerms` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unsupported index expression fails rather than inventing coefficients. |
| `DSL/Elab.lean:156` | `elabTLPredTerm` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unsupported predicate arithmetic fails. |
| `DSL/Elab.lean:172` | `elabTLBoolExpr` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unsupported Boolean expression fails. |
| `DSL/Elab.lean:186` | `elabTLNonlin` pointwise keyword match | SY, open syntax kinds; quoted keyword category | `throwErrorAt kw` | A | Unknown pointwise keyword explicitly fails; closed grammar productions are not PointwiseFn constructors at this input. |
| `DSL/Elab.lean:194` | `elabTLNonlin` axiswise keyword match | SY, open syntax kinds; quoted keyword category | `throwErrorAt kw` | A | Unknown axiswise keyword explicitly fails, no silent op. |
| `DSL/Elab.lean:196` | `elabTLNonlin` outer match | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Rejects other nonlinearity syntax, including nonexistent pointwise mask form. |
| `DSL/Elab.lean:211` | `elabTLFactor` unary keyword match | SY, open syntax kinds; quoted keyword category | `throwErrorAt kw` | A | Unknown unary keyword fails; reciprocal is separately generated by division sugar. |
| `DSL/Elab.lean:213` | `elabTLFactor` outer match | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown factor syntax fails. |
| `DSL/Elab.lean:223` | `prodFactors` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown product syntax fails. |
| `DSL/Elab.lean:233` | `sumTerms` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown sum syntax fails. |
| `DSL/Elab.lean:241` | `elabTLAgg` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown aggregation syntax fails, no guessed sum. |
| `DSL/Elab.lean:251` | `elabTLRHS` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown RHS syntax fails. |
| `DSL/Elab.lean:259` | `elabTLAxisTerm` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown affine-axis term fails. |
| `DSL/Elab.lean:300` | `elabTLLHSSlot` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown LHS form fails. UID/name placeholders in accepted arms are separate, parked work. |
| `DSL/Elab.lean:317` | `elabTLStmt` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown statement syntax fails; accepted empty RHS has its own explicit base-only check. |
| `DSL/Pipeline/Collect.lean:68` | `plainAt?` | `Option SC`, closed payload | `none` | B | `none`, `some (.node _)`; absence/non-plain is intentional optional answer. Same RHS; no behavior change. |
| `DSL/Pipeline/Collect.lean:115` | `writerGroups` | `Option S`, closed payload | `false` | A | Both S constructors are explicitly accepted under `some`; only `none` remains. Optional lookup failure is not accepted as a writer. |
| `DSL/Pipeline/Collect.lean:121` | `Decl.tensorAxes?` | D, closed | `none` | B | `.axis`, `.iter`; not tensor-bearing declarations. Same RHS; no behavior change. |
| `DSL/Pipeline/Collect.lean:133` | `writerGroupBasis` | S, closed | `false` | B | `.scatter`; cannot be fallback ordinary assignment. Same RHS; no behavior change. |
| `DSL/Pipeline/Collect.lean:175` | `boxedSingleGroups` inner match | `Option S`, closed payload | `false` | A | Both statement constructors handled; `none` deliberately excludes an absent/non-plain writer. |
| `DSL/Pipeline/MaskPropagation.lean:35` | `freeSlotIdx?` | L, closed | `none` | B | `.iterAt`, `.iterNext`, `.affine`; cannot serve free output tuple. Same RHS; no behavior change. |
| `DSL/Pipeline/MaskPropagation.lean:44` | `maskedProducer?` outer match | S, closed | `none` | B | `.scatter`; rewrite is deliberately only assignment-producer sugar. Same RHS; no behavior change. |
| `DSL/Pipeline/MaskPropagation.lean:56` | `propagateTerm` factor search | F, closed | `none` | B | `.iverson`, `.unaryFn`; only a bare read gets a copied producer mask, with unary-state/iverson checks before search. Same RHS; no behavior change. |
| `DSL/Pipeline/ScheduledValidation.lean:29` | `eligible` | SC, closed | `false` | B | `.plain`; no own-scan internal-read exemption. Same RHS; no behavior change. |
| `DSL/Pipeline/ScheduledValidation.lean:144` | `scheduleAlgebras` declaration loop | D, closed | `pure ()` | B | `.tensor`, `.typedTensor`, `.linear`, `.typedLinear`, `.axis`, `.iter`; this loop seeds predicates only; writer votes follow. Same RHS; no behavior change. |
| `DSL/Pipeline/StateScatter.lean:106` | `scatterableAxes?` | D, closed | `none` | B | `.linear`, `.typedLinear`, `.axis`, `.iter`; no supported state-scratch declaration. Same RHS; no behavior change. |
| `DSL/Pipeline/StateScatter.lean:113` | `renameDecl` | D, closed | `none` | B | `.linear`, `.typedLinear`, `.axis`, `.iter`; rewriteGroup propagates optional refusal, unchanged source later faces normal checks. Same RHS; no behavior change. |
| `DSL/Pipeline/StateScatter.lean:134` | `iterKey` | L, closed | `none` | B | `.free`, `.freeNorm`, `.iterAt`, `.affine`; only advancing slots contribute iteration key. Same RHS; no behavior change. |
| `DSL/Pipeline/StateScatter.lean:143` | `isTermWriter` | L, closed | `false` | B | `.freeNorm`, `.iterAt`, `.affine`; cannot merge as identity-row commit terms. Rejected rewrite candidates remain unchanged, not erased. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:451` | `checkPredicateOutput` factor loop | F, closed | `pure ()` | B | `.read`, `.iverson`; no unary-domain/non-Boolean factor violation for this check. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:452` | `checkPredicateOutput` declaration match | OD | `pure ()` | B | `none`, `some .tensor`, `some .typedTensor`, `some .linear`, `some .typedLinear`, `some .axis`, `some .iter`; predicate-only rule, tropical rule follows separately. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:559` | `lowerConstSlots` | L with nested closed IdxExpr | append original `sl` | B | `.free`, `.freeNorm`, `.iterAt`, `.iterNext`, `.affine (.axis _)`, `.affine (.scale _ _)`, `.affine (.shift _ _)`, `.affine (.affine _ _)`; only literal constant affine is rewritten. Same RHS preserving original slot; no behavior change. |
| `DSL/Pipeline/Structural.lean:626` | `readsIterAhead` | `List (Int × UID)`, open length/numeric values | `false` | A | Empty or ≥2 net terms are not this singleton-axis causality predicate; general plan geometry is independently checked. No broad causality claim is inferred from this default. |
| `DSL/Pipeline/Structural.lean:645` | `Stmt.adoptBaseIterAxes` | L, closed | original `sl` | B | `.free`, `.freeNorm`, `.iterNext`, `.affine`; only base `iterAt` has a placeholder axis to adopt. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:794` | `ScanAnalysis.isStepIntermediate` | R, closed | `false` | B | `.plain`, `.base`, `.state`, `.post`; not intermediate roles. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:801` | `ScanAnalysis.stepScanAxes` | R, closed | `[]` | B | `.plain`, `.base`, `.straddle`, `.post`; no admitted step context here (straddle rejected by checkNoStraddle). Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:887` | `ScanAnalysis.checkMasks` output filter | L, closed | `none` | B | `.iterAt`, `.iterNext`, `.affine`; no free output UID; own step axes are added separately. Same RHS; no behavior change. |
| `Eval/Plan/EvalPlan.lean:190` | `checkPlan` bool-only storage search | PS, closed | `none` | B | `.local (.assign ..)`, `.local (.scatter ..)`, `.local (.pointwise ..)`, `.local (.axiswise ..)`; only scans have hidden block signatures. Fallback retains already-derived outer storage, and block checkers reject disagreement. Same RHS; no behavior change. |
| `Eval/Plan/Executable.lean:905` | `stepTiedToPreparedStep` | `Option CP`, closed payload | `false` | B | `none`, `some (.local (.scatter ..))`, `some .scan`, `some (.local (.pointwise ..))`, `some (.local (.axiswise ..))`; not an assign-kernel tie. Same RHS; no behavior change. |
| `Eval/Plan/Prepared.lean:186` | `rawPublicationSlots` assign lookahead | `Option PS`, closed payload | publish assignment destination | B | `none`, `some (.local (.assign ..))`, `some (.local (.scatter ..))`, `some .scan`; no fused nonlinearity consumes this assignment result. Raw IR uses syntactic adjacency intentionally. Same RHS; no behavior change. |
| `Eval/Plan/Scan.lean:382` | `soleConsumerMask` | `List BS`, open length, closed elements | `none` | B | `[]`, `_ :: _ :: _`, `[.assign _]`, `[.pointwise _]`, `[.scatter _]`; singleton axiswise already handled. No unique masked consumer means no guard certificate, not recovery. Same RHS; no behavior change. |
| `Eval/Plan/Scan.lean:851` | `checkScanCore` | `Nat`, open values | throws `multipleStepWritesForState` | A | Counts ≥2 are rejected; preceding 0/1 arms distinguish absent/unique write. |
| `Eval/Plan/Tables.lean:29` | `rowProjectionTarget` | `List (Nat × Int)`, open length/numeric values | `none` | A | Everything except singleton coefficient 1 is a non-projection. Failure feeds einsum rejection, not a fabricated map. |
| `Eval/Scan.lean:51` | `scratchImageLimit` | OD | `derived` | B | `none`, `some .linear`, `some .typedLinear`, `some .axis`, `some .iter`; documented derived-image fallback when no relevant declared box. Same RHS; no behavior change. |
| `Eval/Scan.lean:102` | `scanStateShapeOrFail` | L, closed | delegates `outExtent`, throws if unsized | B | `.free`, `.freeNorm`, `.affine`; shared owner handles extent; iteration slots handled above. Same RHS; no behavior change. |
| `Eval/Scan.lean:173` | `pinnedLit?` | V with open coefficient list | `none` | B | `.free`, `.iterNext`, `.row _ (_ :: _)`; no pinned literal. Same RHS; no behavior change. |
| `Eval/Scan.lean:178` | `strided?` | V with open coefficient list | `none` | B | `.free`, `.iterAt`, `.iterNext`, `.const`, `.row _ []`, `.row _ (_ :: _ :: _)`; singleton's scale/bias test stays in its earlier arm. Same RHS; no behavior change. |
| `Eval/Scan.lean:201` | `baseTouchesBoundary` | `Option L`, closed payload | `false` | B | `none`, `some .free`, `some .freeNorm`, `some .iterNext`, `some .affine`; no `iterAt 0` boundary witness. Missing dimension handled separately by `dims.any Option.isNone`. Same RHS; no behavior change. |
| `Eval/Scan.lean:287` | `checkScratchScatters` slot loop | L, closed | conditional `scanWriteRowNotAdmitted` throw | B | `.free`, `.freeNorm`, `.affine`; asks sourceFree owner, then full image range-check follows, including zero-step scans. Same RHS; no behavior change. |
| `Eval/Scan.lean:297` | `checkScratchScatters` statement loop | S, closed | `pure ()` | B | `.assign`; scatter-specific placement checks are not applicable, later state geometry still runs. Same RHS; no behavior change. |
| `Eval/Scan.lean:334` | `checkScanStructure` base slots | L, closed | `pure ()` | B | `.iterAt`, `.iterNext`, `.affine`; this check only rejects seeded free outputs; placement checks follow. Same RHS; no behavior change. |
| `Eval/Scan.lean:341` | `checkScanStructure` recurrence slots | L, closed | `pure ()` | B | `.iterAt`, `.iterNext`, `.affine`; same targeted seeded-free-output rule, not blanket admission. Same RHS; no behavior change. |
| `Eval/Scan.lean:489` | `evalScan` scratch branch | S, closed | insert raw slice into step environment | B | `.assign`; non-state assignment publishes local slice, whereas scratch scatter needs placement. Same RHS; no behavior change. |
| `Eval/SizeInfer.lean:70` | `scatterOutputShapes` | S, closed | unchanged map `m` | B | `.assign`; only scatter-produced shape enters this auxiliary map. Same RHS; no behavior change. |
| `Eval/SizeInfer.lean:161` | `inferAxisSizesCore` | `List (Int × UID)`, open length/numeric values | append deferred size constraint | A | Nonempty unknowns defer to solver; known-only path handled first. No guessed size. |
| `Eval/SizeSolve.lean:119` | `canonicalizeConstraint` | `Int`, numeric open values; `ofNat`, `negSucc` | `false` | A | After `negSucc`, nonnegative `ofNat` is not negative; sign normalization, no domain-family policy. |
| `Semantics/Plan/Memory.lean:245` | `evalValue` | RR, closed plus nested Option | `none` | B | `.notReady`, `.evaluated none`; failure/not-ready remain optional failure. `postAcc` requires every value isSome before `getD 0`. Same RHS; no behavior change. |
| `Semantics/Plan/Step.lean:95` | `valueOn` | RR, closed plus nested Option | `none` | B | `.notReady`, `.evaluated none`; `scanGroup` diagnoses both before execAcc calls `valuesOn` for commit. Same RHS; no behavior change. |
| `Semantics/Plan/Syntax.lean:87` | `Ann.groups` | ANN, closed | `[]` | B | `.pub`, `.initZero`, `.retire`; no accumulation groups. Same RHS; no behavior change. |
| `Semantics/Plan/Syntax.lean:91` | `Ann.blocks` | ANN, closed | `[]` | B | `.acc`, `.initZero`, `.retire`; no publication blocks. Same RHS; no behavior change. |
| `Semantics/Plan/Syntax.lean:95` | `Ann.inits` | ANN, closed | `[]` | B | `.acc`, `.pub`, `.retire`; no initialized addresses. Same RHS; no behavior change. |
| `Semantics/Plan/Syntax.lean:99` | `Ann.rets` | ANN, closed | `[]` | B | `.acc`, `.pub`, `.initZero`; no retired addresses. Same RHS; no behavior change. |
| `Semantics/Plan/Validity.lean:210` | `checkSteps` | `Option (List ANN)`, open length, closed elements | `true` | A | Only `none`, `some []`, `some (_ :: _ :: _)` remain: checkSteps is conditional singleton validation. checkPlan separately conjoins checkSingleton, which rejects non-singleton commands; in-range enumeration excludes none. Not hidden acceptance by checkPlan. |
| `Semantics/ReferenceExecutor.lean:53` | `Outcome.isExhausted` | OUT, closed | `false` | B | `.complete`, `.failed`, `.blocked`; not fuel exhaustion. Same RHS; no behavior change. |
| `Semantics/Source/Adapter.lean:101` | `resolutionOrigin` | CE, closed | empty `SourceOrigin` record | A | Generic unlocated origin for all errors except the two declaration-specific errors. resolveSource retains the exact original error in `.resolution e`; no error is swallowed and unknown location fields are Option, not invented coordinates. |
| `Semantics/Source/Admission.lean:882` | `LHSSlot.isFree` | L, closed | `false` | B | `.freeNorm`, `.iterAt`, `.iterNext`, `.affine`; bare-einsum admission is deliberately narrower than production. Same RHS; no behavior change. |
| `Semantics/Source/Context.lean:512` | `strictResolve` recursive result | RO, closed | `.reject` | B | `.const`, `.reject`; strictResolve currently produces only at/reject, so const cannot arise recursively. Same RHS; no behavior change; a new policy outcome needs deliberate treatment. |
| `Semantics/Source/RawCorrespondence.lean:165` | `rawPinned_fields` | D, closed | proof by `simpa … using h` | B | `.tensor`, `.typedTensor`, `.predicate`, `.linear`, `.typedLinear`; hypotheses describe no pinned axis for these declarations. Same proof for each; no runtime behavior change. |

## Separate variant inventory

For a tuple, “remaining” is relative to all preceding arms, not its full
cartesian product. Dependent proof-argument wildcards do not suppress an enum
case: the discriminating constructor stays explicit. They are included to make
the lexical variant count honest.

| File:line | Enclosing function | Scrutinee type / closedness | Return | Verdict | Reason; exact expansion / behavior risk |
|---|---|---|---|---|---|
| `Acset/Csv.lean:58` | `decodeUID` | `List String`, open length/strings | malformed-UID error | A | Only lengths other than 1/2 remain; malformed string fails. |
| `Base/BrWiring.lean:71` | `pickBy` | `(List α, α, membership proof)`, open α/length | `nomatch hmem` | A | Empty pool cannot contain any chosen wire; impossible proof, not a default wire. |
| `Base/BrWiring.lean:84` | `wiringBy` | `(List α, ∀ w ∈ tgt, w ∈ pool proof)`, open α/length | discard whole pool | A | Empty target needs no selection; proof argument uniformly irrelevant. |
| `Bridge/AcsetCodec.lean:191` | `encodeReindexing` | `List Nat`, open length/values | map nonzero coefficients to SampleRows | A | Nonempty row entries all encoded; bias-only row was separately encoded. |
| `Bridge/AcsetCodec.lean:278` | `lookupName` | `Option SZ`, closed payload | `none` | C | Missing dedicated name entry legitimately means no name, but a PRESENT normAxis name entry with `.lit`, `.add`, `.sub`, `.mul`, or `.div` also becomes nameless, indistinguishable from absence. Malformed external instance can reach the total decoder; encoded instances use `.var` or no entry (lookupName_from). Listing `none` and these `some` constructors with the same RHS is behavior-preserving; rejecting malformed entries changes the total decoding contract and proof/API surface (D11), so repair requires owner approval and is not part of B conversion. |
| `Bridge/AcsetCodec.lean:291` | `decodeWeaveAt` axis tag match | AT, closed | `.fixed` with lookupName/lookupSize | B | `.rawAxis`, `.normAxis`; decoder's explicit rule is natAxis sentinel vs every other fixed tag. Same RHS; no behavior change. Do not silently replace this rule with a new refusal. |
| `Bridge/Realize.lean:216` | `interpUpto` | `(Nat, i ≤ steps.length proof)`, open values | cast identity morphism | A | Zero-step fold ignores bound proof; successor arm remains explicit. |
| `DSL/Ast.lean:381` | `Stmt.iterInfo` | L, closed | `none` | B | `.free`, `.freeNorm`, `.affine`; no iteration slot. Same RHS; no behavior change. |
| `DSL/Ast.lean:414` | `LHSSlot.freeUID?` | L, closed | `none` | B | `.iterAt`, `.iterNext`, `.affine`; no free-placement UID. Same RHS; no behavior change; freeNorm already deliberately included. |
| `DSL/Ast.lean:421` | `LHSSlot.normUID?` | L, closed | `none` | B | `.free`, `.iterAt`, `.iterNext`, `.affine`; no reduction marker. Same RHS; no behavior change. |
| `DSL/Elab.lean:34` | `elabTLSize` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unsupported size syntax fails, accepted zero division has its own error. |
| `DSL/Elab.lean:39` | `elabTLAxisKind` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown axis-kind syntax fails. |
| `DSL/Elab.lean:51` | `elabTLElemType` | SY, open syntax kinds | `throwUnsupportedSyntax` | A | Unknown element-type word fails, no guessed precision. |
| `DSL/Pipeline/Collect.lean:177` | `boxedSingleGroups` outer match | `(List Nat, Option (List AxisSpec))`, open lengths/records | `none` | A | Not exactly one writer with declared axes: no boxed-single candidate; no source semantics dropped. |
| `DSL/Pipeline/Collect.lean:238` | `checkWriterGroup` | `(Option UID, Option UID)`, open Nat payloads | writer-shape error | A | Either absent free UID is a rejection, not ignored mismatch. |
| `DSL/Pipeline/Lowering.lean:160` | `ScanStmt.isAffineScan` | SC, closed | `false` | B | `.plain`; no affine scan flag. Same RHS; no behavior change. |
| `DSL/Pipeline/MaskPropagation.lean:43` | `maskedProducer?` inner match | `(N, Option (List IdxExpr))`, closed N/open optional length | `none` | B | `(.identity, _)`, `(.pointwise _, _)`, `(.axiswise _ none, _)`, `(.axiswise _ (some _), none)`; only masked axiswise plus a complete free tuple qualifies. Same RHS; no behavior change; Option is not automatically open here. |
| `DSL/Pipeline/MaskPropagation.lean:69` | `propagateRecur` | `(N, AggOp)`, both closed | unchanged assignment | B | `(.pointwise _, _)`, `(.axiswise _ _, _)`, `(.identity, .max)`, `(.identity, .min)`; sugar only rewrites identity/sum. Same RHS; no behavior change. |
| `DSL/Pipeline/ScheduledValidation.lean:35` | `topoSortFuel` | `(Nat, List SC, List SC, List String, List SC)`, open fuel/lengths | `acc ++ remaining` | A | Fuel exhaustion returns candidate order; validateScheduled independently checks isTopoOrdered and reports cyclicDataflow. Not silent cycle acceptance. |
| `DSL/Pipeline/ScheduledValidation.lean:36` | `topoSortFuel` | same tuple, open fuel/lengths | `acc` | A | After fuel-zero arm, positive fuel with empty remaining list is complete; unrelated all/emitted lists irrelevant. |
| `DSL/Pipeline/StateScatter.lean:226` | `desugarStateScatter` | `(Option D, Option SortAlgebra)`, closed payloads; SortAlgebra private owner | `pure ()` | A | Only either Option missing remains; every some/some pair tried rewriteGroup. No rewrite means source preserved for normal validators, not a fabricated state/sort. |
| `DSL/Pipeline/Structural.lean:234` | `declaredAxisSizes` | D with `axis`'s Option Nat | unchanged `m` | B | `.tensor`, `.typedTensor`, `.predicate`, `.linear`, `.typedLinear`, `.axis _ none`; tensor decls/unsized axes pin no size. Same RHS; no behavior change. |
| `DSL/Pipeline/Structural.lean:873` | `ScanAnalysis.checkCrossReads` | `(Option Nat, Option Nat)`, open component indices | `pure ()` | A | Missing own or producer scan component means this cross-component-only condition does not apply; checkPostReads/topology are separate checks. |
| `Eval/Contract.lean:201` | `isPredicateDest` declaration search | D, closed | `d.name == nm` | B | `.tensor`, `.typedTensor`, `.predicate`, `.linear`, `.typedLinear`; search tensor-bearing declarations only. Same RHS; no behavior change. |
| `Eval/Contract.lean:203` | `isPredicateDest` result match | OD | `false` | B | `none`, `some .tensor`, `some .typedTensor`, `some .linear`, `some .typedLinear`, `some .axis`, `some .iter`; only predicate dest is Boolean. Same RHS; no behavior change; preceding filter excludes axis/iter in actual calls. |
| `Eval/Nonlin.lean:253` | `checkNormMarkers` | `(N, List Nat)`, closed N/open count | `pure ()` | A | Nonlinearity constructor explicitly axiswise; preceding ≥2 marker arm leaves zero/singleton. Missing marker is handled by resolveNonlin (scatter rejects nonidentity separately). |
| `Eval/Nonlin.lean:254` | `checkNormMarkers` | `(N, List Nat)`, closed N/open count | unmarked-reduction-axis error | B | `(.identity, p :: _)`, `(.pointwise _, p :: _)`; axiswise cases consumed above. Same throwing RHS; no behavior change. |
| `Eval/Nonlin.lean:255` | `checkNormMarkers` | `(N, List Nat)`, closed N/open count | `pure ()` | B | `(.identity, [])`, `(.pointwise _, [])`; axiswise consumed above. Same RHS; no behavior change. |
| `Eval/Plan/Check.lean:139` | `constMatchesDtype` | `(ScalarDType, ScalarConst)`, both closed `f64`, `f32`, `bool` | `false` | B | `(.f64, .f32 _)`, `(.f64, .bool _)`, `(.f32, .f64 _)`, `(.f32, .bool _)`, `(.bool, .f64 _)`, `(.bool, .f32 _)`; rejects six off-diagonal pairs. Same RHS; no behavior change. |
| `Eval/Plan/Dense.lean:70` | `gatherFactorWith` | `(Option UnaryOp, Option α)`, closed unary shell/open scalar | `.ok (cell.getD pad)` | A | Unary absent; some/none cell both follow documented OOB padding. validateStore excludes missing store slots at worker entry. No unary-domain failure can exist in this branch. |
| `Eval/Plan/Executable.lean:566` | `einsumFactorPositions` | `(Option (Array Nat), Option Nat)`, open numeric/array payloads | `none` | A | Either accumulated failure or nonprojection propagates failure; no invented operand. |
| `Eval/Plan/Executable.lean:686` | `einsumTermLabelExtents` | `(Option Nat, Option Nat)`, open values | `.noOperand fi` | A | Missing extent/position is explicit refusal; mismatch separately records extents. |
| `Eval/Plan/Scan.lean:204` | `writesCollide` | `(Option W, Option W)`, closed W | `false` separation witness | A | FIRST row is explicitly none; every second row remains uniformly non-separating. Missing row conservatively means collision in outer negation, not an invented noncollision. Existing W cases on first component are already explicit. |
| `Eval/Plan/Scan.lean:273` | `guardLeafRows` | `(PA, PA)`, both closed | `[]` | B | `(.mul _ _, _)`, `(.iabs _, _)`, `(.affine _, .mul _ _)`, `(.affine _, .iabs _)`; nonlinear leaves yield no affine certificate, conservative refusal later. Same RHS; no behavior change. |
| `Eval/Plan/Types.lean:138` | `ContractionAlgebra.reduceConst` | `(ScalarDType, ZeroKind)`, closed; ZeroKind `zero`, `negInf`, `posInf` | `.bool false` | A | Bool constructor explicitly selected; documented total projection maps all three identities to false, and law pins that predicate sort never requests infinity. Not an unobserved carrier-error recovery. |
| `Eval/Scan.lean:188` | `baseDimsSeparate` pinned tuple | `(Option Int, Option Int)`, open values | try strided separation | A | Either pin missing; falls through to second geometric witness, not an invented result. |
| `Eval/Scan.lean:191` | `baseDimsSeparate` strided tuple | `(Option (Int × Int), Option (Int × Int))`, open values | `false` | A | No pair of strided witnesses: conservatively overlapping; checkScanStructure rejects overlap. |
| `Eval/Scan.lean:393` | `checkPlainStateReads` | `(Option (List Nat), Option DenseTensor)`, open lengths/record | `pure ()` | A | Not an available published state: pin-specific check inapplicable. Ordinary missing input is rejected by evaluation; no replacement tensor is returned here. |
| `Eval/SizeInfer.lean:154` | `inferAxisSizesCore` | `(Int, List (Int × UID))`, open numeric/length | optional padded-access warning | A | Fully known non-bare affine access uses documented padding, not hard equality; hard bare-axis conflict was checked above. |
| `Semantics/Interpret.lean:9` | `sequence` | `(n : Nat, A : Fin n → Type, dependent Option function)`, open index/type | `some` empty Fin function | A | Zero domain has no cells; no failing cell can be swallowed. |
| `Semantics/Interpret.lean:10` | `sequence` | same dependent tuple, open index/type | sequence head/tail, propagate none | A | Positive Nat case explicit, only type family ignored; every optional value checked. |
| `Semantics/Interpret.lean:23` | `footprint` lit arm | EX plus open Γ/τ/valuation | `[]` | A | Literal constructor explicit, no memory reads; indices/valuation unused. |
| `Semantics/Interpret.lean:24` | `footprint` read arm | EX plus open Γ/τ/valuation | at → address, const → `[]` | A | Read constructor explicit; Resolved at/const both explicitly handled. |
| `Semantics/Interpret.lean:28` | `footprint` iverson arm | EX plus open Γ/τ/valuation | `[]` | A | Predicate-valued function uses valuation, not tensor store. |
| `Semantics/Interpret.lean:29` | `footprint` binary arm | EX plus open Γ/τ/valuation | concatenate child footprints | A | Binary constructor explicit; both children traversed. |
| `Semantics/Interpret.lean:30` | `footprint` reduce arm | EX plus open Γ/τ/valuation | enumerate and collect body footprints | A | Reduce constructor explicit, all Fin indices covered. |
| `Semantics/Interpret.lean:32` | `footprint` tab arm | EX plus open Γ/τ/valuation | enumerate layout/body footprints | A | Tab constructor explicit, ignored type indices not policy cases. |
| `Semantics/Interpret.lean:35` | `footprint` at arm | EX plus open Γ/τ/valuation | child footprint | A | At constructor explicit; footprint conservatively includes child's reads. |
| `Semantics/Interpret.lean:36` | `footprint` prim arm | EX plus open Γ/τ/valuation | argument footprints | A | Prim constructor explicit, every registered argument traversed. |
| `Semantics/Interpret.lean:42` | `evalWith` lit arm | EX plus open Γ/τ/valuation | `some x` | A | Literal constructor explicit; ignoring valuation is literal semantics. |
| `Semantics/Interpret.lean:43` | `evalWith` read arm | EX plus open Γ/τ/valuation | store cell or constant | A | Read constructor explicit; optional missing cell remains none. |
| `Semantics/Interpret.lean:47` | `evalWith` iverson arm | EX plus open Γ/τ/valuation | `some` one/zero | A | Iverson constructor explicit; Boolean-to-algebra identity is its semantics. |
| `Semantics/Interpret.lean:48` | `evalWith` binary arm | EX plus open Γ/τ/valuation | child evaluations then combine | A | Binary constructor explicit; monadic none propagates. |
| `Semantics/Interpret.lean:52` | `evalWith` reduce arm | EX plus open Γ/τ/valuation | `foldValues` | A | Reduce constructor explicit; missing values propagate through fold. |
| `Semantics/Interpret.lean:54` | `evalWith` tab arm | EX plus open Γ/τ/valuation | sequence body then array function | A | Tab constructor explicit; missing body entries remain failure. |
| `Semantics/Interpret.lean:57` | `evalWith` at arm | EX plus open Γ/τ/valuation | evaluate child then index | A | At constructor explicit; child's failure propagates. |
| `Semantics/Interpret.lean:60` | `evalWith` prim arm | EX plus open Γ/τ/valuation | sequence arguments then registry apply | A | Prim constructor explicit; registry failure remains Option none. |
| `Semantics/Plan/Faults.lean:297` | `runFromE_error_R` | `(List Command, Nat, Memory, Running, ImplErr, Nat, Memory, three proof hypotheses, error equality)`, open command length/records | proof by contradictory empty error run | A | Empty run cannot produce injected command error; unused premises do not skip an outcome constructor. |
| `Semantics/Plan/Fusion.lean:40` | `execAnns_R` | `(List ANN, Nat, two Memory, Running, relation/refState/AnnOK/result proofs)`, open list/records | empty execution witness | A | Empty annotations need no per-annotation legality premise. |
| `Semantics/Plan/Fusion.lean:77` | `execAnns_failed` | `(List ANN, Nat, Memory, Running, OccRef, relation/refState/AnnOK/failure proofs)`, open list/records | contradiction proof | A | Empty annotations cannot yield semFail; ignored premises irrelevant. |
| `Semantics/Plan/Fusion.lean:204` | `PlanOutcome.Agree` | `(PO, PO)`, both closed | `False` | B | `(done, failed)`, `(done, stuck)`, `(failed, done)`, `(failed, stuck)`, `(stuck, done)`, `(stuck, failed)` including all constructor payloads; cross-kind outcomes disagree. Same RHS; no runtime behavior change. |
| `Semantics/Plan/Fusion.lean:252` | `runFrom_agree` | `(List Command, Nat, Memory, commands.drop equality proof)`, open list/records | agreement proof by simp | A | Empty tails finish both runs; index/shape proof not needed in base case. |
| `Semantics/Plan/Run.lean:53` | `foldlM_addAt_some` | `(List OccRef, Memory, all-slots-isSome proof)`, open list/records | existing memory and rfl | A | Empty commit performs no lookup, so premise irrelevant. |
| `Semantics/Plan/Run.lean:133` | `execAnns_not_stuck` | `(List ANN, Nat, Memory, Running, relation/refState/command proofs)`, open list/records | not-stuck proof | A | Empty fold is ok regardless of unused premises. |
| `Semantics/Plan/Run.lean:176` | `run_R` cons case | `(List Command, Nat, Memory, Running, drop/bound/relation/refState proofs)`, open list/records | recursive run dichotomy proof | A | Nonempty command constructor explicit; command lookup gives bound, so supplied bound proof not needed. |
| `Semantics/Plan/ScanHistory/Correctness.lean:23` | `prefix_model_R` | `(List Command, Nat, Memory, Running, segment/relation/refState proofs)`, open list/records | empty segment success witness | A | No commands need segment legality hypothesis. |
| `Semantics/Plan/Simulation.lean:875` | `step_failed` pub case | `(ANN, semFail equality, acc-only legality proof)`, closed ANN/open proof | contradiction proof by simp/split | A | Pub constructor explicit; execPub only ok/stuck, never semFail. |
| `Semantics/Plan/Simulation.lean:878` | `step_failed` init case | same tuple, closed ANN/open proof | contradiction proof | A | InitZero constructor explicit; init execution is ok, acc premise irrelevant. |
| `Semantics/Plan/Simulation.lean:879` | `step_failed` retire case | same tuple, closed ANN/open proof | contradiction proof | A | Retire constructor explicit; execution is ok, acc premise irrelevant. |
| `Semantics/Source/Admission.lean:84` | `resolveSourceSlots.go` | `(Shape, List UID, Nat)`, open lengths/values | `.ok` nil slots and equality | A | Empty aligned shapes need no slot position diagnostic. |
| `Semantics/Source/Admission.lean:93` | `resolveSourceSlots.go` | same tuple, open lengths/values | rank error at position i | A | One empty, one nonempty list remains; explicit mismatch failure. |
| `Semantics/Source/Admission.lean:313` | `coordLookup` | `(Shape, Coord sh, UID)`, COORD/open shape and UID | `0` | A | Documented total missing-UID lookup; empty context has no coordinate. formsSupport/supportShape and Slots lookup proofs ensure required UIDs are present before admitted affine evaluation. No unresolved-source repair added here. |
| `Semantics/Source/Admission.lean:317` | `coordValues` | `(Shape, Coord sh)`, COORD/open shape | `[]` | A | Empty coordinate has no values; Unit payload irrelevant. |
| `Semantics/Source/Admission.lean:327` | `coordAll_spec` | `(Shape, predicate, all-proof, Coord sh)`, COORD/open shape | given proof h | A | Empty coordinate explicitly unit; universally checking it is exactly given premise. |
| `Semantics/Source/Admission.lean:336` | `formsFit` | `(Shape, List WriteForm, UID valuation)`, open lists/numeric forms | `true` | A | Both empty means no coordinates to check. |
| `Semantics/Source/Admission.lean:338` | `formsFit` | same tuple, open lists/numeric forms | `false` | A | Exactly one empty list remains: rank mismatch rejects rather than invents coordinate. |
| `Semantics/Source/Admission.lean:353` | `coordOfForms` | `(Shape, List WriteForm, valuation, formsFit=true proof)`, COORD/open lengths | `()` | A | Both empty have unique Unit coordinate; proof/valuation irrelevant. |
| `Semantics/Source/Admission.lean:357` | `coordOfForms` mismatch left | same tuple, COORD/open lengths | absurd proof elimination | A | Empty shape/nonempty forms contradict formsFit premise. |
| `Semantics/Source/Admission.lean:358` | `coordOfForms` mismatch right | same tuple, COORD/open lengths | absurd proof elimination | A | Nonempty shape/empty forms contradict formsFit premise. |
| `Semantics/Source/Admission.lean:363` | `coordValues_ofForms` | `(Shape, List WriteForm, valuation, formsFit proof)`, COORD/open lengths | `rfl` | A | Both empty give equality of empty lists. |
| `Semantics/Source/Admission.lean:367` | `coordValues_ofForms` mismatch left | same tuple, COORD/open lengths | absurd proof elimination | A | Empty shape/nonempty forms is impossible under fit proof. |
| `Semantics/Source/Admission.lean:368` | `coordValues_ofForms` mismatch right | same tuple, COORD/open lengths | absurd proof elimination | A | Nonempty shape/empty forms is impossible under fit proof. |
| `Semantics/Source/Admission.lean:377` | `Ref.get_lookup` | `(Shape, Ref sh n, Nodup proof, Coord sh)`, indexed SLOTS/COORD | proof by simp | A | Ref.here constructor explicit; first coordinate lookup definitionally agrees, uniqueness proof irrelevant here. |
| `Semantics/Source/Admission.lean:387` | `Slots.values_project` | `(Slots ctx sh, Coord ctx)`, indexed closed SLOTS/open valuation | `rfl` | A | Slots.nil constructor explicit, empty target projection has no entries. |
| `Semantics/Source/Admission.lean:395` | `Slots.lookup_project` | `(Slots ctx sh, UID-list equality, Coord ctx, UID, UID membership proof)`, indexed SLOTS/open UID | contradiction proof | A | Slots.nil explicit; required membership in empty shape is impossible. |
| `Semantics/Source/Carrier.lean:29` | `Repr ExtVal.reprPrec` | `(ExtVal, Nat precedence)`, closed ExtVal `fin`, `negInf`, `posInf`/open Nat | `"-inf"` | A | NegInf constructor explicit; precedence does not affect atom rendering. |
| `Semantics/Source/Carrier.lean:30` | `Repr ExtVal.reprPrec` | same tuple, closed ExtVal/open Nat | `"+inf"` | A | PosInf constructor explicit; precedence irrelevant. |
| `Semantics/Source/Carrier.lean:128` | `selectCarrier` | `(List AggOp, List TensorElementType)`, open lists of closed elements (sum/max/min; f32/f64/complex64/complex128) | `pick .sum .f64` | A | Empty deduplicated aggregation list implies original keys empty, hence type list empty too. Documented empty-program selection uses fallible table lookup. |
| `Semantics/Source/Carrier.lean:131` | `selectCarrier` | same tuple, open list counts/closed elements | `.error (.mixedSorts as)` | A | After zero/singleton aggregation arms, ≥2 distinct aggregations remain, irrespective of type list; failure preserved. |
| `Semantics/Source/Context.lean:39` | `resolveRef` | `(Shape, UID, Nat extent)`, open lengths/values | unbound-UID error | A | Empty shape cannot bind UID, whatever requested extent. |
| `Semantics/Source/Context.lean:51` | `Slots.project` | `(Slots ctx sh, Coord ctx)`, indexed SLOTS/COORD | `()` | A | Slots.nil explicit; empty output coordinate unique. |
| `Semantics/Source/Context.lean:495` | `appendEquiv` | `(Shape, Shape)`, open lengths | unit/product equivalence | A | Empty prefix leaves rest unchanged; arbitrary suffix not an enum case. |
| `Semantics/Source/Context.lean:507` | `strictResolve` | `(Shape, RawCoord sh)`, open length/Int function | `.at ()` | A | Empty shape has no dimensions to validate; not accepting an invalid nonempty coordinate. |
| `Semantics/Source/Fiber.lean:80` | `Slots.projectWithin` | `(Slots source.axes sh, UID-support proof)`, indexed SLOTS | `()` | A | Slots.nil explicit; no requested UID can be missing in empty projection. |
| `Semantics/Types.lean:22` | `Coord.raw` | `(Shape, Coord sh)`, COORD/open shape | `Fin.elim0` function | A | Empty shape has no raw-coordinate index to query. |

## Verification judgments and parked scope

No exact arm was classified C. In particular the three scan `pure ()` arms,
checkSteps' `true`, declaration-sort defaults, optional geometric witnesses,
and valueOn/evalValue's `none` were checked against the relevant preconditions
and callers, not labeled from their RHS alone. This does **not** certify the
entire surrounding compiler or decoder: inline defaults, `getD`, placeholders,
and named catch-alls are explicitly outside this census.

The one C variant is a total-codec boundary issue, already constrained by D11.
Its malformed-present-name case is distinct from legitimate absence. Repair
would require an owner decision and a separate proof/API dispatch (roughly
one investigation plus one implementation dispatch); it is **parked**.
No `getD`, `uid := 0`, or plan-IR change is needed for this read-only goal.
Their broader audits remain the brief's separate, unrequested items.

**Premise corrected:** the Plan AGENTS Code Map describes three BlockStep cases,
but RawStep declares four, including scratch `scatter`. The declaration owns
this audit's constructor list; soleConsumerMask's B expansion includes scatter.
Updating that unrelated node row is parked (one small docs dispatch), not a
prerequisite for this audit and not a reason to change the IR.

Docs-only verification uses hygiene and build coverage, not builds, golden,
law mutants, or live-manifest execution. No source/test anchor moved.

## Counts per file and verdict

The following two tables are measured from the inventory rows, not estimated.
“Exact” and “variant” are separate populations; B conversion is still pending.

### Exact pattern: 92 arms, 26 files

| File | A | B | C | Total |
|---|---:|---:|---:|---:|
| Bridge/AcsetCodec.lean | 1 | 0 | 0 | 1 |
| DSL/Ast.lean | 3 | 9 | 0 | 12 |
| DSL/Elab.lean | 21 | 0 | 0 | 21 |
| DSL/Pipeline/Collect.lean | 2 | 3 | 0 | 5 |
| DSL/Pipeline/MaskPropagation.lean | 0 | 3 | 0 | 3 |
| DSL/Pipeline/ScheduledValidation.lean | 0 | 2 | 0 | 2 |
| DSL/Pipeline/StateScatter.lean | 0 | 4 | 0 | 4 |
| DSL/Pipeline/Structural.lean | 1 | 7 | 0 | 8 |
| Eval/Plan/Compile.lean | 0 | 5 | 0 | 5 |
| Eval/Plan/EvalPlan.lean | 0 | 1 | 0 | 1 |
| Eval/Plan/Executable.lean | 0 | 1 | 0 | 1 |
| Eval/Plan/Prepared.lean | 0 | 1 | 0 | 1 |
| Eval/Plan/Scan.lean | 1 | 1 | 0 | 2 |
| Eval/Plan/Tables.lean | 1 | 0 | 0 | 1 |
| Eval/Scan.lean | 0 | 10 | 0 | 10 |
| Eval/SizeInfer.lean | 1 | 1 | 0 | 2 |
| Eval/SizeSolve.lean | 1 | 0 | 0 | 1 |
| Semantics/Plan/Memory.lean | 0 | 1 | 0 | 1 |
| Semantics/Plan/Step.lean | 0 | 1 | 0 | 1 |
| Semantics/Plan/Syntax.lean | 0 | 4 | 0 | 4 |
| Semantics/Plan/Validity.lean | 1 | 0 | 0 | 1 |
| Semantics/ReferenceExecutor.lean | 0 | 1 | 0 | 1 |
| Semantics/Source/Adapter.lean | 1 | 0 | 0 | 1 |
| Semantics/Source/Admission.lean | 0 | 1 | 0 | 1 |
| Semantics/Source/Context.lean | 0 | 1 | 0 | 1 |
| Semantics/Source/RawCorrespondence.lean | 0 | 1 | 0 | 1 |
| **Total** | **34** | **58** | **0** | **92** |

### Variants: 95 arms, 32 files

| File | A | B | C | Total |
|---|---:|---:|---:|---:|
| Acset/Csv.lean | 1 | 0 | 0 | 1 |
| Base/BrWiring.lean | 2 | 0 | 0 | 2 |
| Bridge/AcsetCodec.lean | 1 | 1 | 1 | 3 |
| Bridge/Realize.lean | 1 | 0 | 0 | 1 |
| DSL/Ast.lean | 0 | 3 | 0 | 3 |
| DSL/Elab.lean | 3 | 0 | 0 | 3 |
| DSL/Pipeline/Collect.lean | 2 | 0 | 0 | 2 |
| DSL/Pipeline/Lowering.lean | 0 | 1 | 0 | 1 |
| DSL/Pipeline/MaskPropagation.lean | 0 | 2 | 0 | 2 |
| DSL/Pipeline/ScheduledValidation.lean | 2 | 0 | 0 | 2 |
| DSL/Pipeline/StateScatter.lean | 1 | 0 | 0 | 1 |
| DSL/Pipeline/Structural.lean | 1 | 1 | 0 | 2 |
| Eval/Contract.lean | 0 | 2 | 0 | 2 |
| Eval/Nonlin.lean | 1 | 2 | 0 | 3 |
| Eval/Plan/Check.lean | 0 | 1 | 0 | 1 |
| Eval/Plan/Dense.lean | 1 | 0 | 0 | 1 |
| Eval/Plan/Executable.lean | 2 | 0 | 0 | 2 |
| Eval/Plan/Scan.lean | 1 | 1 | 0 | 2 |
| Eval/Plan/Types.lean | 1 | 0 | 0 | 1 |
| Eval/Scan.lean | 3 | 0 | 0 | 3 |
| Eval/SizeInfer.lean | 1 | 0 | 0 | 1 |
| Semantics/Interpret.lean | 18 | 0 | 0 | 18 |
| Semantics/Plan/Faults.lean | 1 | 0 | 0 | 1 |
| Semantics/Plan/Fusion.lean | 3 | 1 | 0 | 4 |
| Semantics/Plan/Run.lean | 3 | 0 | 0 | 3 |
| Semantics/Plan/ScanHistory/Correctness.lean | 1 | 0 | 0 | 1 |
| Semantics/Plan/Simulation.lean | 3 | 0 | 0 | 3 |
| Semantics/Source/Admission.lean | 16 | 0 | 0 | 16 |
| Semantics/Source/Carrier.lean | 4 | 0 | 0 | 4 |
| Semantics/Source/Context.lean | 4 | 0 | 0 | 4 |
| Semantics/Source/Fiber.lean | 1 | 0 | 0 | 1 |
| Semantics/Types.lean | 1 | 0 | 0 | 1 |
| **Total** | **79** | **15** | **1** | **95** |

Post-integration gates (2026-12-20, local main `7502e5938` incorporated):
hygiene **OK**, 202 baselined hits in 48 (rule, file)
pairs, none new; build coverage **553 tracked Lean files**, 416 named by a
library, 117 imported only, 8 drivers, 12 allow-listed, **0 unexplained**.
The classification remains pinned to source snapshot `313b6d11a` above;
the subsequent predecessor's test registration changes coverage, not the
inventoried library arms or their anchors. Its R1 and H1/H2 status rows are
preserved without re-auditing that predecessor.
Programmatic stdlib verification checks all 187 row anchors, unique complete
coverage of the two inventories, and every per-file/per-verdict table total.
No new verification script is added. The Copilot session has no transcript
available to token-report.py: token totals/context peak are **unavailable**,
not claimed measured.

## Ranked conversion order (small, isolated consumers first)

1. **Single two-case classifiers:** `Outcome.isExhausted`, `writerGroupBasis`,
   `maskedProducer?` outer arm, `eligible`, `ScanStmt.isAffineScan`,
   `scatterOutputShapes`, scratch assignment dispatch. Tiny same-RHS expansions.
2. **AST slot/view projections and ANN accessors:** expand L/V and ANN consumers,
   keeping their existing intentional negative answers. Closely related,
   individually reviewable consumers; no new classification owner.
3. **Declaration consumers:** D/OD tables in Ast, Collect, StateScatter,
   Structural, Contract. Preserve absent-declaration semantics and complex-type
   preconditions; do not turn optional absence into a new diagnostic.
4. **Plan slot discipline:** the three `analyzeScan` pure arms first within this
   group, then retained-axis/shape/reference slot checks. Same-RHS expansions
   only; new rejections or check reordering would exceed B conversion.
5. **Mixed/nested pattern consumers:** soleConsumerMask, masked-producer tuple,
   norm-marker tuple, guardLeafRows, constMatchesDtype, publication lookahead
   and checked-step tie. More pattern coverage to inspect, but still no behavior
   change for any B row.
6. **Proof/spec consumers:** valueOn/evalValue, strictResolve, rawPinned_fields,
   PlanOutcome.Agree. Preserve optional failure and proof hypotheses; no
   deduplication of independent checks.
7. **Sizing error backstop:** `prepareEvalPlanCore`'s EvalError expansion last:
   largest constructor list and reporting-order sensitivity. Enumerating current
   cases is behavior-preserving; changing relabeling is a separate decision.
8. **Codec:** decodeWeaveAt's B expansion can be isolated, but the C lookupName
   repair is **not** a behavior-preserving conversion and requires owner approval.

Each B group needs its own focused evidence and golden gate when code is
eventually changed; this audit neither performs nor schedules those changes.

## Conversion status

The [current groups 4/5/7 status](#groups-4-5-and-7) completes all authorized
production B rows: 44 exact arms/18 files and 81 variants/27 files remain.

### Groups 1–3

Groups 1–3 convert **42 B arms: 35 exact and 7 variants**, preserving every
current RHS, guard and earlier pattern. `checkMasks` calls the existing
`LHSSlot.freeUID?` owner instead of repeating its free/freeNorm projection.
No rejection, declaration-absence semantic, diagnostic order, import or
representation changes. Callers and unfolding proofs were searched; the
`scatterOutputShapes` and `scheduleAlgebras` indexed certificates build
without repair. The inventory and anchors above remain the pinned snapshot.

| Group | Converted consumers |
|---|---|
| 1 | `writerGroupBasis`; `maskedProducer?` outer dispatch; `eligible`; `ScanStmt.isAffineScan`; `scatterOutputShapes`; `evalScan` scratch assignment; `plainAt?`; `checkScratchScatters` statement dispatch |
| 2 | AST `Stmt.iterInfo`, `LHSSlot.freeUID?`, `normUID?`, `isIterNext`, `isScanSlot`, `collectable`, and `LHSSlotView.placedUids`, `sourceFree`, `isConst`; `freeSlotIdx?`; `iterKey`; `isTermWriter`; `lowerConstSlots`; `Stmt.adoptBaseIterAxes`; `checkMasks` output filter; `scanStateShapeOrFail`; `pinnedLit?`; `strided?`; `baseTouchesBoundary`; `checkScratchScatters` slot dispatch; both `checkScanStructure` slot loops |
| 3 | `buildDeclEnv`; `DeclEnv.declAlgebra`; `Stmt.ownAlgebra?`; `Decl.tensorAxes?`; `scatterableAxes?`; `renameDecl`; `checkPredicateOutput` declaration dispatch; `declaredAxisSizes`; `scheduleAlgebras` declaration loop; both `isPredicateDest` matches; `scratchImageLimit` |

`plainAt?` and the scratch statement dispatch join group 1; the scratch/base/
recurrence slot loops join group 2. Otherwise unnamed B rows `propagateTerm`,
`checkPredicateOutput`'s factor loop, `ScanAnalysis.isStepIntermediate` and
`stepScanAxes` join group 5. All remaining production B rows are assigned to
groups 4/5/7; every Semantics row and both codec rows stay excluded.

Constructor probes use the real converted source, not a copied model.
Adding a `ScanStmt` constructor and rebuilding its owner produces a missing
`some` case at `plainAt?`. Adding `LHSSlot` and `LHSSlotView` constructors in
`Ast.lean` alone produces missing-case errors at all nine converted AST slot/
view consumers; a `Decl` constructor does so at all three converted AST
declaration tables. Each mutation is restored; single-file controls and the
existing targeted edge/accept tests pass. No probe, script, lint or mutation
manifest entry is added. Behavioral suites do not detect wildcard reintroduction;
the exact population is protected by the `wildcard-arm` hygiene ratchet.
Section G of the design rules records its broader limits.

Census at the groups 1–3 checkpoint, using the disjoint definitions above:
**57 exact arms in 23 files (A34/B23/C0)** and **88 variants in 29 files
(A79/B8/C1)**. Per-file counts at that checkpoint:

| File | Exact | Variants |
|---|---:|---:|
| `DSL/Ast.lean` | 3 | 0 |
| `DSL/Pipeline/Collect.lean` | 2 | 2 |
| `DSL/Pipeline/Lowering.lean` | 0 | 0 |
| `DSL/Pipeline/MaskPropagation.lean` | 1 | 2 |
| `DSL/Pipeline/ScheduledValidation.lean` | 0 | 2 |
| `DSL/Pipeline/StateScatter.lean` | 0 | 1 |
| `DSL/Pipeline/Structural.lean` | 4 | 1 |
| `Eval/Contract.lean` | 0 | 0 |
| `Eval/Scan.lean` | 0 | 3 |
| `Eval/SizeInfer.lean` | 1 | 1 |

At that checkpoint, the subsequent groups contain 19 production B arms:
group 4 has four, group 5 fourteen, group 7 one. They are converted below.
Quarantined Semantics and codec B rows account for the other 12; codec
`lookupName` is the single C variant; its accepted status under B4 is noted below.

### Groups 4, 5 and 7

These groups convert the final **19 authorized B arms: 13 exact and 6
variants**. The cumulative conversion is **61 arms: 48 exact and 13
variants**. Every earlier pattern, guard and RHS stays unchanged;
`retainedAxisPos` calls the existing `LHSSlot.freeUID?` projection.

| Group | Converted consumers |
|---|---|
| 4 | `analyzeScan` base-slot, recurrence-slot and scratch retained-slot loops; `retainedAxisPos` |
| 5 | `soleConsumerMask`; `maskedProducer?` inner tuple; `propagateTerm`; `propagateRecur`; both B arms of `checkNormMarkers`; `guardLeafRows`; `constMatchesDtype`; `rawPublicationSlots` lookahead; `stepTiedToPreparedStep`; `checkPlan` bool-only search; `checkPredicateOutput` factor dispatch; `ScanAnalysis.isStepIntermediate`; `stepScanAxes` |
| 7 | `prepareEvalPlanCore` sizing-error backstop: all 21 non-shape constructors of the 22-case `EvalError` family |

The required `LHSSlot` constructor probe runs on `Ast.lean` alone and fails
at its owners, including `freeUID?`; it does not demonstrate downstream
`Compile` errors. Supplemental single-file omitted-case probes fail at each
of the three converted `analyzeScan` loops. A new `ScanRole` fails both
converted role consumers. A new `EvalError`, after rebuilding its owner
handlers, is accepted by the old sizing wildcard but rejected by the
converted backstop with a missing-case error. All temporary source changes
are restored; owner files are byte-identical and rebuilt controls pass.
No new script, lint, test file, import or manifest entry is added.

Live mutant Q20's old/new fragments use the explicit `PlanStep` cases; its
bad outer-storage override and diagnostic pin are unchanged. Rerunning it
fails `ScanDense32Test` at the intended assertion, restores byte-identically
and passes the control. Live manifests are 26/26. Existing edge/accept and
parity controls pass, including 3832 ordinary and 17 scan cases; no proof
repair is needed. The exact population is protected by the `wildcard-arm`
hygiene ratchet; design-rules section G records the uncovered forms and
new-constructor exhaustiveness obligations.

Current census: **44 exact arms in 18 files (A34/B10/C0)** and **81 variants
in 27 files (A78/B2/C1)**. Per-file counts that move after groups 1–3:

| File | Exact | Variants |
|---|---:|---:|
| `DSL/Pipeline/MaskPropagation.lean` | 0 | 0 |
| `DSL/Pipeline/Structural.lean` | 1 | 1 |
| `Eval/Nonlin.lean` | 0 | 1 |
| `Eval/Plan/Check.lean` | 0 | 0 |
| `Eval/Plan/Compile.lean` | 0 | 0 |
| `Eval/Plan/EvalPlan.lean` | 0 | 0 |
| `Eval/Plan/Executable.lean` | 0 | 2 |
| `Eval/Plan/Prepared.lean` | 0 | 0 |
| `Eval/Plan/Scan.lean` | 1 | 1 |

No authorized production B row remains. The remaining 10 exact B rows are
Semantics and are retained under the B6 exception; the two variant B rows
are Semantics and codec respectively and stay unchanged. The single C
variant is codec `lookupName`, accepted under B4. Legitimate A rows, the
UID sentinel representation and the plan-IR design stay unchanged.

**Accepted exceptions**
- B6: the 12 exact Semantics arms (10 B, 2 A) stay quarantined and per-file ratcheted; revisit for production use or proof restructuring.
- The `lookupName` C row is an accepted exception, see B4 in [design_rules.md](design_rules.md); revisit for a real Lean-written acset CSV consumer.
