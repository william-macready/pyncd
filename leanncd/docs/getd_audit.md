# `getD` audit

Read-only classification of commit `0851f199d85469089c2b69ead2e6dc0bb092b936`,
measured 2026-12-21. Paths below are relative to `leanncd/LeanNCD/`.
No Lean source, default, error constructor, test, or representation changes.
The quarantined `Bridge/AcsetCodec.lean` and its D11 decision are outside scope.

## Census and interpretation

This follows [the wildcard-arm audit](wildcard_arm_audit.md): pin the snapshot,
define disjoint populations, give a type key and one row per occurrence, read
callers before classifying, reconcile per-file/verdict totals, and rank later
conversions separately from this evidence. The verdict letters have this
audit's meanings, not the wildcard audit's meanings:

- **A — in range by construction:** a named local invariant or checked caller
  establishes presence. This is a source inspection judgment, not a Lean theorem
  and not a promise about arbitrary direct calls to unchecked helper functions.
- **B — documented semantics:** absence has the stated mathematical meaning;
  the row cites its owning contract.
- **C — invents a value:** presence is not established, and the fallback
  substitutes a plausible coordinate or representation for missing data.
  C does not by itself establish an accepted wrong-answer program.

Anchors are **line:column of the `g` in `getD`**, one-based Unicode-character
columns at the pinned commit. The function name, not a moving line number,
is the durable lookup key. Multiple uses on one line get separate rows.
`rg -c getD` counts matching lines, including comments; it does not count uses.

| File | Matching lines | Literal occurrences | Executable uses | Comment mentions |
|---|---:|---:|---:|---:|
| `Eval/Plan/Compile.lean` | 67 | 78 | 71 | 7 |
| `Eval/Plan/Scan.lean` | 61 | 80 | 79 | 1 |
| `DSL/Pipeline/Structural.lean` | 12 | 12 | 12 | 0 |
| **Total** | **140** | **170** | **162** | **8** |

No string literal contains `getD` in these files. Comments are inventoried
separately below and do not receive executable A/B/C verdicts.

## Type key and caller invariants

The table's type column describes the lookup container and its element/value:

| Key | Type |
|---|---|
| AT | `Array TermPlan` |
| AI | `Array Int` |
| AN | `Array Nat` |
| AR | `Array (Array Int)` |
| AX | `Array AxisSpec` |
| AS | `Array String` |
| TS | `Array TensorSignature` |
| SI | `Array StateInfo` |
| SS | `Array StateSlot` |
| WR | `Array StateWriteMap` |
| RK | `Array (Option WriteRowKind)` |
| RKS | `Array (Array (Option WriteRowKind))` |
| WP | `Array (Nat × Array (Option WriteRowKind))` |
| WPS | `Array (Array (Nat × Array (Option WriteRowKind)))` |
| CAP | `Array (String × CaptureSource)` |
| AB | `Array Bool` |
| AON | `Array (Option Nat)` |
| DT | `Array (DenseTensorOf α)` |
| AV | `Array α` |
| LI | `List Int` |
| LC | `List (List UID)` |
| HN | `HashMap String TensorSlot` (`TensorSlot` is `Nat`) |
| HB | `HashMap String (Array (Nat × List LHSSlot))` |
| HR | `HashMap String (Nat × List LHSSlot)` |
| HT | `HashMap String TensorSignature` |
| HD | `HashMap String (List UID)` |
| ON | `Option Nat`, including `List.findIdx?` results |
| OI | `Option Int` from `HashMap UID Int` optional lookup |
| OA | `Option (Array Nat)` |
| OL | `Option (List AxisSpec)` |
| OS | `Option String` |

For defaults, **sig64** is exactly `{ shape := #[], dtype := .f64 }`,
**sig32** exactly `{ shape := #[], dtype := .f32 }`, and **emptyTensor**
exactly `{ shape := [], data := #[] }`. `default` means the actual
`Inhabited` value of that row's element type, not a semantic identity.
In particular `StateInfo`'s default is the empty-name, empty-shape f32 zero state.

The following caller facts are shared by rows, with the specific dependency
also stated in each row:

- **P — preparation/publication.** `prepareEvalPlanCore` runs
  `validateScheduled`, storage classification, capability preflight, signature
  checks, then `sizeSchedule`, before private `compileSteps`. Step B checks
  every required external signature. Slots are allocated at the current
  signature-table size and signatures are appended together with name
  publication. Both top-level `resolveSource` closures are called only for
  `RHSExpr.readFactors` names checked by `slotOf.contains` before allocation.
  `Factor.read?` includes both ordinary and unary reads, so the guard is not
  missing the unary case (`DSL/Ast.lean`, `Factor.read?`, `RHSExpr.readFactors`).
- **G — source scan geometry.** `analyzeScan` derives `ctxUids`, `axesA`,
  history and step extents from the same axis list. Base names come from
  `ScanNode.stateNames = (base.map Stmt.lhsName).eraseDups`
  (`DSL/Pipeline/Types.lean`). Every state gets one checked recurrence result:
  no repeated placement UID, exactly every context UID advancing, and no
  extras; all result-map keys are checked by `orphanBaseState` before geometry.
  Each placement has the same rank, each dimension map has `numAxes` entries,
  and each computed shape has one entry per slot. The placement array ends in
  a result entry, hence is nonempty even independently of base-map membership.
- **E — emission.** Private `compileScan` passes the successful analysis
  unchanged to `emitBase`, `emitStep`, `checkScanWrites`, `assembleScan`.
  The base availability pass admits only outer reads. The step availability
  pass admits state captures, outer captures, or scratch whose producer index
  is strictly earlier. Each scratch producer publishes its result slot before
  the next statement. State and scratch names are disjoint. Signature arrays
  grow, never shrink; emitted output slots and state indices are built in range.
- **R — source read geometry.** `checkScheduledReadRanks` checks declared,
  external and undeclared-produced read arities. `inferAxisSizesCore` checks
  supplied input shapes against read index counts before pairing dimensions.
  `residualizeAssignment` emits one coefficient row and bias per read index;
  `idxToRow` emits one coefficient per basis position. Earlier scan states'
  advancing dimensions index their published complete-history shapes.
- **K — checked scan.** `checkScanCore` bounds state destination slots and
  advancing dimensions; checks both blocks with `checkPlanBlockCore`; then
  checks captures, writes, initializers, write counts and causality in that
  order. `checkCaptures` bounds capture state/external indices and ties complete
  signatures. `checkWrites` bounds state indices, requires a valid block output,
  independently checks coefficient/bias ranks, then geometry, extents and pins.
  `checkAssignCore` establishes source-shape/rank, affine width, iteration
  partition, and Iverson-leaf widths; mask adaptation checks its own widths.
- **D — dense store.** `CheckedScanPlan` has a private constructor. The worker
  checks storage kind first, exact signature context second, exact outer-store
  length third. State arrays are maps of the checked state list and retain
  length under updates. `runDenseBlockOf` validates input shape and data length
  with `checkTensorFits`; its checked nodes preserve output shape/storage.
  `commitWrite` enumerates `allCoords out.shape`, hence its flat index is in the
  validated output buffer. This includes input-as-output blocks: the input
  validation, not an assignment-only assumption, supplies storage validity.
- **S — structural components.** `analyzeScans` starts from the nonempty
  iteration-UID sets of iteration statements. Merging preserves their union
  and never creates an empty component. A role index is either the successful
  component search or a successful `findIdx?` in the intermediate branch.
  `ScanAnalysis.check` calls `checkComponent` only over `List.range comps.length`;
  masks receive roles from that same analysis. A component need not contain a
  recurrence: this last distinction is the C case below.

These are caller-conditional invariants, not reasons to remove independent
checks or evidence ties. Assessment section 10 explicitly protects those
checks, causality guards, coordinate enumerator independence and error order.

## Executable inventory

### `Eval/Plan/Compile.lean`

| Anchor | Enclosing function | Type | Container / key or index | Default | Verdict | Reason |
|---|---|---|---|---|---|---|
| 281:25 | `checkPlainStatePins` | AT | `plan.terms`, `ti` | `default` | A | Loop is bounded by this same term array's size. |
| 287:36 | `checkPlainStatePins` | AI | `f.map.bias`, `d` | `0` | A | R: published state's advancing dimension is a read dimension; residual bias has one entry per read index. |
| 288:41 | `checkPlainStatePins` | AN | `f.sourceShape`, `d` | `0` | A | R: state-slot metadata and source shape come from the same published state signature. |
| 289:49 | `checkPlainStatePins` | AR | `f.map.coeffs`, `d` | `#[]` | A | R: advancing dimension is within read rank; residual rows follow read indices one-for-one. |
| 383:50 | `scanPlacementRows` | ON | `ctxUids.findIdx? (· == a.uid)` | `0` | A | G: bases reject `iterNext`; state results advance exactly the unique context UIDs; scratch rejects every `iterNext`. |
| 469:70 | `substitutePins` | OI | `pins[u]?`, basis UID `u` | `0` | B | Its docstring defines folding pinned contributions only; absent pins contribute zero and their coefficients remain in `residualCoeffs`. |
| 817:70 | `analyzeScan` | ON | `ctxUids.findIdx? (· == u)` | `0` | A | `firstDuplicateUID` returns a UID occurring in this very list, so its first index exists. |
| 823:76 | `analyzeScan` | AX | `axesA`, `i` | `default` | A | `historyExtents` is a successful `axesA.mapM`; the loop uses its equal size. |
| 827:33 | `analyzeScan` | AX | `axesA`, `i` | `default` | A | `i` comes from `Array.range numAxes`, with `numAxes = axesA.size`. |
| 827:66 | `analyzeScan` | AN | `stepExtents`, `i` | `0` | A | `stepExtents` maps the equal-length history array derived from `axesA`. |
| 862:41 | `analyzeScan` | HB | `baseOf`, base destination `nm` | `#[]` | B | G's documented classification groups every base statement by name; before the first insert its base-write group is empty. |
| 931:16 | `analyzeScan` | HB | `baseOf`, state name `st` | `#[]` | A | G: each state name comes from a base destination, all of which were inserted into `baseOf`. |
| 932:27 | `analyzeScan` | HR | `resultOf`, `st`, first projection | `(0, [])` | A | The preceding per-state `orphanBaseState` pass checked this exact key. |
| 932:57 | `analyzeScan` | HR | `resultOf`, `st`, second projection | `(0, [])` | A | The same per-state presence check precedes both projections; the map is unchanged. |
| 949:45 | `analyzeScan` | AI | `placementBias`, `d` | `0` | A | `scanPlacementRows` maps the same slot pairs into coefficients and biases. |
| 955:47 | `analyzeScan` | AI | `placementBias`, `d`, diagnostic | `0` | A | Same equal-length placement pair as the classifier immediately above. |
| 962:25 | `analyzeScan` | AX | `axesA`, `i` | `default` | A | Loop bound is `numAxes = axesA.size`. |
| 970:25 | `analyzeScan` | AN | `prev` advancing dimensions, `i` | `0` | A | G: every previous successful placement pushed exactly one dimension per context axis. |
| 970:42 | `analyzeScan` | AN | current `dims`, `i` | `0` | A | Current dimension loop completed `numAxes` successful pushes. |
| 972:25 | `analyzeScan` | AX | `axesA`, `i`, diagnostic | `default` | A | Diagnostic remains inside the `numAxes`-bounded loop. |
| 972:52 | `analyzeScan` | AN | `prev`, `i`, diagnostic | `0` | A | G: previous dimension array has exactly `numAxes` entries. |
| 972:68 | `analyzeScan` | AN | `dims`, `i`, diagnostic | `0` | A | Current dimension array has exactly `numAxes` entries. |
| 983:25 | `analyzeScan` | AN | previous shape `prev`, `p` | `0` | A | Loop is bounded by `prev.size`. |
| 983:46 | `analyzeScan` | AN | `dimShape`, `p` | `0` | A | Earlier rank-equality check and one extent per LHS slot give the same shape length. |
| 985:63 | `analyzeScan` | AN | `prev`, `p`, diagnostic | `0` | A | Same `prev.size`-bounded loop as the comparison. |
| 985:83 | `analyzeScan` | AN | `dimShape`, `p`, diagnostic | `0` | A | Same checked placement rank and shape length as the comparison. |
| 987:74 | `analyzeScan` | OA | `shape?` after placements | `#[]` | A | Placements always include the appended recurrence; its first successful iteration initializes the option. |
| 988:29 | `analyzeScan` | OA | `advDims?` after placements | `#[]` | A | The same nonempty successful placement traversal initializes the dimension option. |
| 1024:54 | `emitChain` | ON | `axisPos?` in axiswise arm | `0` | A | All three callers pass successful `resolveNonlinAxis`; its axiswise branch returns `some p` or throws. |
| 1088:40 | `emitBase` | AS | `baseCapNames`, `i` | `""` | A | Fold ranges over `baseInputCount = baseCapNames.size`. |
| 1090:15 | `emitBase` | TS | `outerSigs`, captured outer slot | `sig64` | A | P/E: every captured name is an already published outer slot tied to this signature table. |
| 1090:28 | `emitBase` | HN | `slotOf`, capture name `rn` | `0` | A | Availability pass matched `slotOf[rn]? = some _` before adding the capture. |
| 1096:47 | `emitBase` | ON | `stateNames.findIdx? (· == nm)` | `0` | A | G: every base destination is included in state names; analysis emits one `StateInfo` per name. |
| 1111:28 | `emitBase.resolveSource` | HN | `baseLocalOf`, read `name` | `0` | A | Every RHS read passed availability and was inserted as a base capture before emission. |
| 1112:20 | `emitBase.resolveSource` | TS | `sigsNow`, local capture slot `s` | `sig64` | A | Capture slots index the initial mapped signatures; later base emissions only append. |
| 1189:40 | `emitStep` | CAP | `stepCapNames`, `i` | `("", .state 0)` | A | Fold uses `stepInputCount = stepCapNames.size`. |
| 1196:28 | `emitStep` | SI | `states`, capture state index `si` | `default` | A | Capture index comes from successful state-name `findIdx?`; G aligns states with state names. |
| 1197:40 | `emitStep` | TS | `outerSigs`, `outerSlot` | `sig64` | A | External capture stores a slot obtained from the publication-tied outer name map. |
| 1226:32 | `emitStep.resolveSource` scatter arm | HN | `scratchNow`, read `name` | `0` | A | E: noncaptures are scratch with strictly earlier producers, whose branches already published result slots. |
| 1227:22 | `emitStep.resolveSource` scatter arm | TS | `sigsNow`, resolved `s` | `sig64` | A | Capture signatures exist initially; scratch publication follows its signature push; arrays only grow. |
| 1255:30 | `emitStep.resolveSource` assignment arm | HN | `scratchNow`, read `name` | `0` | A | E's availability pass covers all read factors, including unary reads, before either emission branch. |
| 1256:20 | `emitStep.resolveSource` assignment arm | TS | `sigsNow`, resolved `s` | `sig64` | A | Captures and earlier scratch result slots are within this accumulated signature table. |
| 1279:32 | `emitStep` | HR | `resultOf`, state `st` | `(0, [])` | A | Analysis checked every state's result key before returning E's unchanged analysis. |
| 1280:33 | `emitStep` | HN | `resultSlotOf`, `st` | `0` | A | Every state's unique recurrence used the non-scratch branch and published its result before this loop. |
| 1281:34 | `emitStep` | TS | `stepSigs`, `outSlot` | `sig64` | A | `emitChain` returned this allocated result slot; its signatures were installed before publication. |
| 1314:27 | `checkScanWrites` | SI | `states`, base `w.stateIndex` | `default` | A | E: base indices are successful state-name searches over G's aligned state array. |
| 1317:25 | `checkScanWrites` | SI | `states`, base `w.stateIndex` | `default` | A | Same base-emitter construction; no intervening write/index mutation. |
| 1320:31 | `checkScanWrites` | RKS | `baseWriteRows`, `wi` | `#[]` | A | Row arrays are a map of `baseWrites`, whose size bounds `wi`. |
| 1324:17 | `checkScanWrites` | TS | `baseSigs`, `w.outputSlot` | `sig64` | A | Each base write uses the allocated result slot returned by its `emitChain`. |
| 1328:18 | `checkScanWrites` | RK | `rows`, `d` | `none` | A | Loop is bounded by this same row array's size. |
| 1334:53 | `checkScanWrites` | AN | `stateShape`, `d` | `0` | A | `writeRowKinds` was called with this state's shape size, hence equal row count. |
| 1334:70 | `checkScanWrites` | RK | `rows`, `d`, single-row predicate | `none` | A | Same row-size loop; the preceding match already found `some (.pinned lit)`. |
| 1336:73 | `checkScanWrites` | AN | `stateShape`, `d`, diagnostic | `0` | A | Same state-rank row array and dimension as the failed pin predicate. |
| 1345:24 | `checkScanWrites` | WR | `baseWrites`, `wi` | `default` | A | Filter input is `Array.range baseWrites.size`. |
| 1345:87 | `checkScanWrites` | RKS | `baseWriteRows`, `wi` | `#[]` | A | Mapped row array retains exactly the base-write array's size. |
| 1350:26 | `checkScanWrites` | WP | `mine`, `a` | `(0, #[])` | A | Outer pairwise loop uses `mine.size`. |
| 1351:26 | `checkScanWrites` | WP | `mine`, `b` | `(0, #[])` | A | Inner pairwise loop independently uses `mine.size`. |
| 1355:25 | `checkScanWrites` | WR | `stepWrites`, `wi` | `default` | A | Loop bound is `stepWrites.size`. |
| 1356:25 | `checkScanWrites` | SI | `states`, step `w.stateIndex` | `default` | A | Step emitter enumerates state names in G's aligned state order. |
| 1358:17 | `checkScanWrites` | TS | `stepSigs`, `w.outputSlot` | `sig64` | A | E: state result slots were allocated and published by `emitChain`. |
| 1398:55 | `assembleScan` | HN | `slotOf`, indexed base capture name | `0` | A | E's base pass checked the exact names against this unchanged outer map. |
| 1398:74 | `assembleScan` | AS | `baseCapNames`, `i` | `""` | A | Capture assembly maps `Array.range baseInputCount`, the array's size. |
| 1405:51 | `assembleScan` | CAP | `stepCapNames`, `i` | `("", .state 0)` | A | Capture assembly maps `Array.range stepInputCount`, the array's size. |
| 1419:72 | `assembleScan` | SI | `states`, causality witness `si` | `default` | A | E: state capture indices come from state-name searches and raw states map the same `states`. |
| 1454:27 | `compileSteps` | HT | `sig.tensors`, external `nm` | `sig64` | A | P: Step B matched every name in the exact `extOrder` passed here. |
| 1507:38 | `compileSteps.resolveSource` scatter arm | HN | `slotsNow`, read `name` | `0` | A | The scatter branch checked every RHS read with `slotOf.contains` before snapshotting this map. |
| 1508:33 | `compileSteps.resolveSource` scatter arm | TS | `sigsNow`, `sourceSlot` | `sig64` | A | P: each published map slot was allocated by an accompanying signature append. |
| 1558:38 | `compileSteps.resolveSource` plain arm | HN | `slotsNow`, read `name` | `0` | A | Explicit read-name assertion precedes resolver construction; topology is also checked at preparation. |
| 1559:33 | `compileSteps.resolveSource` plain arm | TS | `sigsNow`, `sourceSlot` | `sig64` | A | The publication invariant ties the asserted name to an allocated signature, not just an arbitrary Nat. |
| 1599:52 | `compileSteps` | TS | `compiled.stateSigs`, `si` | `sig32` | A | `assembleScan` maps the same state array into names and signatures; loop uses name-array size. |
| 1603:67 | `compileSteps` | OA | `compiled.raw.states[si]?.map advancingDims` | `#[]` | A | Raw states also map that same state array; optional indexing cannot miss within the name loop. |

### `Eval/Plan/Scan.lean`

| Anchor | Enclosing function | Type | Container / key or index | Default | Verdict | Reason |
|---|---|---|---|---|---|---|
| 60:49 | `writeRowKinds` | AR | `w.map.coeffs`, `d` | `#[]` | A | K checks exact state rank before calling; compiler caller builds one placement row per rank-checked state slot. |
| 60:73 | `writeRowKinds` | AI | `w.map.bias`, `d` | `0` | A | K independently checks bias rank; compiler placement builder maps the same slot pairs into biases. |
| 70:36 | `baseWriteTouchesBoundary` | RK | `rows`, advancing dimension `d` | `none` | A | K bounds every advancing dimension within state rank; compiler G derives it from a successful LHS position search. |
| 112:56 | `stepWriteRowsOk` | RK | `rows`, advancing dimension `d` | `none` | A | K bounds advancing dimensions before write checks; rows have exactly state rank. |
| 127:41 | `outputRowExtent` | AN | `outputShape`, free position `p` | `0` | A | Checker calls after ordered-cover geometry admission; compiler free-row indices come from its output-UID basis. |
| 140:96 | `outputRowExtentsAgree` | AN | `stateShape`, row index `d` | `0` | A | K: `writeRowKinds stateShape.size` returns exactly one row per state dimension. |
| 152:36 | `firstExtentMismatch` | AN | `stateShape`, `d`, comparison | `0` | A | Both compiler callers pass rows classified using this state's shape size. |
| 152:90 | `firstExtentMismatch` | AN | `stateShape`, `d`, payload | `0` | A | Same state-rank row enumeration as the comparison. |
| 176:63 | `pinnedLiteralsInRange` | AN | `stateShape`, pinned row's `d` | `0` | A | Checker rows equal state rank; compiler's single-row calls explicitly pair one row with its own extent. |
| 193:19 | `writesCollide` | RK | `rowsA`, `d` | `none` | A | Loop is `List.range rowsA.size`. |
| 193:38 | `writesCollide` | RK | `rowsB`, `d` | `none` | A | Both callers compare writes of one state; each row array has that same state rank. |
| 225:38 | `stateReadCausal` | AR | `f.map.coeffs`, `advancingDims[i]` | `#[]` | A | Indexed profile uses checked source rank and its required two-row state shape; no unchecked production caller. |
| 225:58 | `stateReadCausal` | AN | `advancingDims`, `i` | `0` | A | Enumeration bound is `advancingDims.size`. |
| 226:19 | `stateReadCausal` | AI | `f.map.bias`, `advancingDims[i]` | `0` | A | Indexed profile requires the checked state read's two-row map; advancing dimension is literal 1. |
| 226:39 | `stateReadCausal` | AN | `advancingDims`, `i`, bias index | `0` | A | Same bounded enumeration as the coefficient lookup. |
| 226:64 | `stateReadCausal` | AN | `contextPos`, `i` | `0` | A | The leading short-circuit equality requires context and advancing arrays to have equal size. |
| 234:27 | `maxSlotOffset` | AI | `row`, `p`, sign test | `0` | A | Fold runs over `List.range row.size`. |
| 235:20 | `maxSlotOffset` | AI | `row`, `p`, contribution | `0` | A | Same row-size-bounded fold. |
| 235:49 | `maxSlotOffset` | AN | `shape`, coefficient position `p` | `1` | A | K validates read/guard width against iteration shape; compiler residual rows use exactly that basis width. |
| 243:7 | `causalAdvancingRowIn` | AI | `row`, `ctxPos` | `0` | A | K's partition bounds context positions within iteration width; compiler emits an initial context range within its basis. |
| 244:58 | `causalAdvancingRowIn` | AI | `row`, `p` | `0` | A | Predicate enumerates `List.range row.size`. |
| 252:57 | `stateReadCausalIn` | AR | `f.map.coeffs`, `advancingDims[i]` | `#[]` | A | Checked source rank and advancing dimensions refer to the same captured state signature; compiler R supplies the same relation. |
| 252:77 | `stateReadCausalIn` | AN | `advancingDims`, `i` | `0` | A | Enumeration is `Array.range advancingDims.size`. |
| 253:19 | `stateReadCausalIn` | AI | `f.map.bias`, `advancingDims[i]` | `0` | A | K checks read bias rank; R constructs the same number of biases as state read indices. |
| 253:39 | `stateReadCausalIn` | AN | `advancingDims`, `i`, bias index | `0` | A | Same advancing-size enumeration. |
| 253:64 | `stateReadCausalIn` | AN | `contextPos`, `i` | `0` | A | Leading size equality short-circuits mismatched context arrays. |
| 294:7 | `guardCertifiesRow` | AI | `row`, `ctxPos` | `0` | A | K/R bound context positions within the read's iteration-basis width. |
| 294:38 | `guardCertifiesRow` | AI | `g.coeffs`, `ctxPos` | `0` | A | Guard leaves are full-width checked Iverson leaves or width-checked mask-adapter output. |
| 296:47 | `guardCertifiesRow` | AI | `row`, `p` | `0` | A | Production read and guard rows both have iteration-shape width, so their maximum width is that same width. |
| 296:73 | `guardCertifiesRow` | AI | `g.coeffs`, `p` | `0` | A | Same full-width guard construction; `p < max row.size g.coeffs.size` is in both arrays here. |
| 297:70 | `guardCertifiesRow` | AI | `row`, sum-row position `p` | `0` | A | K/R establish equal read and guard widths before this max-width sum. |
| 297:90 | `guardCertifiesRow` | AI | `g.coeffs`, sum-row position `p` | `0` | A | Same equal-width caller invariant; no missing coefficient is needed on admitted calls. |
| 310:29 | `stateReadCausalGuarded` | AR | `f.map.coeffs`, `advancingDims[i]` | `#[]` | A | K ties capture state rank to checked source map rank; compiler R emits matching state-read rows. |
| 310:49 | `stateReadCausalGuarded` | AN | `advancingDims`, `i` | `0` | A | Enumeration bound is this exact advancing array's size. |
| 311:28 | `stateReadCausalGuarded` | AI | `f.map.bias`, `advancingDims[i]` | `0` | A | Same state/read rank tie; K checks bias rank separately from coefficient rank. |
| 311:48 | `stateReadCausalGuarded` | AN | `advancingDims`, `i`, bias index | `0` | A | Same advancing-size enumeration. |
| 312:26 | `stateReadCausalGuarded` | AN | `contextPos`, `i` | `0` | A | Leading size equality requires equal context and advancing counts before enumeration. |
| 344:27 | `maskGuardOnTerm` | AN | `posOf`, leaf position `k` | `0` | A | Guard requires leaf width = output rank + context rank and matching position-array sizes; concatenation has that exact length. |
| 344:51 | `maskGuardOnTerm` | AI | `a.coeffs`, `k` | `0` | A | Fold enumerates `Array.range a.coeffs.size`. |
| 408:38 | `stepCausalityViolation` | SS | `raw.states`, captured state `si` | `default` | A | Checker already ran capture bounds; compiler creates state captures from successful searches in the same aligned state list. |
| 495:19 | `WriteRowKind.coord` | LI | `oc`, free position `p` | `0` | A | Called by private `commitWrite` with checked ordered-cover rows and a coordinate of the validated output shape. |
| 496:25 | `WriteRowKind.coord` | LI | `ctx`, advancing position `i` | `0` | A | K admits advancing rows only at matched context positions; D supplies unranked step context of that exact length. |
| 497:43 | `WriteRowKind.coord` | LI | `oc`, strided position `p` | `0` | A | Checked ordered-cover geometry bounds strided output positions just as for free rows. |
| 591:20 | `checkCaptures` | AB | `boundInputs`, `c.inputSlot` | `false` | A | Explicit input-slot bound precedes lookup; flags were allocated at block-signature size. |
| 593:36 | `checkCaptures` | TS | `block.tensorSigs`, `c.inputSlot` | `sig64` | A | Same explicit `captureInputSlotOutOfRange` guard. |
| 600:30 | `checkCaptures` | TS | `sigs`, `outerSlot` | `sig64` | A | Explicit external-slot bound immediately precedes lookup. |
| 606:26 | `checkCaptures` | SS | `states`, `stateIndex` | `default` | A | `numStates` is passed as `raw.states.size`; explicit state-index guard precedes lookup. |
| 607:30 | `checkCaptures` | TS | `sigs`, `st.destSlot` | `sig64` | A | K's earlier state loop bounded every state destination against this same outer table. |
| 610:24 | `checkCaptures` | AB | `boundInputs`, `inputSlot` | `false` | A | Earlier block graph check bounds every declared input; flags have the block-table length. |
| 664:26 | `checkWrites` | AON | `writtenOutputs`, `w.outputSlot` | `none` | A | Write source is required to be a block output; earlier block checker bounds every output slot. |
| 667:22 | `checkWrites` | SS | `states`, `w.stateIndex` | `default` | A | Explicit write-state-index guard precedes lookup. |
| 668:26 | `checkWrites` | TS | `sigs`, `st.destSlot` | `sig64` | A | K's initial state loop bounded all state destination slots. |
| 670:42 | `checkWrites` | TS | `block.tensorSigs`, `w.outputSlot` | `sig64` | A | Required block-output membership plus earlier block-output bounds. |
| 679:42 | `checkWrites` | TS | `block.tensorSigs`, `w.outputSlot`, shape | `sig64` | A | Same output membership and bounds; no signature-table mutation. |
| 690:63 | `checkWrites` | WPS | `rowsByState`, `w.stateIndex` | `#[]` | A | Array allocated at `states.size`; explicit state-index bound checked this write. |
| 692:27 | `checkWrites` | AON | `writtenOutputs`, `outputSlot` | `none` | A | Iterates declared block outputs, all bounded by preceding block check. |
| 719:28 | `checkStateInitTie` | SS | `raw.states`, `w.stateIndex` | `default` | A | Both write lists passed `checkWrites` before this private helper runs. |
| 795:20 | `checkScanCore` | AON | `destSeen`, `st.destSlot` | `none` | A | Explicit destination bound; flags allocated at `sigs.size`. |
| 800:26 | `checkScanCore` | TS | `sigs`, `st.destSlot` | `sig64` | A | Same state's destination bound already checked. |
| 819:18 | `checkScanCore` | AB | `dimSeen`, `d` | `false` | A | Explicit advancing-dimension bound precedes lookup; flags match state shape length. |
| 821:29 | `checkScanCore` | AN | `stateSig.shape`, `d` | `0` | A | Same advancing-dimension bound. |
| 821:60 | `checkScanCore` | AN | `raw.historyExtents`, `i` | `0` | A | Advancing count was checked equal to history-axis count before the advancing loop. |
| 822:64 | `checkScanCore` | AN | `raw.historyExtents`, `i`, payload | `0` | A | Same checked count equality as the failed extent comparison. |
| 822:90 | `checkScanCore` | AN | `stateSig.shape`, `d`, payload | `0` | A | Same explicit dimension bound as the comparison. |
| 846:25 | `checkScanCore` | WPS | `baseRowsByState`, `si` | `#[]` | A | `checkWrites` allocates one bucket per raw state and preserves length. |
| 847:44 | `checkScanCore` | WPS | `stepRowsByState`, `si` | `#[]` | A | Same per-state bucket construction; loop bound is raw state count. |
| 852:64 | `checkScanCore` | WP | `stateStepWrites`, `0` | `(0, #[])` | A | Match already excluded sizes 0 and 1, so at least two entries exist. |
| 853:28 | `checkScanCore` | WP | `stateStepWrites`, `1` | `(0, #[])` | A | Same size-at-least-two match branch. |
| 872:13 | `mixedRadixRank` | AN | coordinate `q`, `i` from `D.size` | `0` | C | No coordinate-length guard or caller invariant; a short coordinate aliases a zero-completed coordinate. See C1. |
| 872:64 | `mixedRadixRank` | AN | radix array `D`, `j` | `1` | A | Nested ranges give `j < i < D.size`, independent of the coordinate-length defect. |
| 954:25 | `commitWrite` | DT | `blockStore`, checked `w.outputSlot` | `emptyTensor` | A | K requires write source to be a valid block output; D's block store has the checked table length. |
| 959:23 | `commitWrite` | AV | `out.data`, flat index of enumerated `oc` | `zero` | A | D: validated buffer length equals shape product and `oc` comes from `allCoords out.shape`, including scalar/empty cases. |
| 1013:23 | `runDenseScanOf` | TS | `c.sigs`, `st.destSlot` | `sig64` | A | Private checked evidence stores the same signature table against which all state destinations were bounded. |
| 1023:44 | `runDenseScanOf` base inputs | DT | `outerStore`, external capture `slot` | `emptyTensor` | A | K bounds external slot in stored signatures; D checks exact outer-store arity before lookup. |
| 1027:26 | `runDenseScanOf` base writes | DT | `states`, checked `w.stateIndex` | `emptyTensor` | A | Checked write indices are bounded by raw state count; state allocation maps that same array. |
| 1037:46 | `runDenseScanOf` step inputs | DT | `outerStore`, external capture `slot` | `emptyTensor` | A | Same checked capture bounds and outer-store arity guard as base inputs. |
| 1038:40 | `runDenseScanOf` step inputs | DT | `oldStates`, state capture `si` | `emptyTensor` | A | K bounds state captures; snapshot is the length-preserving allocated state array. |
| 1043:32 | `runDenseScanOf` step writes | DT | `nextStates`, checked `w.stateIndex` | `emptyTensor` | A | Checked state index remains within the length-preserving state snapshot/update array. |
| 1048:59 | `runDenseScanOf` publication | DT | `states`, `si` | `emptyTensor` | A | Loop uses raw state count, equal to state-array length throughout execution. |

### `DSL/Pipeline/Structural.lean`

| Anchor | Enclosing function | Type | Container / key or index | Default | Verdict | Reason |
|---|---|---|---|---|---|---|
| 666:41 | `scanDependence` | HD | `dep`, seeded destination `s.lhsName` | `[]` | B | `scanDependence` docstring defines the empty dependency set before the first seed; insertion unions own axes. |
| 670:22 | `scanDependence` | HD | `dep`, destination `s.lhsName` | `[]` | B | Same docstring's monotone dependency propagation starts unseeded destinations at the empty set. |
| 671:63 | `scanDependence` | HD | `dep`, read name `r` | `[]` | B | Same docstring explicitly states that an external read adds nothing, even when indexed by an iteration axis. |
| 744:51 | `analyzeScans.isScanDep` | HD | `dep`, name `n` | `[]` | B | `analyzeScans` DEPENDENCE contract: empty scan dependence means loop-invariant/plain. |
| 745:64 | `analyzeScans.touches` | HD | `dep`, name `n` | `[]` | B | Same dependency-set contract; the empty set touches no component. |
| 764:87 | `analyzeScans.roleOf` | ON | component intersecting `s.iterAxisUids` | `0` | A | S: an iteration statement seeded a nonempty UID set; union-preserving merges retain at least one intersecting component. |
| 767:20 | `analyzeScans.roleOf` | HD | `dep`, destination `s.lhsName` | `[]` | B | Documented empty dependency means `.plain`, not a missing required identity. |
| 779:75 | `ScanNode.ofParts` | OS | first body, otherwise first base, mapped to name | `""` | A | S: generated component has an iteration statement in base or body; StateScatter rebuilds only nonempty rewritten recurrence groups. Empty direct calls lack this pipeline invariant. |
| 805:36 | `ScanAnalysis.stepScanAxes` | LC | `a.comps`, role index `i` | `[]` | A | S: mask checking consumes roles returned by successful component searches in the same unchanged analysis. |
| 819:23 | `ScanAnalysis.checkComponent` | LC | `a.comps`, `i` | `[]` | A | `ScanAnalysis.check` calls over `List.range a.comps.length`; no out-of-range pipeline call. |
| 870:44 | `ScanAnalysis.checkCrossReads.owner` | HD | `a.dep`, intermediate name `n` | `[]` | B | Ownership search uses documented scan-dependency sets; absence means the empty dependency set, not a fabricated UID. |
| 919:94 | `ScanAnalysis.assemble` | OL | `states.head?.map` recurrence-axis extraction | `[]` | C | Components may contain only base statements; `checkComponent` requires bases for recurrences, not recurrences for bases. Empty axes hide the absent representative. See C2. |

## Comment-only inventory

These are all literal comment mentions, not additional executions or verdicts.

| File | Anchor | Enclosing context | Interpretation |
|---|---|---|---|
| `Eval/Plan/Compile.lean` | 318:53 | `orderedExtNames` docstring | Explains stale cached external names and slot-zero alias risk; actual resolvers have P's guards. |
| `Eval/Plan/Compile.lean` | 452:85 | `resolveSizeOrFail` docstring | Hypothetical unsized-axis default; actual function matches and throws `ShapeError.unsizedAxis`. |
| `Eval/Plan/Compile.lean` | 650:71 | `residualizeAssignment` read arm | Caller-owned source-resolution precondition, verified through both ordinary/unary read collection. |
| `Eval/Plan/Compile.lean` | 1447:72 | `compileSteps` external allocation | Refers to Step B's signature-presence guarantee. |
| `Eval/Plan/Compile.lean` | 1537:31 | `compileSteps` plain read guard | Describes the alias that the following explicit name assertion prevents. |
| `Eval/Plan/Compile.lean` | 1556:77 | `compileSteps.resolveSource` plain arm | States the topology plus actual-publication assertion, not an unguarded recovery. |
| `Eval/Plan/Compile.lean` | 1668:93 | `prepareEvalPlanCore` | Explains why direct schedules need the shared topology rejection before allocation. |
| `Eval/Plan/Scan.lean` | 617:12 | `checkWrites` docstring | Describes short-map padding prevented by independent coefficient/bias rank checks. |

## C conversions: precise failures, reachability and diagnostic order

### C1 — `mixedRadixRank`, coordinate lookup at 872:13

**Failure:** the fold enumerates `D`, not `q`. If `q` is short, an absent digit
becomes zero, returning the rank of a different, zero-completed coordinate.
The separate `D[j]` access is A: `j < i < D.size` does not depend on `q`.
No documented zero-completion semantics is stated by the rank formula.

**Reachability:** the function accepts independent public arrays. No library,
test or driver call to `mixedRadixRank` was found in the Lean-source caller
search; production uses `mixedRadixUnrank`. Thus no compiler-admitted execution
path to this miss was found: **not shown reachable** from an admitted program.
No Lean witness was executed. A malformed direct helper call is not evidence
that a checked scan can run with a short context.

**Proposed exact error, not an existing constructor:**
`ScanCoordinateError.rankMismatch (expected actual : Nat)`.
The helper would return `Except ScanCoordinateError Nat` and reject
`q.size != D.size` with `.rankMismatch D.size q.size` before the fold.
There is no existing coordinate-rank error family here; do not relabel it as
an unrelated `ScanPlanError` or runtime tensor-shape error.
This is a proposed API/error addition, not an implementation in this audit.
No existing first error exists inside this currently total helper. If it is
ever connected to a worker, storage kind, signature-context and store-arity
guards must still precede coordinate work. Digit-range checks are a separate
question, not silently included in this length conversion.

**Golden:** no current Lean caller was found, so no current captured result
is expected to move from this isolated conversion. Do not promise EMPTY
without running golden; adding a caller or changing more than length handling
would invalidate that expectation. Removing an unused helper is not authorized
by this audit and is not the recommended conversion by default.

### C2 — `ScanAnalysis.assemble`, representative lookup at 919:94

**Failure:** an empty state list becomes a plausible empty axis list.
`analyzeScans` seeds components from all iteration statements, including
base-only statements. `checkComponent` iterates the recurrence list when
requiring base cases; it has no inverse requirement. With only a base in a
component, its state checks are vacuous and assembly has no representative
from which to read the component's real iteration axes. The node still gets
its name from its base, so `ScanNode.ofParts`' name lookup is not the failing
lookup on this path.

**Reachability:** source inspection identifies a base-only component as the
candidate; `checkNoStraddle`, component checks and mask checks do not themselves
establish a recurrence witness. A whole `compileToScheduled`/`prepareEvalPlan`
witness was not executed: **not shown reachable** as an admitted program.
The distinction matters: the reference explicitly rejects empty scan axes as
`EvalError.invalidScanNode .noIterationAxis` (`Eval/Scan.lean`, `evalScan`);
the plan checker has `ScanPlanError.noAdvancingAxes`, while source analysis can
reject an unpaired base as `PlanCompileCause.scan (.orphanBaseState ...)`.
None of these downstream refusals makes the earlier structural default A.
This is a malformed-node/diagnostic risk, not a demonstrated silent numerical
wrong answer or demonstrated acceptance by the checked compiler.

**Existing exact error candidate:** `CompileError.emptyScanOutputs name`
(`Exec/Uid.lean`), documented for an empty base/recurrence output intersection.
For a generated base-only component, `name` is its first base statement's
`lhsName`, the same representative naming policy as `ScanNode.ofParts`.
This constructor already exists; no new constructor is required for that
pipeline case. An arbitrary forged `ScanAnalysis` with a component but no
base or state has no such name witness: covering that wider public-helper
input would need a **proposed new**
`CompileError.scanComponentWithoutRecurrence (componentIndex : Nat)`,
rather than inventing `""`. Do not add both errors without choosing the
intended checked boundary and a real producer.

**First-error precedence:** reject only after the existing complete
`ScanAnalysis.check` sequence has succeeded: straddle first; then component
by component, inconsistent axes, each state's missing base then causality,
intermediate causality, scan projection; then post reads, cross reads, masks.
Do not insert a new early presence check into `checkComponent` that steals
any of those established errors from a multiply-invalid program. An
`Except`-returning assembly, or a terminal check immediately before it, can
preserve that sequence; choose the first missing representative in existing
component order. Existing source parsing/resolution/rank/dtype failures also
remain earlier than `finalizeScans`.

**Golden:** can move. A structurally accepted malformed node can become a
source `CompileError` instead of reaching a later evaluator/plan error.
Even if the current corpus contains no such node, this is a behavior-changing
refusal, not a byte-preserving cleanup. Pin the exact error and a nearest legal
recurrence-bearing component; use a two-defect priority fixture and a deliberate
marked recapture only if golden actually changes.

## Related silent forms: counts only, separate populations

Counts are over executable tokens, with nested comments and strings masked
while preserving positions. `get!` means the identifier, not every identifier
ending in `!`; `index!` means bracket indexing ending in `]!`, not `set!`.
No bang-form population is added to the `getD` inventory.

| File | `get!` | `index!` | `.back!` | `.head!` | Explicit `.get?` match-none-literal | Optional bracket lookup match-none-literal |
|---|---:|---:|---:|---:|---:|---:|
| `Eval/Plan/Compile.lean` | 0 | 0 | 0 | 0 | 0 | 1 |
| `Eval/Plan/Scan.lean` | 0 | 0 | 0 | 0 | 0 | 0 |
| `DSL/Pipeline/Structural.lean` | 0 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **0** | **0** | **0** | **0** | **0** | **1** |

The bracket form is `analyzeScan`'s `match slots.toArray[d]?` with
`none => false` at lines 950–952. It is counted, not classified here.
Explicit `.get?` and its bracket notation are reported separately to avoid
making a spelling-only zero look like absence of the related pattern.
`none => u` (UID relabeling), `none => scratchNow.getD ...`, throws, `pure ()`,
and tuple/constructor cases not returning a literal are not this population.
Here literal means a numeric/string/Boolean/list/array literal, not an
arbitrary success expression. Optional lookup counts alone are not default
counts: Compile has 30 optional bracket lookups and Structural 13, including
proof statements and non-defaulting lookups; Scan has none.

## Verification, totals and parked scope

The deterministic census uses Python stdlib only: enumerate each
`\bgetD\b` match, preserving one-based line/column; mask line comments, nested
block comments and escaped string literals for the executable population.
Compare the eight documentary positions against the unmasked-minus-masked
population. Parse the seven inventory cells in this document and assert exact
set equality with source `(file, line, column)` keys, uniqueness, legal verdicts,
nonempty function/type/container/default/reason fields, and matching per-file
and per-verdict totals. Matching-line counts are independently obtained by
`rg -c getD` over the three explicit paths. This does not treat `rg -c` as an
occurrence census or infer classification from default spelling.

Self-review checks each A against the caller facts, particularly the
pre-checker compiler path: a later checker alone is not used as a proof of
an earlier default's safety. Public unchecked helpers retain weaker direct-call
guarantees than their normal callers. Changing that API surface is not
implicitly authorized by A. The C cases remain conservative until a Lean
witness is run; no source, test, live anchor, or golden baseline is changed.

Docs-only gates are current hygiene and build coverage. Builds, golden,
live-manifest execution, law mutants and reachability probes are deliberately
not run for this documentation change. No Lean process or preparation is
started during the sibling build-timing window. No verification script,
implementation plan, manifest, or other repository file is added.
The Copilot session has no transcript available to `token-report.py`; cumulative
tokens and measured context peak are **unavailable**, not claimed measured.

### Per-file and per-verdict totals

| File | A | B | C | Executable total |
|---|---:|---:|---:|---:|
| `Eval/Plan/Compile.lean` | 69 | 2 | 0 | 71 |
| `Eval/Plan/Scan.lean` | 78 | 0 | 1 | 79 |
| `DSL/Pipeline/Structural.lean` | 4 | 7 | 1 | 12 |
| **Total** | **151** | **9** | **2** | **162** |

Eight comment mentions bring the literal-occurrence census to 170, not to
170 executable decisions. No number describes the excluded codec.

### Ranked conversion order

1. **`mixedRadixRank` coordinate length:** smallest and most isolated C case;
   no current Lean caller found. Requires an explicit API/error-family choice,
   short-coordinate pin, equal-length neighbor and one removed-guard mutation.
   Do not route production through it merely to justify changing it.
2. **`ScanAnalysis.assemble` missing recurrence:** larger C case, because a
   pipeline rejection can move between layers. First run an isolated base-only
   source witness; choose existing `emptyScanOutputs` for the generated domain
   or the proposed indexed constructor for a wider checked boundary. Preserve
   all existing structural errors first and assess golden before recapture.
3. **A documentation only:** retain bounded lookups; add local one-line reasons
   where useful in a later authorized source pass. Do not convert the named
   `ctxUids.findIdx?`, `axesA`, or guarded slot-zero resolvers merely because
   their fallback values look dangerous.
4. **B stays semantic:** pin substitution and empty dependency/base-write sets
   are definitions, not compiler error recovery. Converting absence to `Except`
   here would reject legitimate first insertions, unpinned axes or externals.

The codec/D11, UID sentinel, Semantics quarantine, upward imports and arbitrary
unchecked-helper hardening are parked, not prerequisites of this audit.
No new lint/mutant/script or implementation slice is started.

## Conversion status

The unused `mixedRadixRank` is deleted: the complete source/test/driver/live-manifest
search found only its definition and the unrank docstring, besides historical
documentation. `mixedRadixUnrank` states its own axis-zero-fastest contract.
`ScanAnalysis.assemble` returns `Except CompileError (List ScanStmt)`; a component
without a state recurrence raises `emptyScanOutputs`, naming the first base or,
if there is no base, the first body statement in source order. A forged component
with no statements raises the existing `shapeMismatch` rather than inventing a
name. `finalizeScans` runs all of `ScanAnalysis.check` before assembly.

Executed source probes demonstrate base-only and base-plus-intermediate components
with successful structural checks and source scheduling but empty scan axes.
With binary64 storage preconditions satisfied, their later refusals are plan
`CapabilityError.noAdvancingAxis` and reference `invalidScanNode .noIterationAxis`.
An intermediate-only component cannot be generated: every component is seeded by
an iteration statement, classified as base or state. The recurrence-bearing
neighbour compiles and both evaluators accept it. Structural fixtures pin the new
refusal's exact base name, the complete legal node, and missing-base/mask errors
winning over a recurrence-free component. Restoring the inventing default fails
both refusal pins; moving assembly before the checks fails both priority pins.
All restored controls pass.

The intentional golden recapture changes only `pin/P4/oneOrphan`,
`pin/P4/twoOrphans`, `pin/P4/twoOrphansSized` and `pin/P4/orphansBesideScan`:
each contains a base-only component and now reports `emptyScanOutputs "Z"`
at source rather than a later no-axis refusal. The subsequent check is
EMPTY over all 3907 hashes, including unchanged driver outputs.

The current matching-line census is Compile 67 / Scan 60 / Structural 11,
**138 total**; literal occurrences are 78 / 78 / 11, **167 total**, including
the same 8 comment mentions. Executable uses are 71 / 77 / 11, **159 total**:
**A150/B9/C0**. Removing the dead helper removes one A and one C lookup;
assembly removes the other C. All remaining A caller invariants and B semantics
stay as audited; `ScanNode.ofParts` and codec/D11 are unchanged. The tables and
anchors above remain the immutable audited snapshot, not current source anchors.
