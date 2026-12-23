# LeanNCD/DSL

## Purpose

Owns surface syntax, AST elaboration, UID traversal, scheduling, routing and routed-typing proofs.
The numerical evaluators consume schedules, not `ThreadedComposed`; Bridge consumes the routed presentation.
Fail loud: cycles, unsupported scatters, rank/sort errors and inconsistent scan axes are explicit errors.

## Code Map

| Owner | Module |
|---|---|
| Surface grammar and non-reserved keyword categories | `Syntax.lean` |
| Syntax elaboration; empty-base marker restriction | `Elab.lean` |
| AST, declarations, slot views, affine normalization, writer votes | `Ast.lean` |
| Opaque sort owner and its single `ops` eliminator | `SortAlgebra.lean` |
| Routed DAG, wire and reindexing presentation | `Target.lean` |
| Named pipeline prefixes and surface macros | `Compile.lean` |
| Canonical axis traversal; UID-remapping instantiations | `TraverseAxes.lean`, `Traverse.lean` |
| Schedule/scan types and accessors; `ScanNode.stateNames` | `Pipeline/Types.lean` |
| Resolution, validation, lowering and scan analysis/check/assembly | `Pipeline/Structural.lean` |
| Native writer collection; writer index, basis and obligations | `Pipeline/Collect.lean` |
| Step-aware mask propagation | `Pipeline/MaskPropagation.lean` |
| Checked scheduling boundary, topology, collection and sort casts | `Pipeline/ScheduledValidation.lean` |
| Scheduling and routing; `buildStep`, `routeCore` | `Pipeline/Lowering.lean` |
| Physicalization and exhaustive `fragmentClass` | `Pipeline/RouteFragments.lean` |
| Routing/step proofs and their hypotheses | `Pipeline/RouteSpec.lean` |

Read [contract details](AGENTS_REFERENCE.md) before changing any owner or its boundary.

## Public API and phase order

- `TLProgram.compileToScheduled` returns the logical schedule; `compile = compileToScheduled >>= route`.
- `toChecked` ends at `checkScatterNonlin`; `toFinalized` adds arithmetic lowering, scan grouping and
  state-scatter rewriting; `toScan` adds mask propagation. Tests use these prefixes, not copied phase lists.
- Order: `assignUIDs` → `resolveDecls` → `reclassifyIterSlots` → read-rank/dtype/scatter-nonlinearity checks →
  `lowerArith` → `finalizeScans` → `desugarStateScatter` → `propagateStepMasks` → `schedule` → `route`.
- `ThreadedComposed`, `BrBaseP`, `Wire`, `StMatP` are the downstream presentation ABI.
- `route`/`routeCore`/`buildStep` signatures support `RouteSpec` and `Bridge/Agreement.lean` proofs.
- `TLProgram.axisSpecs`/`axisNames` and the `assignUIDs_*` lemmas support raw-source correspondence.

## Ownership and imports

- `SortAlgebra.ops` alone decides a sort; consumers ask it for facts, never reconstruct a classification.
- `LHSSlot.view` alone classifies slot geometry; `normalizeCoeffs` alone combines/cancels affine terms.
- `LHSSlot.toReadIdx`, `producerSlots`, `slotsBecomeScatter`, `LHSSlot.outExtent` live in `Ast.lean`.
- `RouteFragments` imports only `Pipeline/Types`; importing `Lowering` there would cycle.
- Eval normally consumes AST, traversal and logical schedules; `Eval/Plan/Signature` also imports Structural.
  `Eval/Plan/Compile` must not reach routing; Bridge's agreement proof may import Compile/RouteSpec.
- `route` and the plan compiler derive wiring/read maps independently. In nondefault `CategoricalSpecTests`,
  `DSL.Pipeline.RoutePlanDifferentialTest` pins einsum agreement; exclusions are scatter output rank,
  bounded writer groups (including tropical/plain), and scans.

## Contracts

### Declarations, sorts and slots

- Axis identity is UID, never name. Sizes come from axis/iter declarations; `: ℕ` and `: ℝ` mean the same thing.
- Plain/untyped and undeclared real tensors default to binary32; spell every real external `f64` for reference
  execution. `predicate` selects algebra, not a carrier. Unused declarations do not constrain storage.
- `complex64`/`complex128` are spelled but always rejected, used or unused, before storage classification.
  Any new declaration-reading door must either build `DeclEnv` or call `rejectComplexDecls`.
- Element-type words are non-reserved: preserve `(behavior := symbol)` and `&"..."` syntax categories.
- Add an element type to `TensorElementType`, not `Decl`; every typed declaration follows its untyped sibling.
- Sort precedence is annotation first: max/min remain tropical even into predicate destinations;
  only sum allows the destination's predicate sort. Neutral empty sums abstain in writer votes.
- A new sort extends private tags, `ops` and `all`. Derived admission lists auto-admit it;
  literal `ContractionOwnerTest` guards are the review boundary.
- `LHSSlot.freeUID?` treats free/freeNorm identically for diagonal detection.
  `normUID?` is read by Eval's `normAxisUidOf`; do not introduce a routing-stage reader without review.

### Scheduling and scans

- `prepareEvalPlan` and `evalScheduled` both require `validateScheduled`; workers consume its collected schedule.
  Preserve declaration/rank checks, per-statement checks, scan algebra, casts, topology, then collection order.
- Topology advances by publications, not all writes; scratch is block-local. A reader waits for every writer;
  a plain writer reading its own destination is cyclic, while a scan's internal state reads are legal.
- `finalizeScans` is analysis → ordered checks → assembly; `ScanNode.stateNames` owns state discovery.
- Assembly refuses recurrence-free components as `emptyScanOutputs` only after all ordered checks succeed.
- A non-iter statement is per-step only when fed by a scan component it depends on; otherwise it is post-scan.
  Preserve cross-component/earlier-scan distinctions and the `prec*` two-defect priority fixtures.
- Masks see own output axes and, in step bodies only, the enclosing live iteration axes.
  Contracted, unbound and base-pinned iteration axes are refused; Iverson factors are a separate form.
- `propagateStepMasks` adds only qualifying sole-producer masks to matching state-read consumers;
  it supplies evidence, never bypasses the causality checker.
- `desugarStateScatter` runs after `finalizeScans`, on each node's recurrence body. Do not move it earlier:
  external-only scratch must remain per-step rather than contracting the iteration axis.
- Rewrite eligible recurrence writer groups into scratch scatters plus one commit, in the state's sort.
  A lone shifted row stays native; linear, mixed-sort and source-free affine groups stay untouched.
- `ScanNode.ofParts` re-derives node name/affinity. Semantic snapshot tests use `resolvedOf` for shared construction.
- Scan axes require `iter l = N`; an `axis` declaration is insufficient. Empty-base `∅` is legal only with an iterAt LHS;
  its identity comes from the state's sort, it contributes no size, and omission still fails `missingBaseCase`.
- Causality uses net affine coefficients and the state's advancing dimensions, not surface syntax.
- Scratch diagnostics use the recorded owner lookup, never a generated-name pattern. Keep exhaustive rename matches.

### Collection and routing

- `writerIndex` is the shared source-order association list; frozen `cbv` certificates cannot reduce string hashing.
- Collection publishes private writer names and one public collector. Keep vote/basis/shape obligations and
  private-name erasure at the execution boundaries; single-writer identity remains observable.
- Declared pinned boxes permit fit-inside; unboxed writer/basis extents must agree exactly.
  Predicate groups, raw constants and unlowered scatter-shaped assigns remain outside collection's admitted forms.
- Public routing refuses bounded writer groups; it does not apply declared boxes or evaluation-only sort checks.
  Routed collectors erase term structure: route equality is not a value-semantics claim.
- `fragmentClass` is exhaustive; physicalization rejects nonlinear scatter and nonlinear iteration-slot doors.
  Hand-built schedules bypass earlier checks, so defensive refusals must remain.
- Nonlinear producer slots drop freeNorm through `producerSlots`; consumers keep it for Eval axis resolution.
- Scans remain opaque and copied verbatim by physicalization; retain conservation and route-equality coverage.
- Physicalization width is proved only on success; rejection fixtures independently protect the converse.
- `routableInOrder` guards route topology; `outputAxesConsistent` guards coupled-output axis order.
  Changing `slotWeave` can invalidate Bridge's `wf_typeMatch`.
- `ScanStmt.readArityOk` is an upstream hypothesis, not a property proved by routing alone.
- Scatter plus nonlinearity is refused at source and reference doors; activation/collision order needs a decision.

## Entry Points and evidence

| Task | Start here |
|---|---|
| Syntax / phase / proof | `Syntax.lean`, `Elab.lean`, `Ast.lean`; Structural/Lowering; `Pipeline/RouteSpec.lean` |
| Change routed wire format | `Target.lean`, then `../Bridge/AGENTS.md` and `../Eval/AGENTS.md` |
| Add element type / precision boundary | [details](AGENTS_REFERENCE.md#declarations-and-storage) |
| Scan masks, scratch and causality fixtures | [details](AGENTS_REFERENCE.md#scan-contracts) |
| Scan execution record | [jax_scan_record.md](../../../papers/semantics/jax_scan_record.md), sections 37–43 and 45 |
| Collection and physicalization cases | [details](AGENTS_REFERENCE.md#collection-and-routing) |
| Proof names and hypotheses | [details](AGENTS_REFERENCE.md#proof-boundaries) |

## Pitfalls

- `traverseAxes` is canonical; `mapUID` and axis-spec collection are its instantiations.
- `topoSort` can fall back to source order; `schedule` must re-check and throw `cyclicDataflow`.
- Base slots initially use an unnamed iteration axis, recovered by position from recurrence slots.
  Do not detect that placeholder with UID zero; raw ASTs bypassing UID assignment have weaker guarantees.
- Constant surface slots lower to synthetic size-1 axes; their names are display-only, never identity.
- Mirror slot-form admission changes in the independent shaped/source oracle rules, not just production.
- `relu(where=...)` is unrepresentable; only axiswise keyword syntax accepts a mask.
- `S[a+b+1]` is a parse error because `+1` is one token; write `S[a + b + 1]`. A constant write is `S[=3]`,
  while `S[3]` denotes a scan base case.
