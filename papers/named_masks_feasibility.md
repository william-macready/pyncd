# Reusable named masks: a source-brevity feasibility result

## Recommendation and status

**Recommend neither M1 nor M2 for source brevity.** The Q1 early-stop condition
in the brief applies: the only positive cases are dtype siblings of one fixture,
and their savings disappear with an alias longer than one character.

**Observed headline: 2 of 953 programs would be shorter, by about 2 characters
on average among those 2 programs (4 characters total); each adds a line.**
With a two-character alias, no surveyed program is shorter. This is an
optimistic measurement, not an implemented language feature.

Observed baseline: `4a4d59cbd299712c936e2f032f8ccdbf51260e36`.
Work stays on `explore-named-masks`; no production Lean/Python code was changed.
The accompanying [survey script](named_masks_files/survey.py) is measurement
support, not a front-end prototype. No prototype patch or AST-equality claim
is supplied: Q1 explicitly permits stopping before that work.

**Inferred effort:** the recommendation requires no implementation dispatch.
If later programs justify it, M1 looks like a small front-end implementation
plus focused review (about 1-2 dispatches). Full M2 looks more like 4-6 dispatches,
not the old Boolean-scratch-only estimate; neither estimate was tested by
implementation here.

## Q1. Corpus, counting rule, and complete table

### Observed method

The script enumerates Git-tracked Lean sources, removes nested Lean comments
and string contents while preserving offsets, and balances every `tlprog!{...}`
block. The survey includes all such blocks in `leanncd/test/`,
`leanncd/experiments/`, and Lean paths containing `example`, including anonymous
programs inside guards and negative/admission fixtures. Programs are counted
separately, not deduplicated across dtype variants, files, or tests.

The resulting corpus has **953 program blocks in 66 files**. There is no
additional example directory immediately under `leanncd/`. As a supplemental
documentation check, the Lean fences in [the DSL examples](../docs/dsl_examples.md)
contain 5 programs and no index predicates; the Lean fences in
[the semantics examples](semantics/tensor_logic_semantics_examples.md) and
[the transformer example](transformer_example.md) contain no `tlprog!` programs.
Documentation snippets are not included in the executable-source denominator.
The script also prints source occurrences outside the requested roots
(spikes and archived paper/proof seeds), which are excluded from that denominator.

Predicates are the complete expressions in `where` and Iverson factors, not
tensor reads, LHS constant slots such as `S[=3]`, comments, or generated static
include tables. There are **210 programs with predicates, 234 occurrences:
158 `where` masks and 76 Iverson factors**.

Two comparison passes group token-identical predicates (whitespace ignored) and
predicates equivalent under a consistent bijective renaming of axis names.
Both find **17 programs with a repeated complete predicate**, one repeated group
per program, **36 occurrences** in those groups. Renaming adds no whole-mask
candidates. A supplemental recursive Boolean-subexpression pass finds
**3 additional programs**, all repeating `s ≤ t`, for **20 repeat-bearing
programs** overall. It finds no additional positive-saving candidates, even
with optimistic free-name references that ignore parameter costs.

Savings count Unicode characters, not UTF-8 bytes. The counterfactual syntax is
one program-local line, `  pred m := <predicate>\n`, before the statements;
each occurrence is replaced with `m`, including in `[m]`. The count includes
indentation, spaces, and the added newline, leaves existing statement layout
unchanged, and charges the definition separately in every program. If axis
renaming had required parameters, the complete-expression pass would have
charged a parameterized declaration and calls; no such case arose.

This is deliberately favorable to aliases: a one-character name and no extra
blank line. A positive number means characters/lines removed; a negative number
means growth. Every repeated predicate is inline, so every proposed alias adds
a line. Choosing not to introduce an unprofitable alias saves nothing.

### Observed program-by-program table

File keys:

- **S**: [EvalPlanNonlinSmoke.lean](../leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean)
- **R**: [ScanIversonRefusalTest.lean](../leanncd/experiments/jax_bridge/ScanIversonRefusalTest.lean)
- **P**: [MaskPropagationTest.lean](../leanncd/test/DSL/Pipeline/MaskPropagationTest.lean)
- **N**: [NonlinCompileTest.lean](../leanncd/test/Eval/Plan/NonlinCompileTest.lean)

The line column identifies the program's `tlprog!` opening, not a fixture
registration. The last three rows use a repeated subexpression rather than a
repeated complete mask.

| File:line | Program | Repeated predicate | Uses | Characters saved | Lines saved |
|---|---|---|---:|---:|---:|
| S:208 | `causalProg` | `s ≤ q` | 3 | -6 | -1 |
| S:217 | `allMaskedProg` | `s < q` | 2 | -10 | -1 |
| S:299 | `causalProg32` | `s ≤ q` | 3 | -6 | -1 |
| S:307 | `allMaskedProg32` | `s < q` | 2 | -10 | -1 |
| S:703 | `unrolledProg` | `s ≤ q` | 2 | -10 | -1 |
| S:757 | `unrolledProg32` | `s ≤ q` | 2 | -10 | -1 |
| S:2586 | `kvNatWinProg` | `s ≤ t ∧ s > t - 3` | 2 | +2 | -1 |
| S:2603 | `kvNatWinProg32` | `s ≤ t ∧ s > t - 3` | 2 | +2 | -1 |
| S:2704 | `kvNatZeroProg` | `s ≤ t` | 2 | -10 | -1 |
| S:2721 | `kvNatZeroProg32` | `s ≤ t` | 2 | -10 | -1 |
| R:217 | `kvNatGuarded` | `s ≤ t` | 2 | -10 | -1 |
| R:355 | `kvNrmGuarded` | `s ≤ t` | 2 | -10 | -1 |
| R:389 | `kvL2Guarded` | `s ≤ t` | 2 | -10 | -1 |
| R:479 | `kvNatLookaheadGuarded` | `s ≤ t + 1` | 2 | -6 | -1 |
| P:84 | `kvGuarded` | `s ≤ t` | 2 | -10 | -1 |
| P:221 | `kvTwoWriters` | `s ≤ t` | 2 | -10 | -1 |
| N:754 | inline `#guard diffEqB` program | `s ≤ t` | 2 | -10 | -1 |
| S:2660 | `kvMhDepProg` (subexpression) | `s ≤ t` | 2 | -10 | -1 |
| S:2677 | `kvMhDepProg32` (subexpression) | `s ≤ t` | 2 | -10 | -1 |
| R:308 | `kvNatWinGuarded` (subexpression) | `s ≤ t` | 2 | -10 | -1 |
| **Complete-mask rows total** | | | **36** | **-134** | **-17** |
| **All rows total** | | | | **-164** | **-20** |
| **Only profitable aliases** | `kvNatWinProg`, `kvNatWinProg32` | | | **+4** | **-2** |

The five largest candidate savings are `kvNatWinProg` (+2),
`kvNatWinProg32` (+2), `causalProg` (-6), `causalProg32` (-6), and
`kvNatLookaheadGuarded` (-6). **There are only two actual wins, not five.**
For either window fixture, the repeated text occupies 34 characters;
the alias declaration occupies 30, and its references bring the total to 32.
A two-character name erases even that benefit. A meaningful name such as
`causal` leaves no positive-saving program in the corpus.

### Observed explanation of the small opportunity

The brief's `softmax(where` count is confirmed: **56 matching lines** in
[the smoke fixture file](../leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean).
That is not a count of predicates repeated within programs. The actual
two-layer programs `unrolledProg` and `unrolledProg32` repeat the short
`s ≤ q` mask, not a large expression.

[`propagateStepMasks`](../leanncd/LeanNCD/DSL/Pipeline/MaskPropagation.lean)
already appends a producer's mask to an eligible scan consumer. Both
[`compile` and `compileToScheduled`](../leanncd/LeanNCD/DSL/Compile.lean)
run it between scan finalization and scheduling. Inspection confirmed the
single-writer, identical-index-tuple, no-existing-Iverson, state-read,
no-unary-state, identity/sum restrictions. It does not generally remove
hand-written guards. The windowed KV fixtures retain their complete guard;
the head-dependent fixtures repeat only their causal subexpression.
Max-plus DP guards remain, but the survey finds no extra positive alias
opportunity in those programs.

**Inference:** under a source-succinctness criterion, these are almost no wins.
Neither mechanism is worth building for this corpus. The rest is read-only
feasibility/alternative analysis, not a deferred prototype promise.

## Q2. M1 design sketch; prototype intentionally not attempted

**Observed anchors:** `elabTLProgram` and the `tlprog!` term elaborator live in
[`Elab.lean`](../leanncd/LeanNCD/DSL/Elab.lean). `identStr` strips macro scopes;
`idxAxis` emits a named placeholder with UID zero. The actual
`assignUIDMemo`/`assignUIDs` implementation in
[`Structural.lean`](../leanncd/LeanNCD/DSL/Pipeline/Structural.lean) mints and
substitutes a UID per source name. Its implementation, rather than the older
`idxAxis` comment attributing this to `resolveDecls`, is the evidence used here.
[`TLProgram`](../leanncd/LeanNCD/DSL/Ast.lean) derives `DecidableEq` and
`Lean.ToExpr`.

**Inferred smallest design:** permit `pred causal := s ≤ t` in an initial
program-local definition prefix and an identifier in Boolean-expression
position. Resolve aliases before the ordinary expression elaborators produce
`TLProgram`; erase the definitions completely. A syntax-substitution prepass
can expand uses in both `where causal` and `[causal]`, without threading an
environment through every RHS elaborator. Require definitions before use;
reject duplicate/unknown aliases, and allow only already-resolved definitions,
so no recursive alias resolution is needed.

Expansion before UID assignment is sufficient **if it yields exactly the same
AST as writing the expression at each use**, including names, kinds, ordering,
and parentheses-induced structure. Alias-only unused names must never enter
`TLProgram.axisNames`. Free axis names match the current whole-program name
scope; there is no need to parameterize the measured cases. Reuse across
different axis spellings would require parameters or separate definitions,
which is a generalization, not a scoping repair.

**Inferred change list if pursued:** production changes should fit in
[`Syntax.lean`](../leanncd/LeanNCD/DSL/Syntax.lean) and
[`Elab.lean`](../leanncd/LeanNCD/DSL/Elab.lean), plus focused equality and
error tests in [the existing parse tests](../leanncd/test/DSL/ParseExamplesTest.lean)
and directly related documentation. Keep `Decl`, `BoolExpr`, `Nonlin`,
`Factor`, the pipeline, Eval, and JAX unchanged. `Decl.predicate` already
declares a tensor and must not be overloaded with alias meaning.
Derived `ToExpr`/`Repr` would continue to see the expanded AST only; alias
spellings would not round-trip. No alias-aware source printer was identified
in the inspected DSL implementation. Preserving original alias spellings
would be a separate feature.

**Not verified:** production confinement, parser ambiguity/reserved-word
behavior, rejection diagnostics, and elaborated AST equality. There was no
prototype, no `#guard` equality run, no Lean build, and consequently no
prototype build timing. This follows the Q1 early-stop rule, not a successful
feasibility gate for M1.

## Q3. M2 is a capability change, not a brevity shortcut

### Observed contracts and inferred required changes

| Observed identifier @ file | Observed contract | Inferred M2 work |
|---|---|---|
| `tl_pred_term`, `tl_bool_expr` @ [Syntax.lean](../leanncd/LeanNCD/DSL/Syntax.lean) | Index arithmetic, comparisons, conjunction/disjunction/negation, integer equality; no tensor-read mask production. | Add an explicit data-mask read form and elaborate its tensor name/index tuple. Merely admitting Boolean scan scratch cannot do this. |
| `BoolExpr`, `Nonlin.axiswise`, `Factor.iverson` @ [Ast.lean](../leanncd/LeanNCD/DSL/Ast.lean) | `BoolExpr` has no tensor-read constructor; `axiswise` takes `Option BoolExpr`; Iverson takes `BoolExpr`. | Introduce a mask-source type or a data-read expression constructor. Decide separately whether data masks can occur inside Iverson/Boolean combinations. Extend all affected exhaustive traversals and name/read collectors; UID traversal alone is insufficient. |
| `assignUIDs`, structural validation @ [Structural.lean](../leanncd/LeanNCD/DSL/Pipeline/Structural.lean) | Existing mask validation concerns axis references, not an additional tensor dependency. | Validate rank, shape/broadcast policy and predicate dtype; expose mask tensor reads to declaration resolution, dependency scheduling and scan capture/scratch classification. |
| `AxiswiseFn.apply`, `ResolvedNonlin` @ [Eval/Nonlin.lean](../leanncd/LeanNCD/Eval/Nonlin.lean) | Source inclusion is computed from `BoolExpr` and coordinate/context maps, not a tensor environment. | Supply/read the mask tensor and specify failure and all-excluded-row behavior consistently. Keep exclusion from the reduction denominator; multiplying logits by a mask is not equivalent. |
| `RawAxiswisePlan`, `checkAxiswise`/`checkAxiswiseF32`, `runDenseAxiswiseAt`/`runDenseAxiswiseAt32` @ [Plan/Nonlin.lean](../leanncd/LeanNCD/Eval/Plan/Nonlin.lean) | The raw mask is `Option PosBoolExpr`; checked inclusion depends only on coordinates and scan context. | Represent/check a mask slot and indexing map; read it in both dense carriers. Extend top-level and block forward-read checks. |
| `PlanStep.sourceSlots` @ [EvalPlan.lean](../leanncd/LeanNCD/Eval/Plan/EvalPlan.lean), `BlockStep.sourceSlots` @ [RawStep.lean](../leanncd/LeanNCD/Eval/Plan/RawStep.lean) | An axiswise node lists only its value source slot. | Include the data-mask dependency everywhere graph validation and sole-consumer reasoning require it, including checker paths that inspect fields directly. |
| `lowerMaskPredicate`, `stepMaskOf` @ [Plan/Compile.lean](../leanncd/LeanNCD/Eval/Plan/Compile.lean) | Coordinate predicates lower to positional expressions; `stepMaskOf` retains those expressions for scan causality. | Lower the tensor dependency rather than fabricate a coordinate expression. Preserve any separately supplied static causal predicate. |
| `axiswiseIncluded`, `buildAxiswiseInclude` @ [Plan/Nonlin.lean](../leanncd/LeanNCD/Eval/Plan/Nonlin.lean), [EvalPlanCodegen.lean](../leanncd/experiments/jax_bridge/EvalPlanCodegen.lean) | Include tables are enumerated statically; scan-aware tables stack rows for all step contexts. Runtime tensor values are not consulted. | Add a dynamic-mask record contract, rather than pretending data-dependent inclusion is another static table. |
| `_run_axiswise_node` @ [evalplan_affine_runtime.py](../leanncd/experiments/jax_bridge/evalplan_affine_runtime.py) | Reads `include`, reshapes a static row or a step-sliced static row, and passes it to `_axiswise`. | Gather/read a mask from the live store and preserve shape, dtype and scan-snapshot semantics; test eager and JIT paths. |
| `jaxAssignSupported`, `checkJaxScanSupport` @ [Executable.lean](../leanncd/LeanNCD/Eval/Plan/Executable.lean); `renderScanNode` @ [EvalPlanCodegen.lean](../leanncd/experiments/jax_bridge/EvalPlanCodegen.lean) | Admission depends on the render profile; see correction below. | Decide the supported Boolean-producing operations and casts. Do not equate the old destination error with a universal lack of Boolean carry. |
| `termCausalityGuards`, `soleConsumerMask`, `guardCertifies` @ [Scan.lean](../leanncd/LeanNCD/Eval/Plan/Scan.lean) | Certificates inspect positional Boolean expressions and their affine comparison leaves. Iverson and sole-consumer axiswise masks can supply such expressions. | An opaque tensor mask supplies no affine implication. It must not be accepted as a causal certificate. Keep/refine static causal guards and audit propagation/sole-consumer handling for the new dependency. |
| `propagateStepMasks` @ [MaskPropagation.lean](../leanncd/LeanNCD/DSL/Pipeline/MaskPropagation.lean) | Propagation appends `Factor.iverson` of an existing coordinate `BoolExpr`. | Preserve the coordinate-only rule or explicitly redesign it for data masks; do not silently propagate an uncheckable new source form. |

### Observed correction to the Boolean-scratch premise

The blanket claim "Boolean scratch is refused" is **not the current universal
contract**. In [Executable.lean](../leanncd/LeanNCD/Eval/Plan/Executable.lean),
`jaxAssignSupported` rejects a Boolean destination under the default
`realOnly` profile, but `booleanReach` admits Boolean-algebra destinations
reading Boolean sources. `renderScanNode` explicitly selects `booleanReach`.
The renderer already has Boolean scan-state/emitter fixtures in
[ScanAffineEmitTest.lean](../leanncd/experiments/jax_bridge/ScanAffineEmitTest.lean).
There is no blanket new "Boolean carry" implementation to infer from the
old [parked-items row](semantics/jax_scan_record.md).

The historical `scratchPredicateSched` donor in
[ScanCompileTest.lean](../leanncd/test/Eval/Plan/ScanCompileTest.lean) is more
specific: its Boolean scratch `T` reads real state/input values. The current
profile deliberately still refuses real-to-Boolean reads. Thus the original
default-profile `unsupportedDestDType` diagnosis does not describe the whole
current renderer/cast boundary. This conclusion is source inspection, not a
new execution of that donor.

### Inferred verdict

M2 would enable genuinely data-driven exclusion, such as a runtime padding
mask, which M1 cannot express. That is capability, not a source-brevity gain
demonstrated by this survey. It also does not mean every model's Boolean mask
can already be computed: the producer language and permitted casts matter.

An arbitrary data mask **by itself certifies nothing about causal index bounds**.
That does not make every scan KV cache using data masks impossible: intrinsically
causal reads or a separate static causal guard could still justify the reads.
Recognizing that a computed data tensor equals a causal predicate would require
new provenance/proof machinery, not just Boolean storage. None is proposed here.

## Q4. Cheaper alternatives (inferred; no prototypes)

**Attention combinator.** `attend(mask)(scores, values)` could elaborate the
whole masked-softmax/value-contraction pair, naming its private intermediate
freshly and preserving output indices and the marked reduction axis. For
programs repeating whole attention pairs this has the greatest potential
source compression: it removes more than predicate text. It has a larger
soundness surface than M1, because contraction indices, normalization axis,
intermediate scope and scan dependencies must all match the hand-written pair.
Existing mask propagation already addresses the repeated value guard for
eligible pairs. There is no measured reason here to build a new combinator.

**Default mask.** A program-local default (or a scan-local one, if a new lexical
scan grouping were designed) could supply the predicate to explicitly opted-in
masked axiswise statements. Its per-use predicate spelling could be empty,
making it shortest for repetition of masks alone; it does not remove the
attention pair's statements as a combinator could. Exact net ordering depends
on the unimplemented syntax and number of uses. Never apply it silently to
unmasked normalization statements. Pure expression insertion could keep Eval
unchanged, but default selection, scope, opt-outs and accidental masking add
policy beyond an explicit alias. **M1 has the smallest soundness surface** of
these feature proposals; the existing propagation rule has the lowest
incremental cost because it already exists.

## Reproduction, validation, and parked issues

Observed measurement commands (from the exploration worktree):

```sh
python3 papers/named_masks_files/survey.py /absolute/path/to/explore-named-masks /tmp/named_masks_survey.json
rg -c 'softmax\(where' leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean
```

The script prints the baseline SHA, exclusions, counts, every complete repeated
group, alpha-renaming results, partial-only candidates, and positive savings.
It contains focused lexical sanity checks for nested comments/strings,
axis-renaming consistency, nested Boolean syntax and LHS constant-slot exclusion.
This is a lexical source census, not proof that all negative test programs
compile. Corpus counts include those tests deliberately.

Observed validation: the survey and report checks completed in 1.203 seconds.
The checks parsed the Python measurement script, reran its sanity checks and
census, compared every table row and savings value against the measured groups,
and resolved the report's relative file links.

No production behavior changed. No Lean/JAX tests, build, or prototype timing
were run, because the exploration ended at the Q1 brevity gate. No push or
merge is intended. Tool-call accounting is reported in the final response
from this session's `tool.execution_start` events, rather than guessed.

Parked, not silently included:

- The historical scan-record Boolean-scratch row needs profile/cast-specific
  clarification; not required to decide brevity; inferred cost about one
  documentation/test-evidence dispatch.
- Some explicit value guards may be redundant under current propagation;
  fixture cleanup is not required for this decision; inferred cost about one
  focused test dispatch. Removing them could only reduce the alias opportunity.
- Dynamic padding/data masks are a separate capability request, not authorized
  implementation scope here; inferred cost about 4-6 dispatches as above.
