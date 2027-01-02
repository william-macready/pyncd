# JAX emission (`JaxEmit`): generator, drivers and differential runners

See the root [JAX quickstart](../../README.md#jax-leanncdjax_emit) and [support and verification matrix](../../README.md#what-is-supported-and-how-it-is-checked).

## What runs today

This directory is production code in the gated, non-default `JaxEmit` library (decision D6; it was
`experiments/jax_bridge`, library `JaxExperiment`). The oldest sections below still describe the first
runners as "experiments". No runner changes LeanNCD's dependencies or toolchain. **`run-all.sh`** runs the
nine differential runners here and reports one verdict each; it exits nonzero unless all pass. It excludes
`run.sh` and the scaling probe.

- **`run.sh`**: upstream `NetSpec` -> generated JAX. Evaluates the
  [`lean4-mlir`](https://github.com/brettkoonce/lean4-mlir) JAX bridge, an upstream code
  generator that never runs LeanNCD's own Tensor Logic pipeline.
- **`run-evalplan.sh`**: Tensor Logic -> checked LeanNCD plan -> generated `jnp.einsum` -> JAX.
  Runs a Tensor Logic fixture through LeanNCD's own `compileToScheduled` / `prepareEvalPlan` /
  `CheckedEvalPlan` pipeline (see `docs/superpowers/plans/2026-08-10-jax-evalplan-smoke.md`), then
  through a narrow experimental Lean code generator (`EvalPlanSmoke.lean`) that emits a Python
  module containing a real `jnp.einsum` call.
- **`run-evalplan-affine.sh`**: curated source, checked-kernel, and positional-graph fixtures ->
  checker-produced affine lookup tables -> the ordered JAX reference runtime.
- **`run-evalplan-affine-corpus.sh`**: all 3,832 `PropertyOracle.enumPrograms` cases through the same
  affine reference, with eager full-output comparison and JIT feature representatives.
- **`run-evalplan-einsum-corpus.sh`**: 3,928 plain-projection binary64 programs over three
  distinct axis extents, including three diagonal reads. Checks `einsumOnly` acceptance, per-term `jnp.broadcast_to` calls, and
  bit-for-bit agreement with every materialized Dense output on real JAX. Runs every accepted case
  eagerly and one per structural class under JIT. `EINSUM_CORPUS_CORRUPT=1` deliberately flips one
  expected output bit to check that the verifier fails.
- **`run-evalplan-affine32.sh`**: the binary32 counterpart (slice F32-JAX): named, corpus,
  standalone-assign and positional fixtures retagged `.float32` through the same ordered runtime
  (`dtype=jnp.float32`, x64 disabled), compared bit for bit with the Lean binary32 reference.
- **`run-evalplan-scatter.sh`**: scatter fixtures in both precisions, compared bit for bit with Lean (see
  "Scatter steps").
- **`run-evalplan-nonlin.sh`**: pointwise, axiswise and scan fixtures in both precisions (see "Pointwise and
  axiswise steps" and "Scan (affineReference)").
- **`run-scaling-probe.sh`**: one mid-sized (64x64, 4,096-coordinate) contraction through the same
  affine reference, measured against native `jnp.einsum` computing the same contraction — not a
  permanent test, a one-off measurement for `papers/jax_evalplan_architecture.md` §7.6 row 2.

**Generator shape (`affineReference`).** `EvalPlanCodegen.lean` is `lower` (the only fallible step: every
refusal and backstop, as a located `JaxCodegenError`) into the records of `PlanRec.lean` (`NodeRec`, `ScanRec`,
`Block`, ...; field order is emitted key order, each record key written once), then a total `encode` into
`PyLit.lean`'s `PyLit`, whose `print` is the one writer of Python punctuation. The `render*` entry points
(`renderScanNode`, `renderAffinePlanPositional`, `renderAffinePlanNamed`, `renderAffineAssign`) are
`lower |>.encode.print`. The law is byte identity of every driver output (`golden.sh check`).

Alongside the JAX runners, **`run-evalplan-logic.sh`** checks Lean-side Viterbi/max-plus scores and
Boolean reachability. It needs only Python's standard library, not the JAX environment. Run from
the repository root with `bash leanncd/jax_emit/run-evalplan-logic.sh`.
The driver pins max-plus and Boolean-reachability rendering acceptance. The original runner
still executes only the Lean workers and the independent standard-library oracles.
For JAX max-plus and Boolean-reachability execution, use
`python3 leanncd/jax_emit/run-evalplan-maxplus.py --python /path/to/jax/python`.
This separate runner generates checked/source fixtures and verifies both precisions without installing
dependencies; the selected interpreter must already provide the experiment's JAX environment.

`verify_common.py` holds what the Python verifiers share: module loading, strict tensor decoding, bit
comparison, the refusal check, assertions enabled, exact output keys and exact fixture names. It computes no
expected value; each oracle stays in the verifier that uses it.

Plus one Lean-only check, not a runner:

- **`check-lean-drivers.sh [STRIDE]`**: builds `LeanNCD JaxEmit Tests`, then runs the eight Lean
  generators (`EvalPlanSmoke`, `EvalPlanAffineSmoke`, `EvalPlanAffineCorpus`, `EvalPlanAffineSmoke32`,
  `EvalPlanScatterSmoke`, `EvalPlanNonlinSmoke`, `EvalPlanMaxPlusSmoke`, `EvalPlanLogicSmoke`) into a temp directory and fails if any exits non-zero. No Python, no JAX. The drivers are outside every
  Lake target, and a change to a precision default or to an `InputSignature` constructor breaks them at
  RUN time (a typed `prepareEvalPlan` rejection), so only running them catches it. Run it after such a
  change; the F32 default flip broke all four silently.

## `run.sh`: upstream `NetSpec` bridge

The upstream bridge is a code generator, not an in-process Lean/Python FFI:

1. [`BridgeSmoke.lean`](./BridgeSmoke.lean) defines a small `NetSpec`.
2. Upstream `JaxCodegen.generate` emits a Python module.
3. [`smoke.py`](./smoke.py) imports that module and checks eager evaluation,
   `jax.jit`, and `jax.grad`.

The runner pins upstream commit
`4f91e2a32d7eda0fc44f02a4b04c2fa0e5f59dab`. Its Lean 4.32.2 project is
cloned under the ignored `.cache/` directory, keeping it separate from
LeanNCD's Lean 4.37.0 project.

### Run

From this directory:

```bash
./setup-python.sh
./run.sh
```

`setup-python.sh` creates an isolated CPU-only Python environment and installs
JAX 0.10.0 from the fully pinned [`requirements-cpu.txt`](./requirements-cpu.txt).
It uses Python 3.11-3.13 when available, otherwise it falls back to an installed
`conda` to create Python 3.12. The macOS system Python 3.9 is too old for JAX
0.10.0.

Set `PYTHON` to use an existing JAX environment instead:

```bash
PYTHON=/path/to/python ./run.sh
```

The first run fetches the pinned upstream repository and its Lean dependencies.
Later runs reuse everything under `.cache/`.

### Scope

This spike establishes that a Lean-authored network specification can reach
JAX execution and autodiff. It does not yet translate LeanNCD's tensor-logic
IR into upstream `NetSpec`. The checked-`EvalPlan` experiment below tests a
direct LeanNCD-to-JAX path instead of adding that adapter.

## `run-evalplan.sh`: checked `EvalPlan` -> `jnp.einsum` bridge

Unlike `run.sh`, this path never leaves LeanNCD's own project or toolchain, and never touches
upstream `NetSpec`:

1. [`EvalPlanSmoke.lean`](./EvalPlanSmoke.lean) compiles a Tensor Logic affine fixture
   (`Y[i] := W[i, j] · x[j] + b[i]`) with `compileToScheduled`, prepares it with
   `prepareEvalPlan`, runs it with `runPreparedDense`, and generates a Python module from the
   resulting `PreparedPlan` — reading only checker-produced positional data and source-name
   bindings, never source syntax or axis UIDs. It also confirms an affine-shift fixture
   (`Y[i] := A[i + 1]`) is rejected by a typed codegen error before any Python is emitted for it.
   Every named codegen entry first validates the prepared binding sidecar against the raw plan's
   exact publication slots; raw IR cannot authenticate the user-visible names themselves.
2. [`evalplan_smoke.py`](./evalplan_smoke.py) enables `jax_enable_x64`, reconstructs inputs and
   the independent Dense-computed expected output from the emitted `Float.toBits` payloads,
   AST-asserts the generated module contains a real `jnp.einsum("ab,b->a", ...)` call, and checks
   eager/`jax.jit` output is bit-identical to Dense and `jax.grad(sum(Y), W) == [[5], [5]]`.

### Run

From this directory:

```bash
./setup-python.sh
./run-evalplan.sh
```

`run-evalplan.sh` reuses the same experiment Python environment as `run.sh` (`.cache/python/bin/python`,
or `PYTHON` if set) and never invokes `run.sh` or clones/builds upstream `lean4-mlir`. It builds
`LeanNCD` (through Elan, from LeanNCD's own Lean 4.37.0 project root) before `lake env lean --run`,
so the generator never runs against stale `.olean`s, then generates
`.cache/generated_evalplan_smoke.py` and runs `evalplan_smoke.py` on it.

### Scope

This spike is a feasibility check that one real, scan-free Tensor Logic program can travel
through LeanNCD's own checked-plan boundary and execute as generated JAX. It is not a production
JAX backend: it accepts only projection-only affine `einsum` contractions in `f64`/`reference64`
mode, with no context positions, scans, or nonlinearities. See
`docs/superpowers/plans/2026-08-10-jax-evalplan-smoke.md` for the full exit criteria and
non-goals.

## Ordered affine reference and full corpus

`EvalPlanCodegen.lean`'s explicit `affineReference` mode emits static safe-index/mask tables built
from the same coordinate primitives as Dense. `evalplan_affine_runtime.py` interprets those tables
with ordered factor, reduction, and term folds; it does not use `einsum` or a tree reduction.

`run-evalplan-affine.sh` checks 20 curated fixtures eagerly and under JIT. These supply semantics
outside the generated grammar: negative-coordinate invalidity, zero-coefficient rows, zero extents,
empty factors, and empty terms. `run-evalplan-affine-corpus.sh` explicitly builds `LeanNCD`, `Tests`, and the
non-default `JaxEmit` target, then generates and checks every corpus case and every
materialized output. The generated `.cache/` artifacts remain ignored.

Measured on the JAX CPU backend, 2026-08-10 and re-measured 2026-08-12:

- 3,832 source/eager cases, zero mismatches (both runs; normal-range inputs only — see
  the subnormal/signed-zero limit below);
- 45 distinct generated feature masks and 65 JIT checks (45 representatives + 20 curated);
- 3,424,195-byte generated module (identical size on both runs; the runner records `artifact_bytes`
  only, so this is consistent with a deterministic generator but does not prove it — no digest is kept);
- of that module, the `safe_index`/`mask` literals are 571,459 bytes (~17%) across 28,106 literals;
  the rest is per-case keys, input tensors, and expected outputs, ~894 bytes per case;
- 13.482 s / 685.535 s / 7.317 s generation, eager, JIT+curated on 2026-08-10;
- 13.214 s / 661.263 s / 7.056 s on 2026-08-12.

The 2026-08-12 re-measurement followed a driver repair. Wave F F1 added `TermPlan.contextPos` and
`AssignPlan.contextShape`, and the hand-built plan literals in `EvalPlanAffineSmoke.lean` were
positional anonymous constructors of the pre-F1 arity, so they stopped compiling. Because the drivers
belong to no Lake target (`JaxEmit` globs only `EvalPlanCodegen`, `JaxFixtures`, `EvalPlanCodegenTest` and three scan emit tests; the drivers are not in it), `lake build` stayed green and
both affine runners were silently unrunnable. The literals now use named-field syntax like the
`KernelDenseTest` fixtures, which survives field additions. **Run the runners after any change to
`Eval/Plan` types — a green `lake build` does not typecheck these drivers.**

**Current driver status (2026-09-04, whole-branch review finding 3).** `lake env lean` elaborates
`EvalPlanSmoke.lean`, `ScalingProbe.lean`, `EvalPlanAffineCorpus.lean`, and — as of this fix —
`EvalPlanAffineSmoke.lean`; the corpus driver's five stale `CheckedPlanStepEvidence.plan`
projections were repaired by Task 4.5 and it regenerates the 3,832-case module at exactly
3,424,195 bytes, unchanged. `EvalPlanAffineSmoke.lean` did NOT elaborate between Slice 5.4 and this
fix: `renderAffinePlanNamed`/`renderAffinePlanPositional` became `Except`-returning when the located
Iverson rejection landed, and the driver still string-appended their results (two `HAppend String
(Except JaxCodegenError String)` failures). Both call sites now unwrap the `Except` and throw
`IO.userError` naming the fixture and the `affineReference` boundary (named `PreparedPlan` /
positional `CheckedEvalPlan`) that rejected — a render rejection aborts generation loudly instead of
being stringified into the emitted Python. Re-measured 2026-09-04: `lake env lean --run
EvalPlanAffineSmoke.lean <out>` regenerates the 20-fixture curated module (11,509 bytes; the Python
verifier leg was not re-run, so no new eager/JIT timings are recorded here). `BridgeSmoke.lean`
needs the upstream `Jax` module fetched by `run.sh` and does not elaborate standalone.

### Binary32 (`orderedReference32`, slice F32-JAX)

`affineReference` also runs binary32 plans, under its own label `orderedReference32`. The scope is
the same as binary64's: assign-only and context-free, with the rejection table below unchanged.
`einsumOnly` stays binary64-only and refuses every `.float32` plan at every door with
`unsupportedStorageKind .float32` (`einsumStorageAdmitted`): a spike (`papers/f32_jax_spike_results.md`) found `jnp.einsum`
diverging from the Lean binary32 left fold by up to 122 ULP on a 64x64 contraction, identically
eager and under `jit`, while the affine tables matched exactly.

`evalplan_affine_runtime.py` is one parametrized implementation: `dtype` defaults to `jnp.float64`,
so every binary64 caller is unchanged; `_require_dtype` checks the inputs and never casts; the
float32 path runs with `jax_enable_x64` disabled (asserted in `evalplan_affine_smoke32.py`). The
binary64 curated module is `cmp`-identical (11,509 bytes) and the 3,832-case corpus still gives zero
mismatches at 3,424,195 bytes (normal-range inputs only, like every claim here; see the
subnormal/signed-zero limit below).

`EvalPlanAffineSmoke32.lean` and `evalplan_affine_smoke32.py` exercise four routes: the named
`PreparedPlan` route (7 fixtures: the 6 spike fixtures plus `termSum64`), the corpus route (all
`enumPrograms` cases retagged `.typedTensor .f32`), the standalone-assign route (8 fixtures,
including `f32Identity` and the zero-pad `f32Pad`) and the positional-plan route (2 fixtures,
`f32ProductChain` and `f32ReductionGraph`). Measured, stride 1 with JIT on every case
(`./run-evalplan-affine32.sh 1 1`; Python 3.13.12, JAX/JAXlib 0.10.0, NumPy 2.5.2, CPU):

- 3,849 fixtures (3,832 corpus + 7 named + 8 standalone-assign + 2 positional), 11,746 eager/JIT
  output checks (5,873 each), bit-identical to the Lean binary32 reference except the pinned
  `KNOWN_DIVERGENT` positions of `f32Identity` (`[1, 2]`, the subnormal/signed-zero limit below);
- 3,657,456-byte generated module; 530.2 s eager and 191.0 s JIT.

**This is structural coverage, not proof of fold-order fidelity.** The generator's inputs are the
integers 1-4, whose products and sums are exact in binary32, so a reassociated fold would agree on
all 3,832 corpus cases. Fold-order fidelity rests on the magnitude and cancellation fixtures
(`reduction64`, `termSum64`, `factorProduct3`, `contraction64x64`); the Python mutation cycles P1-P3
are killed by `reduction64`, `termSum64` and `factorProduct3` respectively.

JIT is checked on every case, unlike the binary64 corpus runner's 45 representatives. The measured
cost (about 3 minutes of JIT) is acceptable and a per-case claim is strictly stronger than a sample.
`./run-evalplan-affine32.sh [STRIDE [JIT_STRIDE]]` keeps both knobs: the defaults are `100 1` (a
39-case corpus sample, every case JIT-checked), and `1 1` is the full-corpus run above.

### Input signatures

Every affine plan record carries `"storage"` (`"float32"` or `"float64"`, the dtype every input must have) and
`"input_shapes"` (the checked shape of each input, in `input_slots` order), read from the plan's own signature
table. `run_plan_positional` and `run_named` assert both (`_require_signature` in `evalplan_affine_runtime.py`)
and refuse a wrong shape, an empty buffer, a `dtype` other than `storage`, or an `input_shapes` list of another
length than `input_slots` or one that repeats an input slot (both entry points, `_require_signature` is the one owner), also under `jax.jit`. A record is a specialization of the plan. A plan whose inputs are
all Boolean (or absent) records `float64`, so a binary32 call on it is refused. A record from before this contract
has neither key and is refused with a `ValueError` naming the missing key (regenerate it). `run_named` also refuses (`ValueError`, `_require_named_inputs`) an input name the plan does not take,
a record whose `required_inputs` slots are not a one-to-one cover of `input_slots`, and one that repeats an input name; a missing name stays a
`KeyError`. Header-less node records (`run_assign`, `_run_scan_node`) carry no
signatures.

### Record keys

The runtime refuses (`ValueError`) a key that the record holding it does not have, so a key that `PlanRec.lean`
emits and the runtime does not read cannot pass as a no-op. `_KEYS` in `evalplan_affine_runtime.py` lists the
keys of each record kind. A new record key is added there together with the code that reads it.

### Current rendering and evidence boundary

The checked Dense backend admits more than any individual JAX entry point. Unsupported features
are rejected with a located, typed error before that entry emits Python or constructs evidence.
Rendering support is not an `ExecutionEvidence` claim: candidates and einsum retain their strict
real-only defaults, while `affineReference` explicitly opts into max-plus and Boolean-reachability
rendering (the `.booleanReach` profile, a superset of `.maxPlus`). Only the affine-table kernel
carries evidence. `einsumOnly` output carries none: it is rendered straight from the checked plan
and checked by the emitter's own pins and by the real-JAX-versus-Dense runs of `run-evalplan.sh`.

| Assignment feature | Dense checked plan | JAX render | JAX candidate evidence |
|---|---|---|---|
| `f64`, real algebra, plain read | required | required | required |
| `f64`, max-plus (`admittedAlgebraMax`) | required | `affineReference`: required; `einsumOnly`: forbidden | forbidden |
| `f64`, min-plus (`admittedAlgebraMin`) | required | `affineReference`: required (`.maxPlus` / `.booleanReach` admit every `TropicalDir` through `admitsTropical`); `einsumOnly`: forbidden | forbidden |
| `bool` destination, Boolean algebra | required | `affineReference`: required (`.booleanReach`); `einsumOnly`: forbidden (`unsupportedDestDType`) | forbidden |
| `bool` source into a sum-product destination | required | `affineReference`: required (`.booleanReach`, the `Closed` shape); `einsumOnly`: forbidden (`unsupportedSourceDType`) | forbidden |
| real source in a Boolean statement (`realToBool` read) | required | `affineReference`: required (`.booleanReach`; the value read is cast by its bits); `einsumOnly`: forbidden (`unsupportedDestDType`) | forbidden |
| `bool` source under max-plus or min-plus, checked cast flag true or false | required | `affineReference`: required; exact flag preserved (min-plus: true -> `0`, false -> `+inf`) | forbidden |
| unary read (`ReadPlan.unary`) | required | `affineReference`: required, in assignments, scatter compute halves and a scan block's scratch scatter (opt-in `allowUnary`, tolerance-compared, unchecked domain precondition); `einsumOnly` and the candidate conversions: forbidden (`unaryFactor`) | forbidden |
| Iverson factor in a Boolean-algebra node | required | `affineReference`: required (static `include` table, `iversonIncludeTable`); `einsumOnly`: forbidden (its Boolean destination is refused first) | forbidden |
| Iverson factor in a real, max-plus or min-plus node | required | `affineReference`: required (static `include` table; where a guard is false the term's factor product is the reduction identity, every factor still evaluated); `einsumOnly` and the candidate conversions: forbidden (`iversonFactor`, original all-factor index) | forbidden |
| contextful assignment (`AssignPlan.contextShape` non-empty) | required | forbidden (`unsupportedContext`) | forbidden |
| zero-padded read shorter than its iteration basis | required | `einsumOnly` forbidden (`labelExtentMismatch`); `affineReference` required | affine required (einsum has no candidate) |

Every row holds unchanged under a `.float32` plan for `affineReference` (same located errors; the
max-plus and min-plus rows use `admittedAlgebraF32Max` / `admittedAlgebraF32Min`, the table's `f64` naming the binary64 case), and
under `einsumOnly` every binary32 plan is refused first with `unsupportedStorageKind .float32`.

JAX Boolean execution exists only under `affineReference`'s `.booleanReach` profile, over the real
carrier; the refused rows are a fail-loud support boundary, not a semantic gap in the checked
backend, which executes every row correctly. The last row is the only mode-SPLIT one
(whole-branch review): see the label-extent paragraph below. The Boolean record contract, runtime
semantics and runner counts are in "Boolean reachability on JAX" below.

The contextful row is the Task 4.5 CLOSURE finding, and it is about a runtime parameter rather than
a dtype or an algebra: a checked assignment with a non-empty `contextShape` denotes a FAMILY of
results indexed by a context coordinate (`runDenseAssignAt` binds it at every term's `contextPos`),
and neither lowering here has a kernel parameter for that coordinate. Neither noticed its absence
either: `einsumOnly` treated a context position as an ordinary subscript label and CONTRACTED it
away (`Y[] := X[l]` rendered as `a->`), and `affineReference` emitted its terms with no
`context_pos` key at all — while Dense returns `10` at context `0` and `20` at context `1` for the
same plan. Both were being stamped with evidence, `orderedReference64` for the affine one. **JAX
assignment kernels support only CONTEXT-FREE assignments**; adding a context parameter or runtime
support was explicitly not attempted. Note that `checkPlan` already refuses a contextful TOP-LEVEL
step (`topLevelContextNotEmpty`), so this reaches the backend only through the standalone
`CheckedAssignPlan` entries — which is exactly where the gate now sits.

Three further restrictions are `einsumOnly`-ONLY, and are structural rather than about dtypes or
algebra: a term must have at least one factor (`emptyTerm`), its iteration rank must fit the 26-letter
subscript alphabet (`rankTooLarge`), and no REDUCTION position may be read by no factor
(`uncoveredPosition`). `affineReference` renders all three shapes, which is why the curated
affine corpus can and does contain empty-factor/empty-term cases. `einsumLabelLimit` is the size of
the one alphabet `einsumLabels` (both in `Tables.lean`).

An OUTPUT position that no factor reads is not refused: `S[q, k] := Q[q, d] · K[k, d] + b[k]` has a
`b[k]` term with no `q`, and Dense and `affineReference` both broadcast it across `q`. `jnp.einsum`
cannot name an output label that is on no operand, so that term is einsum'd over the labels it covers
and then reshaped (a `1` at each uncovered output position) and broadcast to the term's output shape:
`jnp.broadcast_to(jnp.einsum("b->b", b, ...).reshape((1, 3)), (2, 3))`. The reshape is required — numpy
broadcasting aligns trailing axes, so a bare `broadcast_to` is wrong whenever the uncovered axis is not
the leading one (and returns the transpose when the extents happen to be equal). Terms whose positions
are all covered emit exactly the plain `jnp.einsum` they always did. An uncovered REDUCTION position
(`Y[i] := V[i + j - j]` with `j` summed) is still refused: rendering it would need a `* n` or a ones
operand whose fold order differs from Dense's repeated sum. The emitter decides this by the one
verdict `einsumTermCoverage` (`Executable.lean`: `complete`, `broadcast`, `uncoveredReduction`).
`run-evalplan.sh` executes two broadcast modules on JAX against Dense (scores plus bias, and a trailing
uncovered axis at equal extents).

A fourth `einsumOnly`-only restriction is about MEANING rather than structure: label extents. A
zero-padded read whose source extent is smaller than its own iteration extent (say
`sourceShape = #[2]` against `iterationShape = #[3]`) is a checked, Dense-executable assignment whose
einsum string, `a->a`, is perfectly well-formed — but `jnp.einsum` takes label `a`'s extent from the
operand, so the rendered kernel returns two elements where Dense returns three (the third the zero
pad). It is a DIFFERENT function, and `lowerAssign` is a public entry that `generateForward`/the plan
renderers reach emitted Python through, so the emitter refuses it: `Executable.lean`'s public,
located `einsumTermLabelExtents` decides, and the emitter maps its `.mismatch` verdict to the located
`labelExtentMismatch` (node, term, factor, source dimension, iteration position, and both extents).
`affineReference` renders and validates it either way — its tables carry the zero-pad mask
explicitly — so the restriction stays einsum-scoped.

The gate is `LeanNCD.Eval.Plan.checkJaxAssignSupport`, applied in declared order (destination dtype,
algebra, context shape, then factors in original term/factor order: source dtype before unary) — the
same coarse order `checkAssign` itself uses, which is why the context check sits between the algebra
and the factors. Under the strict default profile, a contextful assignment with a Boolean destination
or a tropical algebra reports THAT, and one with a Boolean source or a unary read reports the CONTEXT.
The renderer's `.maxPlus` profile admits max-plus and its Boolean-source reads, but does not permit
an outer contextual assignment. Its `.booleanReach` profile (what `lowerAffineNode` and
`lowerScanNode` pass) admits everything `.maxPlus` does plus a Boolean destination under
`admittedAlgebraBool` and a Boolean source under the real sum-product algebra; a real source in a
Boolean statement is admitted only through its `realToBool` read. All profiles preserve checker revalidation before policy.
`contextPos`/`contextShape` disagreement is never conflated with the context
rejection — `checkAssign` rejects it first as `contextProjectionMismatch`, so no `CheckedAssignPlan`
for it exists to reach the gate. Signature-context
ownership follows the completed spike's selection (GO B,
`papers/jax_signature_evidence_ownership_spike_results.md`): a STANDALONE entry — `lowerAssign`,
`renderAffineAssign`, `buildAssignFixture`, the affine-table candidate conversion, the affine-table
validator, `validateAndConstructKernel` — takes one explicit complete `Array TensorSignature` and treats it as
its semantic authority, re-running `checkAssign` under it (a structurally incompatible table is
rejected as `invalidSignatureContext`). A PLAN-level entry — `lowerPlan`, `generateForward`, both
plan renderers, `generateNamed`, `lowerCheckPlanToCandidate` — takes no such parameter and derives
`PreparedPlan.plan.raw.tensorSigs`, so no caller can substitute a same-shape all-real table.
Rejections at a plan level carry the real outer step index (`some`); `validateAndConstructKernel`, which sees a candidate outside any plan, carries `none`.

Generated cases cover nonzero bias, non-unit/multi-axis coefficient rows, multiple factors/terms,
reduction domains, multiple graph nodes, and internal reads. Curated cases uniquely supply
negative-coordinate invalidity, zero-coefficient rows, zero extents, empty factors, and empty terms.
These are empirical results for the measured CPU platform, not a proof about every XLA
platform, and they hold for normal-range values only, in both precisions. XLA's CPU backend
flushes subnormal operands and results of arithmetic to zero (eager and under `jax.jit`;
`--xla_cpu_enable_fast_math=false` does not change it), and under `jax.jit` it simplifies the
reduction seed `+0 + x` to `x`, so a `-0` survives where the ordered left fold returns `+0`.
Neither corpus contains a subnormal or a `-0` input, which is why neither run sees it; the
binary32 standalone fixture `f32Identity` (`[+0, -0, least subnormal]`) does, and
`evalplan_affine_smoke32.py` pins that divergence exactly (`KNOWN_DIVERGENT`) instead of
excluding it. `orderedReference64` and `orderedReference32` carry the same limit. It is not
fixed: that would mean defeating XLA's flush-to-zero and its algebraic simplifier, and no XLA
flag that does either was found.

### Scatter steps (ordered mode, JAX scatter slice)

A prepared plan whose steps include a `.scatter` (a source statement with a non-plain LHS slot such
as `Y[2*i]`, `Y[a+b]`, `Y[i, =2]`, and every B5 multi-writer group, whose writers are scatters into
private slots feeding one collector assignment) now renders and runs under `affineReference`, in both
precisions. `lowerScatterNode` emits the compute half's tables (a SOURCE-shaped tensor) plus
`"kind": "scatter"`, `"dest_shape"` and a static `"dest_flat_index"` table: one destination offset per
source coordinate, in the dense worker's `allCoords` order, computed in Lean by the worker's own
`applyAffine`/`inBoundsPerDim`/`flatIndex`. The runtime (`_run_scatter_node`) seeds the destination with
the node algebra's reduce identity (`0` real, `-inf` max-plus, `+inf` min-plus) and folds the source values
one at a time in table order (`fori_loop`) with the algebra's reduce operation (`+`, ordered max, ordered
min), the exact left fold of `runDenseScatter`/`runDenseScatter32`, so colliding writes are BIT-identical
to Lean. An out-of-range placement is unreachable for a checked plan (`scatterRangeViolation`); the codegen
still refuses it (`scatterPlacementOutOfRange`) rather than emit the index.

Admitted: real, max-plus, min-plus and Boolean-destination scatter with plain or Boolean-source reads (a Boolean source reads
true/false as `0.0`/`-inf` under max-plus, `0.0`/`+inf` under min-plus, and `1`/`0` under a real
destination). `checkJaxScatterSupport` takes a `JaxRenderProfile` (default `.realOnly`) and forwards it to
`jaxAssignSupported`; `requireJaxScatterSupport` in `EvalPlanCodegen.lean` passes `.booleanReach` (so a Boolean
destination reading Boolean sources renders; see below). Max-plus and min-plus share every
line of the runtime: `_run_scatter_node` uses `_algebra`'s `reduce_op`/`reduce_id`, the one pair the compute
half already uses, with no per-direction branch, and the Lean fixtures come from one `TropicalDir.all` loop
(`tropCases`, `withDir`, `tropCorpus` in `EvalPlanScatterSmoke.lean`). A Boolean DESTINATION scatter is admitted
too (Slice B2): the Lean compile path admits it (the checked Boolean scatter agrees with the reference,
`papers/boolean_dest_scatter_record.md`), the gate has no closing destination check, so `.booleanReach`
renders a Boolean destination reading Boolean sources under the Boolean algebra, and `_run_scatter_node` folds
it with `_algebra`'s Boolean pair (`_ordered_max` from `0`: a collision of two true writes stays `1`, an unwritten
cell is `0`). `scatter_mode="fast"` still refuses it (real-only). A REAL source into a Boolean destination is
cast at the read (`realToBool`, fixture `boolDest_cast`). The `boolDest_*` fixtures
(`boolDestCases` in `EvalPlanScatterSmoke.lean`, both precisions, bit-identical to Lean) carry one unrelated
`Z[m] := W[m]` statement that makes the schedule binary32.

**Fast mode** (`scatter_mode="fast"` on `run_named` / `run_plan_positional`; default `"ordered"`, an
unknown value raises `ValueError`) swaps ONLY the placement fold for one vectorised
`zeros.at[dest_flat_index].add(source, mode="promise_in_bounds")` (XLA scatter-add) over the same static
table and the same ordered compute half, so it needs no Lean change and works under `jax.jit` and
`jax.grad`. Exactness: it is bit-identical to ordered mode and to Lean when no two source coordinates
share a destination cell (all collision-free fixtures, both precisions, eager and jit, including signed
zero: `0 + (-0.0)` is `+0.0`), or when every partial sum is exactly representable. With colliding
writes XLA's accumulation order is unspecified, so the result is only guaranteed within rounding; the
verifier compares fixtures whose scatter TABLE collides (`multi`, `contract`; the `b5Overlap` writers
write private slots and its collision is in the ordered collector assign) within a scale-relative
`RTOL` (`1e-12` binary64, `1e-5` binary32), and against random well-conditioned inputs (fast vs ordered).
On this CPU backend those fixtures (including the `1e16`/`2^24` ordering pins) and 200 random trials per
fixture were nonetheless bit-identical to ordered/Lean (XLA CPU applies updates in order): an
observation that proves nothing about other backends or a future XLA. The static table is range-checked at trace time under both modes (`ValueError`), because JAX's default
for a scatter would silently DROP an out-of-range update; with the check, `promise_in_bounds` is a fact.
The verifier tells the folds apart by counting `scatter-add` primitives in the traced program (default
and ordered: none; fast: one per non-empty scatter node), since results alone cannot. Fast mode is
REAL-ONLY by owner decision: the vectorised scatter-add is a sum, so a max-plus or min-plus scatter under
`scatter_mode="fast"` raises `ValueError` ("`scatter_mode='fast'` is real-only"); tropical scatter runs in
ordered mode only, and the driver asserts that refusal on every tropical fixture.

| Still refused | Where |
| --- | --- |
| scatter under `einsumOnly` | `unsupportedStep` (einsum is a gather; no scatter form) |
| scatter in the evidence path | `lowerCheckPlanToCandidate` / `JaxExecutableWellFormed`: `unsupportedStep` (no `ExecutionEvidence` for a scatter) |
| contextful scatter | the compute-half gate (`checkJaxScatterSupport`): `unsupportedAlgebra` etc. (contextful earlier by `checkScatter`) |
| unary-read scatter under the gate's default policy (`allowUnary := false`) | `unaryFactor`; the `affineReference` renderer passes `allowUnary := true`, so it renders (see "Unary reads") |
| tropical scatter under `scatter_mode="fast"` | the runtime: `ValueError` (fast mode is real-only) |
| scan under `einsumOnly`, the candidate conversions or the evidence path | `unsupportedStep` (`affineReference` itself lowers scans over one or more step axes, real, max-plus, min-plus and Boolean; see "Scan (affineReference)") |

Run: `./run-evalplan-scatter.sh` (also builds `Eval.ExplicitF64`; generates `EvalPlanScatterSmoke.lean`'s
26 binary64 and 21 binary32 fixtures, among them `boolSrc`, `realSrc`,
`overlap`, `zeroCollide` and `unarySqrt` in each tropical direction (`trop_<kind>_max`/`trop_<kind>_min`) plus the
real-destination Boolean-source `realBoolSrc`; then `evalplan_scatter_smoke.py float64|float32`: eager and jit bit comparison
against Lean for every fixture, a pinned collision-order case, a signed-zero case, a gradient, each fixture's
node algebra asserted by name (`trop_*_max*` is max_plus, `trop_*_min*` min_plus, the rest real) and fast
mode on a tropical fixture asserted to refuse). Mutation records: the Python half by
`mutation_python_manifest.py` (`papers/semantics/jax_scatter_mutations_python.json` and
`papers/tropical_scatter_mutations_python.json`), the Lean gate and emitter by `mutation-manifest.sh`
(`papers/semantics/jax_scatter_mutations_post.json` and `papers/tropical_scatter_mutations.json`).

### Pointwise and axiswise steps (tolerance-compared, JAX pointwise slice)

A prepared plan whose steps include a `.pointwise` (`relu`, `sigmoid`, `tanh`, `gelu`, `leakyrelu`) or an
`.axiswise` (`softmax`, `normalize`, `l2normalize`, with or without a `where` mask) step now renders and
runs under `affineReference`, in both precisions; with the assignments JAX already ran, a single-layer
transformer (attention, causal softmax, `normalize`, relu feed-forward) runs end to end. `lowerPointwiseNode`
emits `"kind": "pointwise"`, the source and destination slots, the shape and the function name;
`lowerAxiswiseNode` adds `"axis_pos"` and, for a MASKED step only, a static `"include"` table: one `0`/`1`
per coordinate in row-major order, decided in Lean by the dense worker's own predicate
(`axiswiseIncludeEntries`, a delegation to the worker's mask handling), so the runtime never sees a
predicate. A mask the worker refuses is unreachable for a checked plan (`maskWidthMismatch`); the codegen
still refuses it (`axiswiseIncludeRefused`) rather than emit an unmasked table. There is no separate support
gate: `checkPlan` already ran the nonlinearity checkers under the plan's own signature table, and these
steps have no compute half to grade.

The runtime mirrors `LeanNCD.Eval.Nonlin` operation for operation: relu is `where(0 <= x, x, 0)` (Lean's
`max 0 x`, so `relu(NaN)` is `+0`; never `jnp.maximum`), row sums and the softmax row maximum are sequential
left folds (`fori_loop` over the row axis, vectorised across rows) over the UNMASKED entries, an all-masked
row and a zero-sum or all-zero row are exactly zero, and the binary32 constants are the exact bit patterns of
Lean's. Unlike scatter, the result is NOT bit-identical to Lean: `exp`, `tanh` and `pow` come from XLA, not
from Lean's libm, so the verifier compares within `rtol`/`atol` (`1e-12`/`1e-14` binary64, `1e-5`/`1e-6`
binary32), measured, not guessed. On this CPU backend `normalize`, `l2normalize`, `sigmoid`, `leakyrelu` and
`relu` were bit-identical to Lean in both precisions and so was binary32 `softmax`; binary64 `softmax`,
`tanh` and `gelu` differed by at most a few ulps (binary32 `gelu`: up to `2.5e-5` relative, at outputs near
`4e-3`, which the absolute tolerance covers). An observation about this backend, not a guarantee. Relu is bit-exact
in eager mode only: the surface language emits an assignment copy before a pointwise step and XLA drops
that copy's `+0` seed under `jax.jit` (the pitfall above), so a jit run can flip the sign of a zero.

| Still refused | Where |
| --- | --- |
| pointwise or axiswise under `einsumOnly` | `unsupportedStep` (no einsum form) |
| pointwise or axiswise in the evidence path | `lowerCheckPlanToCandidate` / `JaxExecutableWellFormed`: `unsupportedStep` (no `ExecutionEvidence`) |
| an inline unary read (`sqrt`, `exp`, `log`, `sin`, `cos`, reciprocal `/`) under `einsumOnly`, the candidate conversions or the evidence path | the assignment gate's default (`checkJaxAssignSupport`): `unaryFactor`; only `affineReference` rendering opts in (`allowUnary`), for assignments, scatter compute halves and a scan block's scratch scatter |

**Unary reads (`affineReference` only).** An inline unary read renders as a `"unary"` key on its factor record, and the runtime applies the function AFTER the zero-pad gather (`_apply_unary` in `evalplan_affine_runtime.py`), as Dense does: an out-of-bounds `exp` read is `exp(0) = 1`, and a zero-extent source gives the same. The result is compared within the nonlinearity tolerances, not bit for bit. The same rule holds in a scatter's compute half (top level and a scan block's scratch scatter): the function is applied per lane after the pad, so an out-of-range real lane holds `f(0)`, and a tropical statement's out-of-range lane is the algebra's zero whatever its other factors hold, the function unapplied (`trop_unarySqrt_max` / `trop_unarySqrt_min` pin `sqrt`, bit for bit, in both precisions).

**Domain errors are an unchecked precondition (decision B1, 2026-11-04).** Lean rejects `log` of `v <= 0`, `sqrt` of `v < 0` and reciprocal of `0` with a typed unary-domain error. This backend lowers to plain `jnp` ops, checks nothing, and promises nothing on such inputs (neither NaN nor an error): it agrees with Lean only where Lean returns ok. Do not read "NaN on bad input" into it. Lean's `relu(NaN)` is `+0` and `exp(log 0) = exp(-inf) = 0` is finite, so a violation can come out as an ordinary-looking number. Lean-error inputs are out of contract and are excluded from the differential comparison; the Lean side of the boundary is pinned by `domainPins` in `EvalPlanNonlinSmoke.lean` (`log(0.0)`, `log(-1.0)`, `sqrt(-4.0)` and `recip(0.0)` are typed errors in Dense, binary64 and binary32). The motivating use is a LayerNorm with `eps` (`sqrt(v + eps)`, then division): its `sqrt` argument is at least `eps` and its divisor is non-zero by construction (fixture `unary_ln`). Fixtures: `unary_exp_oob`, `unary_ops`, `unary_mix`, `unary_red`, `unary_ln`, `unary_empty`; in scatters, `unary_scatter`, `unary_scatter_te` and `scan_scratch_unary` (nonlin smoke) and `trop_unarySqrt_max` / `trop_unarySqrt_min` (scatter smoke).

Run: `./run-evalplan-nonlin.sh` (generates `EvalPlanNonlinSmoke.lean`'s binary64 + binary32 fixtures, then
`evalplan_nonlin_smoke.py float64|float32`: 112 binary64 and 103 binary32 fixtures, not counting the 19 multi-axis `grid_*` / `grid3_*` scan fixtures, which the runner reports separately (among the earlier ones are `unary_scatter` (`Ye[2*i] := exp(A[i+1])` with an out-of-range lane holding `exp(0) = 1`, and `Ys[2*i] := sin(V[i,j])*W[j]`), `unary_scatter_te` (`te[2*i] := sin(Arg[i])`) and `scan_scratch_unary` (`scan_scratch_stride` with `exp` on a scratch-scatter read), each with a `32` sibling; before them `ctc_bshift` and `ctc_bk`, the same two CTC programs with a leading batch axis over two RAGGED sequences (their own targets and input lengths, the readout gated per sequence), each with a `32` sibling, the gradient pinned against batched `torch ctc_loss`, see the record's section 44; before them `ctc_shift` and `ctc_k`, the CTC forward algorithm in the trigger form (three writers to one scan state, the group trigger) and the k-axis form (one multi-axis writer), each with a `32` sibling, the program values pinned against the numpy / brute-force / `torch ctc_loss` oracles of `ctc_reference.py` and `jax.grad` against torch's gradient, see the record's section 42; before them `state_scatter_group`, three recurrence writers to ONE scan state (a multi-axis row, an overlapping strided row and a carry) rewritten to two scratch scatters plus one commit, with a `32` sibling, see the record's section 39; before it `state_scatter_up` and `state_scatter_up2d`, a multi-axis row written straight into the scan state, each with a `32` sibling, see the record's section 37; before them the 2-D U-Net inside a scan, `unet2d_add_scan` and `unet2d_cat_scan`, and `scan_scratch_stride` (the repeated-axis row `Up[2 * p, p]`), each with a `32` sibling, see the record's section 36; before them the four scan scratch-scatter fixtures `unet1d_add_scan`, `unet1d_cat_scan`, `scan_scratch_collide` and `scan_scratch_diag` (the collision program with the repeated-axis row `Up[p + j, p + j]`), each with a `32` sibling, see the record's section 35; before them the two 2-D U-Net fixtures `unet2d_add` and `unet2d_cat`, see "2-D U-Net" below; before them the two 1-D U-Net fixtures `unet1d_add` and `unet1d_cat`, see "1-D U-Net" below; before them the three min-plus fixtures `dp_min_segment` (`dp_segment` with `minreduce` on the NEGATED inputs: the same cells win and the absorbing row is `+inf`), `dp_min_realhist` (a min-plus reader of a real-written history, positive distinct inputs so an ignored guard reads the unwritten real `0`) and `dp_min_empty` (`dp_empty` with `minreduce`: the base `H[j, 0] := ∅`, slot 0 is `+inf`, a state flipped to real would hold `0` and win every min; the three `tlprog!` programs are deliberate clones of their max-plus donors, a literal cannot be parametrised by direction), each with a `32` sibling, pinned by `dp_min_segment_pins`, `dp_min_realhist_pins` and `dp_min_empty_pins`, see "Min-plus on JAX" below; before them `kv_nat_empty` (`kv_nat_inl` with the explicit empty bases `Kh[k, 0] := ∅` and `Vh[v, 0] := ∅`, no `K0` / `V0`; slot 0 is a zero sink that still takes softmax weight) and `dp_empty` (`dp_realhist` with the base `H[j, 0] := ∅` and the recurrence `H[j, t +1] := maxreduce(W[j, t])`: the marker abstains from the sort vote, so the tropical annotation must sit on the recurrence, and with a plain `sum` recurrence the state would be real with slot 0 = `0`), each with a `32` sibling, see the record's "Addendum 2026-11-30 (6)"; before them the inlined-projection variants `kv_nat_inl_win` (window `s <= t and s > t - 3`), `kv_mh_inl` (two heads), `kv_nrm_inl` / `kv_l2_inl` (`normalize` / `l2normalize` producers) and `kv_nat_qinl` (`kv_nat_inl` with `Qr` inlined into the softmax argument too, 8 statements), each with a `32` sibling, see the record's "Addendum 2026-11-30 (5)"; before them `kv_nat_inl` (`kv_nat` with the key / value projections inlined into the history recurrences, `Kh[k, t +1] := Wk[k, i] · X[t, i]`: 9 statements, no `Kn` / `Vn`, the projection is a contraction over `i` inside the scan step; values equal `kv_nat`), with a `32` sibling, see the record's "Addendum 2026-11-30 (4)"; before it `kv_nrm_win` and `kv_l2_win` (`kv_nrm` / `kv_l2` with the 3-slot window `s <= t and s > t - 3` of `kv_nat_win` as the producer mask: the window hides WRITTEN slots, so a runtime that applies the normalize / l2normalize step mask neither to the preactivation nor to the row function changes the values, which a pure causal mask cannot do; either application alone gives the same values), each with a `32` sibling; before them `kv_nrm` and `kv_l2` (`kv_nat` with `normalize(where s <= t)` / `l2normalize(where s <= t)` as the masked producer and the short value read, on positive inputs scaled by 1.5 so the live `normalize` sum stays away from 0 and softmax differs from normalize), each with a `32` sibling, see the Iverson-lift section below; before them `kv_mh` and `kv_mh_dep` (the natural softmax KV cache with two heads, a step-mask row at masked-shape rank 2; the second with a head-dependent mask), each with a `32` sibling, see the Iverson-lift section below; before them `kv_nat_zero` (`kv_nat` at one token: a scan with zero steps) and `dp_realhist` (a max-plus reader of a real-written history), each with a `32` sibling, see the Iverson-lift section below; before them `kv_nat` and `kv_nat_win`, each with a `32` sibling; before them `kv_hist`, `lin_hist` and `dp_segment`, each with a `32` sibling, see "Iverson factors in real and max-plus scans"; before them `kv_where` and `kv_slide`, each with a `32` sibling; the previous 55
binary64 count was stale; the pre-layers/time baseline was 56 + 47; 22 + 22 before the scan
slice; the added ones are listed under "Scan (affineReference)" below), eager and jit, including the
single-layer transformer with every materialized output compared (and the same layer with a real RMSNorm,
`transformer_rms`: 20 plan nodes, 4 unary factors, with a unit-mean-square pin on the norm outputs that Lean/JAX
agreement alone would not catch), a pinned reduction-order case, rows that
pin the softmax maximum, relu over a NaN, unknown function names refused, a `jit(grad)` finite check, and the
six unary-read fixtures above). Mutation records:
`papers/semantics/jax_nonlin_mutations_post.json` (Lean render, `mutation-manifest.sh`) and
`papers/semantics/jax_nonlin_mutations_python.json` (runtime and verifier, `mutation_python_manifest.py`,
which takes a per-entry `verifier`).

### Scan (affineReference)

A prepared plan with a `.scan` step runs under `affineReference` (both precisions at the Lean level; the
fixtures below say which are exercised) through `jax.lax.scan` over the product of the step extents.
The shared gate is `checkJaxScanSupport` in `LeanNCD/Eval/Plan/Executable.lean`; its step-block assignments go through the
assign gate's private `allowContext` opt-in, because the outer gate still refuses contextful assigns. The
renderer opts into `.booleanReach` (a superset of `.maxPlus`); the default gate remains strict for its other callers. The
emitter is `lowerScanNode` in `EvalPlanCodegen.lean`; the record contract it emits (one scan record per
`.scan` node) is in that function's doc comment, which is the source of truth. The runtime is
`_run_scan_node` in `evalplan_affine_runtime.py`: the base block runs once outside the scan, the carry is the
complete state tensors, and step-major stacked affine tables are closed over and indexed by the traced step
counter. Stacked tables are as large as an unrolled program's; the gain is one traced body, so trace and
compile size do not grow with the layer count.

The n scan axes lead the iteration basis in `stepExtents` order (`context_pos = [0, ..., n-1]`).
`step_extents` lists their extents and `step_count` is the product. The runtime refuses a record without
`step_extents`, or whose step terms do not lead with exactly those extents: rows stacked for 3x2 steps have
the length of 2x3 rows but belong to other steps (`step_extent_pins`). A write or `where` table carries no
shape of its own, so only its length is checked. Factor, write and mask tables stack rows in `allCoords` order
(last axis fastest), and the runtime visits them in that order. Dense visits axis 0 fastest; the forward
values agree because the checker certifies every state read as componentwise at or before the current step
and refuses a step write that copies a captured state, so any order that runs componentwise-earlier steps
first computes the same states. A false Iverson factor, or an out-of-range read (except an inline-unary read of
a real or Boolean node, which is `f(0)` there), selects the reduction identity as its term's factor
product, so whatever another factor of that term holds (an `inf` in an overflowed cell, or the initial
value of a cell not yet written) does not reach the result. Nor does it put NaN in the backward pass: at
such a point each read's factor is the factor identity and no inline unary is differentiated at a
read value. An `inf` that no guard discards keeps plain reverse-mode behaviour: it can put NaN in a gradient even where the output
that reads it is unused.

A `where` mask guards the assignment that builds its step's preactivation in the same way: a masked
axiswise step evaluates that assignment again with its include table joined to the guard
(`_run_axiswise_node`), at top level and in a scan step block, so an excluded `inf` read there (an unwritten
max-plus or min-plus cell, or an input) puts no NaN in a gradient. The preactivation's slot keeps the
unmasked tensor, so another reader of it is unaffected and no sole-consumer condition is needed. The
mask reaches that one assignment only: an `inf` further upstream (a product computed by an earlier
statement, whose result the preactivation reads) is not discarded by it. The cost is a second evaluation of the
assignment, which is dead code under `jax.jit` unless something else reads the slot. `masked_preactivation_pins`
checks both levels, the finite neighbour and a published preactivation.

Refused, each with a located error: an unsupported initialization (a `.negInf` or `.posInf` state under the default `.realOnly`
profile: `scanNonRealState` / `unsupportedScanState`; the `.maxPlus` and `.booleanReach` profiles admit both), a state write outside the complete state
(`scanWriteOutOfRange`), non-leading step-block context positions (`scanContextPos`), and two
coordinates of one write landing on one offset (`scanWriteCollision`; the runtime scatter `.at[idx].set` is
unspecified for duplicates). A Boolean scratch tensor inside a scan is never refused by this gate under
`.booleanReach`: the checker admits exactly one algebra for a Boolean destination
(`admittedAlgebrasFor` / `admittedAlgebrasForF32` yield only `admittedAlgebraBool`), so a Boolean destination
under any other algebra is rejected by the checker before the JAX gate runs. An Iverson (predicate) factor inside a scan block assignment of a real, max-plus or Boolean node passes the gate and the emitter
lowers it to a static `include` table (the Iverson lift; `ScanIversonRefusalTest` pins both blocks and the cross-algebra state-read
refusals, see "Iverson factors in real and max-plus scans" below). `einsumOnly`, the candidate
conversions and the evidence path still refuse a scan with `unsupportedStep`.

`run-evalplan-nonlin.sh` compares 19 multi-axis grids bitwise against Dense in both precisions,
eager and JIT (matching NaNs irrespective of payload). They cover RC6/8/10/10m, rectangular and
chained grids, empty step domains, a two-axis softmax mask, the guarded overflow/finite pair, two
states of different rank (`grid_mixed`: `G(r, c)` and `H(j, r, c)`, each reading the other), a scratch
scatter in a two-axis step block (`grid_scatter`), and three scan axes with two steps each: the
guarded overflow/finite pair `grid3_order` / `grid3_finite`, distinct step extents (2, 3, 2)
(`grid3_distinct`) and an empty middle axis (`grid3_b`). In the order fixtures (`grid_order`,
`grid3_order`) some guard-false reads hold `inf`; `grid_overflow_pins` checks that premise (an
overflow exists, and the last cell that reads it under a false guard stays finite). `guard_select_pins` checks the same select on a non-scan assignment
term (real, max-plus, min-plus, Boolean; two guards), with a finite neighbour. `guard_grad_pins` checks
the backward half (real and max-plus: an overflowing or infinite product, an inline `sqrt` at 0, and a
finite neighbour). Their mutation record is `papers/guard_select_mutations_python.json`.

Other fixtures (in `run-evalplan-nonlin.sh`'s differential): `transformer_scan` / `transformer_scan32`, a two-layer
STANDARD pre-norm transformer as a scan over the layer axis with untied per-layer weights and gains
(per layer: RMSNorm with gain `G1[l, m]`, attention scaled by `Sc[]` with a causal mask, residual add, RMSNorm
with gain `G2[l, m]`, gelu MLP, residual add), and
`transformer_unrolled` / `transformer_unrolled32`, the same model as two flat layers. The unrolled pair is the
oracle: scan H layers 1 and 2 equal unrolled H1 and H2 bit for bit on CPU in binary64 (eager and jit) and in
binary32 jit; the binary32 EAGER layer 2 comparison allows rtol 2.4e-7, atol 0 (between 2 and 4 ulps; observed maximum absolute difference 2.4e-7; see the deviation in section 11 of the record). Eight donor scans from `Eval.Plan.ScanCompileTest` (list `scanSurvey64`, binary64
only, flag `linear_ok`) are listed in `papers/semantics/jax_scan_fixture_survey.md`. Slice record:
`papers/semantics/jax_scan_record.md`.

`transformer_head` / `transformer_head32` append a head to the two-layer scan: a final RMSNorm with gain `Gf[m]` of the residual stream
`H[q, m, 2]` (`Ssf`, `Vef`, `Sdf`, `Hf[q, m] := H[q, m, 2] / Sdf[q] · Gf[m]`; nothing is added back), an unembedding `Logits[q, v] := W_U[v, m] · Hf[q, m]` over a vocabulary axis of
extent 5 (differs from every other extent), and a softmax over `v`. The head is written in the same program as
the scan: `finalizeScans` classifies a scan-dependent statement by role. A statement that does not feed the
recurrence (here `Ssf[q] := H[q, m, 2] · H[q, m, 2] · Inv[m]` and everything after it) is a post-scan consumer and becomes a
plain node AFTER the scan node, where the iteration axis is an ordinary axis; a statement that feeds the
recurrence (every statement of the layer body) is a per-step intermediate. The
verifier recomputes the head (norm, `Logits` and the vocabulary softmax) in numpy from the fixture's inputs and
Lean's `H` slice 2 (not from the head's own outputs), and checks that the head's inputs and `H` are bit-identical
to `transformer_scan`'s. Details and the mutation checks: the "Head fixture" section of `papers/semantics/jax_scan_record.md`.

`transformer_window`, `transformer_strict` and `transformer_sink` (each with a `32` sibling) are the standard scan with only the
mask changed and q = s = 5, so the causal mask above is the mask of `transformer_scan` / `transformer_head`, not of every transformer fixture:
`transformer_window` masks with `s ≤ q ∧ q - s < 2` (subtraction in a predicate term, conjunction), `transformer_strict` with `s < q` (query row 0
attends nothing: a fully masked row inside the scan, expected all zero), `transformer_sink` with `s ≤ q ∧ (s = 0 ∨ q - s < 2)`
(disjunction, equality with a constant). Each is checked against a numpy model whose mask is written from the English definition, and by a receptive-field
pin (rows unreachable from a perturbed position stay bitwise identical on the eager runtime). Observed numbers and the mutation table: section 12 of
`papers/semantics/jax_scan_record.md`.

`transformer_mqa` / `transformer_mqa32` are the standard two-layer scan with multi-query attention: the key and value projections drop the head axis
(`K[s, k] := W_K[l, k, m] · N1[s, m]`, `V[s, k] := W_V[l, k, m] · N1[s, m]`, weights `[l, k, m]`), only `Q[q, h, k]` keeps `h`, so the head-free `K` is
broadcast into the masked softmax and the head-free `V` back into the attention output, inside the scan (the standard fixtures carry `h` on Q, K and V; this is the
one that does not). Same mask, extents and every other input as `transformer_scan`. Checked against a numpy model with head-free K and V, and against the
STANDARD multi-head plan run on the same weights replicated over `h` (bitwise equal on the eager runtime). Observed numbers, the binary32 headroom, why the
head-free weights are head 1's slices, and the mutation table: section 13 of `papers/semantics/jax_scan_record.md`.

`transformer_gqa`, `transformer_gqa_split` and `transformer_gqa_mha` (each with a `32` sibling) are grouped-query attention in the same scan: G = 3 key/value groups of R = 2 query heads
(h = 6, k = 7, q = s = 5; query head `h = 2 * g + r` reads group `g`). Index expressions have no division, so the head-to-group map is written either as an AFFINE read of a flat head
axis (`transformer_gqa`: `Q[q, 2 * g + r, k]`, `W_O[l, m, 2 * g + r, k]`, with `axis r` declared) or by SPLITTING the head axis into `(g, r)` (`transformer_gqa_split`, no index arithmetic); the
two compute bitwise the same `H` on Lean, eager and jit. `transformer_gqa_mha` is the standard multi-head program on key/value weights replicated per head (`W_K[l, h] = W_K[l, h / 2]`, built
with `Nat` division in the Lean env builder). All three are checked against a numpy model whose key/value weights are `W[:, h // R]`, and the flat plan against the multi-head plan on weights
replicated in Python (bitwise). The binary32 headroom is thin (1.7x); the weight seeds were chosen by measurement. Observed numbers, the seeds tried, the probe findings and the mutation table:
section 15 of `papers/semantics/jax_scan_record.md`.

`transformer_cross` and `transformer_cross_hoisted` (each with a `32` sibling) are a decoder layer with CROSS-ATTENTION to an external memory `Mem[t, m]` inside the same scan: causal self-attention, then
UNMASKED attention whose keys and values come from the memory (t = 7 against q = s = 5; h = 3, k = 2, cross head width j = 6, all pairwise distinct), then the MLP. Unlike the other scan fixtures the
plan also exports the stacked cross tables `Kc[t, h, j, l]`, `Vc[t, h, j, l]` (exactly `H`, `Kc`, `Vc`; NaN in layer 2 only, compared on layers 0 and 1). `transformer_cross_hoisted` is the naive
`Kc[t, h, j]` without the layer axis: a statement that reads no scan state runs once BEFORE the scan with `l` an ordinary axis and is summed over every layer, pinned as that semantics. Checked against a numpy
decoder-layer model, with non-vacuity gaps (no cross block, every and each single memory row, memory from the layer state) and gradient pins through the plan that include `Mem` (on the NaN-sentinel stacks the
`Mem` gradient is NaN, 0 * NaN, so the gradient pins use finite layer-2 K/V cross weights). Observed numbers, the binary32 headroom (2.4x and 1.7x) and the mutation table: section 18 of `papers/semantics/jax_scan_record.md`.
`transformer_cross_wide` (+ `32`) is the same model with a memory of its OWN width, `Mem[t, e]` and `W_Kc[l, h, j, e]` with e = 8 against the model width m = 4 (the shape solver refuses a mix-up of the two
widths; the value pins add that every memory width unit matters): section 18.1 of the record.

`conv1d_cnn`, `conv1d_causal` and `vit_patch` (each with a `32` sibling) are the first fixtures whose COMPUTATION is an affine read (`stride * o + dilation * i + bias`): a 1-D CNN (valid, then a stride-2 dilation-2 convolution reading
an intermediate, bias, relu, mean pool, linear head, softmax), a TCN residual block (two dilated CAUSAL convolutions, left zero padding by a negative bias, a 1x1 skip) and a patch embedding (window = stride, plus a positional embedding) that is
the base state of the standard layer scan. `einsumOnly` refuses them with `nonProjectionRow` (a strided or dilated read) or `nonzeroAffineBias` (any nonzero bias); the evidence door accepts a purely linear convolution, so each fixture
holds a relu or softmax. Checked against numpy explicit-loop models, with non-vacuity gaps, bitwise CAUSALITY (TCN) and PATCH LOCALITY (ViT) pins on the eager runtime, and gradient pins against pure-JAX `lax.conv` models and finite differences.
Observed numbers, the binary32 headroom (3.7x, 13.6x, 2.8x), the mutation table (two brief mutants were refused by the shape solver, which treats some affine windows as exact size equations) and the parked items: section 19 of the record.

**1-D U-Net.** `unet1d_add` and `unet1d_cat` (each with a `32` sibling) are two-level 1-D U-Nets: causal convolutions, a pool to half the length, a bottleneck, an upsample back, a skip from the encoder, a decoder convolution and a 1x1 output
convolution. `unet1d_add` uses MAX pooling (`maxreduce(E1[2 * p + k, d])`, a true max), a TRANSPOSED-convolution upsample (`Up[2 * p + k, d]`, a bijective multi-axis scatter) and a SUM skip; `unet1d_cat` uses MEAN pooling (scalar input `Hf = 1 / 2`),
a NEAREST-neighbour upsample (two scatters into one tensor) and a CONCATENATED skip (two scatters into `Cat[o, z]`). A binary32 program must declare the multi-writer tensors (`tensor Up(o, d), Cat(o, z)`). Pinned against numpy explicit-loop
models with wrong-model gaps, bitwise placement, eager-runtime locality (the U-Net is not causal) and gradients against a pure-JAX `lax.conv` model and finite differences. A U-Net body inside a scan is NOT supported: strided reads of
step-local intermediates, step-local scatters, two writers into the scan state and multi-axis scatters inside a scan are refused on the Lean side. `unet1d_cat32` binary32 headroom is thin (1.2x). Numbers, the probe, the mutation table (10 kills, 1 refusal) and the parked list: section 33 of the record.

**2-D U-Net.** `unet2d_add` and `unet2d_cat` (each with a `32` sibling) are the same two programs on an image `X[u, v, c]` (8 x 12 x 4): 3 x 3 causal convolutions (top-left zero padding on both spatial axes), a 2 x 2 pool, a 3 x 3 bottleneck, a 2 x 2
upsample, a skip, a decoder convolution and a 1x1 output convolution. `unet2d_add` uses MAX pooling (`maxreduce(E1[2 * p + k, 2 * r + m, d])`, window axes `k`, `m`), the TRANSPOSED-convolution upsample `Up[2 * p + k, 2 * r + m, d]` (a bijective
multi-axis scatter) and a SUM skip; `unet2d_cat` uses MEAN pooling (scalar input `Hf = 1 / 4`), a NEAREST-neighbour upsample (FOUR scatters into one tensor) and a CONCATENATED skip. No code change was needed: the earlier "2-D is gated on F3-b
stage 2" label was wrong for the feed-forward case (stage 2 is multi-axis scatter rows inside a SCAN). Axes of one tensor may share an extent here (3 x 3 taps, 2 x 2 windows); the 1-D "pairwise distinct" rule was a precaution. Pinned by
`unet2d_pins` and `unet2d_grad_pins` like the 1-D fixtures (numpy explicit-loop model, wrong-model gaps including a transposed kernel and exchanged transposed-convolution window axes, bitwise placement, locality for all 96 pixels, gradients). Binary32
uses a per-fixture value tolerance of 1e-5 (`Traits.model_tol32`), not the shared 1e-6: the 36 to 90-term sequential binary32 sums measure 2.2e-6 / 2.8e-6 against the numpy model. A 2-D body inside a scan is NOT supported (the 1-D refusals apply, with the
multi-axis scatter genuinely needed). Numbers, the mutation table (14 kills) and the parked list: section 34 of the record.

`rnn_gru`, `rnn_lstm` and `rnn_bi` (each with a `32` sibling) scan over TIME instead of layers: the scan axis indexes the input sequence (`X[t, i]`, a per-step input read), the weights are shared across the six steps, the state is a vector read through a renamed axis
(`Uz[d, e] · H[e, t]`) and the update is a gated nonlinear cell. A GRU with a sequence-to-one head (a PINNED read of the final state `H[d, 6]`, then a softmax), an LSTM with TWO states in one scan and a per-step readout that keeps the time axis (`Yt[t, v]`), and a
bidirectional tanh-RNN whose backward layer reads the REVERSED sequence `X[5 - t, i]` in the same scan. The term grammar has no subtraction (`1 - z` goes through the scalar input `Neg = -1`) and no state read at `t +1` on a right-hand side (the new cell state is an
intermediate); the stacked input needs the iteration extent (seven rows, the seventh a never-read NaN spare slot). Checked against numpy explicit-loop models with non-vacuity gaps, bitwise TIME CAUSALITY (forward and backward) and spare-slot pins on the eager runtime, and
backpropagation-through-time gradient pins against unrolled pure-JAX models and finite differences. Observed numbers, the binary32 headroom (21.7x, 19.2x, 8.2x), the mutation table and the parked items: section 20 of the record.
`rnn_stack` (and `rnn_stack32`) adds a two-layer Elman RNN in ONE scan in which layer 2 reads layer 1's NEW state of the same step through an intermediate (a within-step dependency between two states); its time-causality pin requires BOTH states to respond in the same step (`s = t + 1`), which a layer 2 reading the OLD layer-1 state would fail (section 20.1 of the record).

`kv_cache`, `time_layer`, `rnn_skew` and `layer_skew` (each with a `32` sibling) cover layers/time without nested scans: an additive KV cache with causal data masking, sequential time-then-layer scans, an old-state two-layer RNN in one merged scan, and layers as an ordinary tensor axis with an old-layer shift (NOT a true stacked RNN). Every history and explicit-time table is pinned on Lean/eager/jit against independent NumPy loops; cached attention also matches independent full-prefix causal recomputation. Pins cover non-vacuity, bitwise time causality, live-but-masked initial cache contents, and NaN spare slots; all float-input gradients match independent unrolled JAX models and finite differences (finite spare `X[5]` only for KV/layer-skew gradient environments). Binary32 value headroom is 25.63x, 5.09x, 8.34x and 8.58x; all eight accepted hand mutants were killed. Programs, NaN handling, ordering decisions, measurements and parked capability work: section 27 of the record.

`kv_window` and `kv_lag` (each with a `32` sibling) read prior KV state history at `t + u - 4` and `t - u`, respectively. Extent-aware production causality proves these reads safe without a mask; `Mk` only excludes negative, zero-padded slots. With five steps and a five-slot window, both attend to `[K0, k_0, ..., k_{t-1}]`, not the current token. Independent input-only NumPy and Python-loop JAX models pin all six finite exports, padding, bitwise causal prefixes, history influence and gradients; binary32 value headroom is 25.63x. Seven accepted fixture mutants and seven checker mutants were killed; the future-slot mutant was refused at prepare. The indexed profile keeps its strict read rule. Measurements, mutation tables and remaining scope: [record section 29](../../papers/semantics/jax_scan_record.md#29-extent-aware-state-history-causality-and-kv-windowlag-fixtures-2026-11-25).

Step-aware `where` masks (a mask inside a scan step statement that mentions the scan's own iteration axes, e.g. `where s <= t`) render on JAX as a stacked, step-major `"include"` table: its length is `steps * prod(shape)`, row `r` is the table under step context `r` (rows in `allCoords` order, each row in the usual row-major coordinate order), and the record gains `"mask_context_rank": n` right after it. The marker is present iff the rank is greater than 0, so every rank-0 record (and every earlier fixture) is byte-identical to before. The runtime keys such a node by `id(node)` in the scan's `stacked` map and reads the current step's row through the existing `slicer`; a marker without a slicer (outside a step block) is a `ValueError` at execution, and a marker on a non-axiswise node, with a rank that is not an int >= 1, without a table, or with a table that is not `steps * prod(shape)` entries is a `ValueError` at scan validation, checked even for zero steps and pinned by negative cases in `kv_stepmask_pins`. `axiswiseContextMask` now remains only as the refusal of a rank > 0 node with NO step contexts (hand-built base-block or top-level plans). `smGridProg` pins the two-axis table layout. `kv_where` (each with a `32` sibling) is a full-prefix causal mask, `where s <= t`, on the cached-attention softmax, pinned against independent causal recomputation; `kv_slide` is a sliding window of 3 (`where s ≤ t ∧ s > t - 3`) whose masked weights are also written to `Ph`, so the exact zero padding and the live columns summing to 1 are pinned on an exported tensor. Both are siblings of `kv_cache`, which is kept unchanged with its NaN spare row and `Mk`. `evalplan_nonlin_stepmask_fast.py float64|float32 GENERATED_MODULE` is a fast differential over only the four step-mask fixtures (it reuses the smoke runner's checks, about 20 s per precision instead of about 8 minutes); it needs the two symlinks `.cache/generated_evalplan_nonlin_stepmask_fast{64,32}.py` to the generated nonlin modules (`generated_evalplan_nonlin_smoke{64,32}.py`); it is for iteration and for mutation entries, and the full `evalplan_nonlin_smoke.py` runner remains the gate. Record: [`papers/jax_step_mask_record.md`](../../papers/jax_step_mask_record.md).

`rnn_layers_skew`, `rnn_layers_native` and `grid_dp` (each with a `32` sibling) cover TRUE new-state stacked layers and a grid DP using one seven-step diagonal scan, without a capability change. The shift-matrix RNN exports an in-program unskew; the native `l - 1` read zero-pads layer 0; the grid carries its northwest dependency through a delay line. Independent unskewed NumPy loops pin every export, including held slots and hoisted `Ix`. Finite-padding, same-time all-layer response, upward-only information flow and southeast-cone pins are bitwise where claimed. All input gradients are finite and eager/jit bitwise equal; model-input gradients match independent true-model JAX loops and NumPy finite differences (structural tables, including grid coefficient matrices, are frozen in these references). Binary32 value headroom is 10.89x, 10.89x and 14.34x; all eight accepted mutants were killed by independent value pins. Programs, exact domains, errors, gradient headroom and process-budget breaches: [record section 28](../../papers/semantics/jax_scan_record.md#28-skewed-single-scan-execution-true-stacked-layers-and-grid-dp-2026-11-24).

`ssm_diag` (and `ssm_diag32`) is a diagonal state-space model: `h' = A * h + B x`, `y = Wy h' + Wd x`.
One six-step scan writes the state and readout histories, including the initial slots `H0` and `Wy H0`.
Unlike the gated RNNs it is linear (`linear_ok`, following the scan survey). Every export on Lean, eager and
jit is checked against BOTH explicit NumPy time stepping and an independent causal-convolution formula.
Eager/jit pins additionally check geometric impulse decay, initial-only and exact-zero responses, and no
mixing between state coordinates; causality, the unused NaN input row and its zero gradient are pinned.
Gradients of the final readout cover every input, against an unrolled pure-JAX model and finite differences
of the convolution formula. Binary32 value headroom is 6.9x; observed values and eight mutation controls
are recorded in section 21 of `papers/semantics/jax_scan_record.md`.

`gnn_dense` (and `gnn_dense32`) is a two-layer directed mean-message GNN with separate self projections,
tanh activations, sum pooling and a graph-classification softmax. Its numeric adjacency has varied positive
degrees, asymmetric edges and a node disconnected from the others (with its self loop retained).
All twelve exports are checked against NumPy target/source loops on Lean, eager and jit. Eager/jit
checks pin node-relabeling equivariance, graph-readout invariance, one-/two-hop locality and disconnected-node
isolation. Gradients cover all nine float inputs, including numeric adjacency and degree normalization,
against an independent dense JAX model and NumPy finite differences. Binary32 value headroom is 8.1x.
This fixture has no scan or scatter node: indexed `Src[e]`/`Dst[e]` gather/scatter is refused by the current
DSL parser, not unlocked by affine scatter support. Values, mutations and the probe are in section 22
of `papers/semantics/jax_scan_record.md`.

`gnn_edges` (and `gnn_edges32`) works around that indexed-syntax limitation WITHOUT changing the DSL:
compact integral Src/Dst inputs produce exact one-hot selectors via `relu(1 - abs(id - node))`
(absolute value is two relus; minus uses `Neg = -1`). Ordinary contractions gather sender/receiver
features and sum nonlinear, edge-conditioned messages at destinations. The graph includes parallel
edges with different attributes, a self edge and an isolated node. Pins cover all seventeen exports,
exact masks, same-plan runtime rewiring, node/edge permutations and edge-local perturbations.
Five feature/weight gradients are checked against native JAX indexed gather/scatter and NumPy finite
differences; routing IDs and helper constants are frozen, not differentiated. Inputs must be finite,
IDs integral/in-range and coordinates exactly representable. This is a DENSE O(edges * nodes) encoding,
not native sparse indexing or a scatter plan node. Binary32 value headroom is 6.5x; section 23 of
`papers/semantics/jax_scan_record.md` records observed values, constraints and eight mutation controls.

`moe_dense` (and `moe_dense32`) is a dense mixture of FIVE distinct two-layer GELU experts, combined
by an input-dependent softmax gate over the expert axis. All experts execute on all four input rows;
no top-k routing or scan is involved. Every export is checked against NumPy row/expert loops.
Eager/jit pins check expert-relabeling invariance, bitwise batch-row locality, and that perturbing
EACH expert affects the mixture only through its own gate weight without changing routing/other experts.
Seven input/router/expert gradients are compared with independent JAX softmax/vmap and NumPy finite
differences; the OnN bias-broadcast ones vector is frozen. Binary32 value headroom is 8.6x.
Section 24 of `papers/semantics/jax_scan_record.md` records data, observations and eight mutation controls.

The separate [`EvalPlanLogicSmoke.lean`](./EvalPlanLogicSmoke.lean) and
[`evalplan_logic_smoke.py`](./evalplan_logic_smoke.py) extend the progression to the logic side.
Viterbi uses a four-state, five-emission max-plus recurrence with a runtime Boolean transition mask,
exporting the complete score history and final best score. An independent exhaustive path enumeration
checks every cell, not a second implementation of the recurrence. Native argmax/backpointers and
traceback are not supplied. Boolean reachability computes all-pairs reflexive closure with an
OR/AND scan; queue-based BFS distances independently determine every bounded-hop history cell.
Thirteen cases cover state/node permutations, input sensitivity, time causality, an unused NaN
emission row, additive score shifts, impossible/tied sequences, diamonds, cycles, isolated nodes,
empty/self-only graphs, and a chain requiring five hops.
The reference evaluator and checked binary64/binary32 plans agree exactly (dyadic inputs, no
tolerance); scan structure, algebras, exports, and max-plus and Boolean-reachability rendering
acceptance are pinned before emission. The separate max-plus runner additionally checks the seven Viterbi
cases and the six Boolean reachability cases through named/positional JAX eager/JIT execution in both
precisions, the reachability values against the independent BFS oracle (`evalplan_logic_smoke.py`).
See section 25 of [the example record](../../papers/semantics/jax_scan_record.md).

Max-plus metadata preserves the checked read cast and scan initialization.
Empty factors contribute zero; empty reductions/terms contribute negative infinity. A tropical OOB
read, bare or unary, makes its term's contribution negative infinity whatever the other factors hold. A false value of a Boolean-source READ
is a scalar factor, not a universal annihilator: a false Boolean-source mask plus positive infinity
can produce NaN. A false Iverson factor or an out-of-range read instead selects the reduction identity for its whole term.
Finite/zero/infinity fixture results compare raw bits; NaNs compare patterns, not payloads.
The ordered addition uses a custom JVP so its IEEE signed-zero primal correction does not erase
the ordinary finite-input addition derivative. Viterbi gradients match independently enumerated
winning-path counts for the baseline, a changed winner, state relabeling and both sides of a
positive-margin near tie, including initial-state and spare-row pins. Checked witnesses also
distinguish cancellation-sensitive factor order, mixed zero/negative-infinity state initialization
and nonempty-source unary padding.
No derivative at a genuinely nondifferentiable tie or a nonfinite active path is promised.
What the runtime actually returns there (probed on a single max-plus reduction, binary64; behavior,
not a promise): at an exact tie the LAST maximal element in reduction fold order receives the whole
gradient (`[2, 2, 1]` gives `[0, 1, 0]` and `[2, 2, 2]` gives `[0, 0, 1]`, where `jnp.max` would
split `[.5, .5, 0]` and `[1/3, 1/3, 1/3]`), because the ordered max keeps the right operand when
`a <= b`. When the output is NaN (for example `+inf` plus `-inf` in one factor product) the gradient
is finite and one-hot onto the first NaN-producing entry (the ordered max keeps the first NaN it
meets). Neither is part of the winning-path gradient the pins above check.
Executable evidence
remains outside this capability (min-plus assignments and scans are admitted since the min-plus slice: "Min-plus on JAX" below; max-plus, min-plus and Boolean-destination scatter since the tropical-scatter and Boolean-destination slices: "Scatter steps" above). See [the max-plus plan](../../papers/semantics/jax_maxplus_plan.md)
and, for the Boolean-algebra extension, "Boolean reachability on JAX" below.

Gradients: `jax.grad` works through the emitted `lax.scan` as is (no runtime change). The driver pins the gradient of `sum(C * H[:, :, 2])` of `transformer_scan` over every
float input, in both precisions, eager and jit: finite, exactly zero on the never-read NaN layer-2 weight slices, equal to the same loss through the unrolled plan
and to the autodiff of a pure-JAX model, and its directional derivatives equal central differences of the float64 numpy model. The pins are checked by `stop_gradient`
mutants of the runtime (forward values unchanged, so only the gradient pins can see them). Numbers, tolerances and the mutation table: section 14 of
`papers/semantics/jax_scan_record.md`. The same gradient pins also cover `transformer_mqa`, the three mask fixtures and the three GQA programs (against a pure-JAX model and finite differences; each
mask has a one-row loss whose gradient is exactly zero outside its backward receptive field; the GQA programs' gradients agree, the multi-head replicas' summed per group): section 16 of the record, with
the runtime mutants that only these pins catch (all-masked-row NaN gradient, a 1e-14 mask leak) and the program and data mutants for the GQA split, multi-head and binary32 programs.

`scan_postrole` / `scan_postrole32` run six post-scan statements with the scan axis as an ordinary axis through
both backends (`iter l = 4`, `S[j,l] = X[j]·G[j]^l`): a sum over `l` against an external tensor
(`Ysum := S[j,2]·V[l]`), a free read of the state summed over `l` (`Yfree := S[j,l]·V[l]`, NOT the per-step
reading), a read-out table, a broadcast, a masked softmax over `l`, and a count over `l` (`Zc := S[j,2]·M[l]`).
The count uses an input mask `M` (this fixture predates the Iverson lift, which now also lowers predicate factors in real nodes); the Iverson form is pinned on the Lean backends in `Eval.Plan.ScanCompileTest`. Every pin recomputes from
the fixture's inputs in numpy, never from a view's own outputs.

Run: `./run-evalplan-nonlin.sh` (and `./run-evalplan-scatter.sh`) first. The generated `.cache` modules go
stale, and a Python mutation manifest runs against whatever is there. Then, from the repository root:
`leanncd/jax_emit/mutation_python_manifest.py papers/semantics/jax_scan_mutations_python.json`
(runtime, 6 entries) and `leanncd/scripts/mutation-manifest.sh leanncd papers/semantics/jax_scan_mutations_post.json`
(Lean gate and emitter, 11 entries; add `--check` first to validate the pins without building).
The Python runner takes `--control end`: no per-entry control re-run, one control per verifier at the end
(default `each` is unchanged); `mutation_python_manifest_selftest.py` checks its control flow.
`only` narrows mutants for the two `*_fast` verifiers; baselines and controls remain full.
`leanncd/scripts/mutation-impact.py --repo <checkout> --since <git-rev>` is advisory only; UNKNOWN entries still need running, and UNMATCHED files are ones no entry depends on (the selector cannot say).
Library targets follow Lake's globs: `Foo.*` includes `Foo` and its submodules; `Foo.+` includes only
submodules and does not require `Foo.lean`. A missing `Foo` for `Foo.*` is reported as UNKNOWN.

### Iverson factors in real and max-plus scans (the Iverson lift)

`lowerAffineTerm` and the runtime's `_check_factors` no longer refuse an Iverson factor outside a Boolean node: the record is the same static 0/1 `include` table (one entry per iteration coordinate, stacked step-major in a scan step block) and the runtime selects on it. A guard-false contribution is EVALUATED, not skipped, and the term's factor product at that point is then the reduction identity (real `0`, max-plus `-inf`, min-plus `+inf`; a select, so an `inf` or NaN held by another factor does not reach the reduction). The Lean causality checker (`termCausalityGuards`) certifies a state read under an Iverson guard for BARE reads only, whatever initial value the captured state starts at: a real reader of a max-plus or min-plus history renders (`grid_hist_max`, `grid_hist_min`: weights `-1` and `0` on the guarded read, so a leaked `±inf` would show). A tropical reader of the opposite tropical history has no legal source spelling (the DSL's `sortCastUnsupported`). A guard that admits a slot not yet written, and an inline-unary read, stay refused (`stateReadNotCausal` at `prepareEvalPlan`, `causalityFailure` for a raw plan; see `ScanIversonRefusalTest`). `einsumOnly` and the affine-table candidate conversion (`requireNoIverson`) still refuse Iverson. Min-plus is admitted on the affine-reference path as of the min-plus slice (see "Min-plus on JAX" below); a min-plus reader of a min-plus or of a real-written history under an Iverson guard, and a REAL reader of a min-plus history, are accepted and render, and a min-plus reader of a max-plus history is a `sourceInvariant` refusal. Fixtures (nonlin differential, `evalplan_nonlin_ivlift_fast.py float64|float32 GENERATED_MODULE` for a ~80 s run per precision (observed 78.7 s float64 with 24 fixtures; 78.5 s float64, 78.0 s float32 with the earlier 21, run in parallel) over only the twenty-four Iverson-lift fixtures `kv_hist`, `lin_hist`, `dp_segment`, `kv_nat`, `kv_nat_inl`, `kv_nat_inl_win`, `kv_nat_qinl`, `kv_nat_empty`, `kv_nat_win`, `kv_nat_zero`, `kv_mh`, `kv_mh_inl`, `kv_mh_dep`, `kv_nrm`, `kv_l2`, `kv_nrm_win`, `kv_l2_win`, `kv_nrm_inl`, `kv_l2_inl`, `dp_realhist`, `dp_empty`, `dp_min_segment`, `dp_min_realhist`, `dp_min_empty` (the first three were its original scope; it also runs `kv_nat_pins`, `kv_mh_pins`, `kv_norm_pins`, `dp_grad_pins`, `kv_nat_zero_pins`, `dp_realhist_pins`, `dp_empty_pins`, `dp_min_segment_pins`, `dp_min_realhist_pins` and `dp_min_empty_pins`); it needs the symlinks `.cache/generated_evalplan_nonlin_ivlift_fast{64,32}.py` to the generated nonlin modules): `kv_hist` (natural history `Kh[k, t+1] := Kn[t, k]`, masked softmax over `s <= t`; no production change), `lin_hist` (real `Y[v, t+1] := Kh[k,s] . Qr[t,k] . [s <= t and s > t - 3] . Vh[v,s]`; the window cuts nonzero history, so the runtime's guard is value-visible), `dp_segment` (max-plus prefix DP, window 3 via `s <= t and s > t - 3`, `iter t = 7` runs 6 steps, one absorbing `-inf` row; its `-inf` cells are accepted by `require_lean_close` for this fixture only). Value pins against independent numpy models; `jax.grad` through the emitted scan is finite for the max-plus DP (no NaN from `where` + `-inf`) and equals a pure-JAX model and central differences for the real fixtures. Record: [`papers/jax_iverson_lift_record.md`](../../papers/jax_iverson_lift_record.md) (written at landing). The later fixtures `kv_nat` / `kv_nat_win` (natural softmax KV cache with values; the `[s <= t]` factor on the value read exists only for the causality certificate; since the `propagateStepMasks` phase `kv_nat` omits it and the pass appends the producer's mask, while `kv_nat_win` keeps it written; see the record's 2026-11-30 (2) addendum) are described in the record's addendum "Addendum 2026-11-29: kv_nat natural KV cache fixtures"; `kv_mh` (guard omitted, supplied by `propagateStepMasks`) / `kv_mh_dep` (two heads, masked shape `[2, 6]`, the first fixtures that read the step-mask row at rank 2; pinned by `kv_mh_pins`, with the layout-transposing mutant P9 in the mutation manifest) in "Addendum 2026-11-30: multi-head step-mask fixtures".

### Boolean reachability on JAX

The six Boolean reachability fixtures of `EvalPlanLogicSmoke.lean` run through named and positional JAX,
eager and JIT, in both precisions (`run-evalplan-maxplus.py`); their values are replaced into the logic
fixtures and checked by the unmodified independent BFS oracle in `evalplan_logic_smoke.py`, with no
tolerance. Execution is over the real carrier under the `.booleanReach` profile.

A seventh fixture, `reachability_weighted`, runs the same program with NON-0/1 `Edge` weights (0.5, 0.25, 0.75, 2,
0.125; dyadic, so binary32 is exact) through both plan entry points. Boolean values are carried as floats and never
normalised (D6), so `Reach` is a bottleneck (max-min) closure; its oracle (`weighted_reach_oracle`) enumerates walks and
asserts that a 0/1 cast of `Edge` and a product-for-min fold would each give a different `Closed`. Hand mutants casting
`Edge` to 0/1 at the named entry (`run_named`) and at the positional entry (`run_plan_positional`) are killed by this
fixture alone, in both precisions (every 0/1 fixture still passes under them).

**Record contract** (emitter doc comment of `renderScanNode` in `EvalPlanCodegen.lean` is the source of truth):
- A Boolean-algebra node carries `"algebra": "boolean"` and `"semantics": "ordered_boolean_v1"`; each read factor
  carries `"tag": "read"` and `"real_to_bool"` (`true` for a real source, the checked `realToBool` flag), with no
  `bool_to_tropical` key.
- An Iverson factor is `{"tag": "iverson", "include": [0|1, ...]}`: one entry per coordinate of its term's full
  `iteration_shape` (the iteration basis in positional order, in `allCoords` order; for compiled plans context,
  then output, then reduction positions; `1` where the predicate holds), decided in Lean by `iversonIncludeTable`. In a scan step block the table is stacked step-major, like
  that term's `safe_index` and `mask` tables, so a step-dependent predicate is a different table per step.
- A Boolean scan record needs no `state_init`. The `Closed`-shaped node (a real destination reading a Boolean
  source) is a plain real record with no `tag`/`algebra` keys.

**Runtime semantics** (`evalplan_affine_runtime.py`): the factor fold is `_ordered_min` seeded `1`, the reduction
and term fold is `_ordered_max` seeded `0`. Both are `where`-based and follow Lean's tie rule: min keeps its first
argument on a tie, max its second. NaN spreads. Values are not normalised to {0, 1} (`0.5` propagates) and Boolean
inputs are not validated. A read with `real_to_bool: true` is the exception: it yields `1` or `0` by Lean's truth
test (not equal to zero, so NaN is true and `-0` false), and an out-of-range read is still the reduction identity, never
cast. The test reads the bits (`_is_true`, shared with the tropical Boolean cast), because XLA compares a subnormal
equal to zero. A subnormal that JAX ARITHMETIC would have produced is already flushed to zero before the cast (see
the flush-to-zero limit above), where Dense keeps it and reads true. Where an Iverson factor's `include` entry is 0 the term's product is the reduction identity (Boolean and real `0`, max-plus `-inf`); the runtime evaluates no predicate.
The runtime fails loud on an `include` that is not one 0/1 entry per
iteration coordinate, an `include` key on a read, a `boolean` algebra tag without `ordered_boolean_v1`, a Boolean read
missing `tag` or a boolean `real_to_bool`, combining `real_to_bool: true` with `unary`, or carrying `bool_to_tropical`, and a node whose `algebra` tag was dropped while its
reads still carry `real_to_bool`/`bool_to_tropical`. It does not catch TOTAL loss of the Boolean metadata: a node with
`algebra`, `semantics` and every read key stripped is a valid real record (with an Iverson factor too since the Iverson lift) and runs as sum-product
(observed: two empty-factor terms give `2.0` where the Boolean node gives `1.0`; a one-read term over three ones gives
`3.0`). That case is guarded by the emitter (the `idIversonAssign` donor pin (fixture in `JaxFixtures.lean`, guards in `EvalPlanCodegenTest.lean`), plus the `BR-T2-NO-BOOLEAN-NODE-META` and
`BR-T2-NO-BOOLEAN-READ-TAG` mutants), not by the runtime. Gradients through Boolean nodes are unsupported and untested.

**Runner counts** (as of the Iverson-lift slice; the min-plus slice's counts are in "Min-plus on JAX" below), per precision (the same in binary64 and binary32): 72 checked views (eight
are `iv_maxplus_node`, `iv_real_node`, `iv_maxplus_scan_base` and `iv_real_scan_base`, eager and jit: the Iverson factor on the
UNSTACKED include-table path of a non-scan max-plus node, a non-scan real node and a max-plus and a real scan base block, pinned against
numpy loops whose excluded cells hold larger finite values), 54
refusals (the Iverson lift removed the two `iverson_in_*_node` refusals, four views), 56 source views (14 logic fixtures x named/positional x eager/JIT), 5 gradient input points, 20
point-forward views, 20 gradient views.

**Known limitation (pre-existing, not fixed here).** Under `jit` the real sum-product fold `0 + (-0)` gives `-0`
(XLA drops the literal `+0` seed); Lean and eager JAX give `+0`. This is the already documented jit signed-zero pitfall
(`LeanNCD/Eval/Plan/AGENTS.md`; pinned for the affine corpus as `KNOWN_DIVERGENT` in `evalplan_affine_smoke32.py`).
The six reachability fixtures never produce `-0`, but a caller can reach it: Boolean inputs are not validated, and with
the `Edge` "false" entries set to `-0.0` the `Reach` result holds 30 `-0` cells (observed, binary64 `8000000000000000`,
binary32 `80000000`; Lean, the reference and the plan agree bitwise). The `Closed` node (`Closed[i, j] := Reach[i, j, 6]`, a real sum-product node reading the Boolean state) turns each
`-0` into `+0` in Lean (observed: `Closed` has only `+0` and `1.0` cells; the reference and the plan agree bitwise), and,
per the documented pitfall, in eager JAX (real `0 + 1*x`; not separately run for this input). Under `jit` that `Closed` fold would keep `-0`, because XLA drops the literal `+0`
seed; this is inferred from the documented dropped seed and was NOT run by any fixture, so it is an unpinned bitwise
difference that the BFS oracle cannot see.
The Boolean folds do not use the ordered-add seed. Mutation records:
`papers/semantics/jax_boolean_reach_mutations_post.json` (Lean gate and emitter, 9 entries, `mutation-manifest.sh`) and
`papers/semantics/jax_boolean_reach_mutations_python.json` (runtime and verifier, 33 entries, `mutation_python_manifest.py`).

### Min-plus on JAX

Min-plus (`(+, min, +inf, 0)`: `admittedAlgebraMin` / `admittedAlgebraF32Min`) renders and runs under
`affineReference`, for assignments and scans, in binary64 and binary32. There is no new profile
constructor and no per-direction predicate: the two tropical directions are ONE descriptor,
`TropicalDir` (`max`, `min`) in `Eval/Plan/Executable.lean`, with `.algebra` (per storage kind), `.initValue`, `.all`,
`.ofAlgebra?` and `.ofAlgebraFor?`. `.maxPlus` (and its superset `.booleanReach`) admit every direction through the single
`JaxRenderProfile.admitsTropical` (the constructor keeps its historical name); `JaxRenderProfile.admitsStateInit` admits a `.negInf`
or `.posInf` scan state iff the profile admits tropical and some direction starts there; `jaxAssignSupported` has one `tropical` flag.
Every Lean match is wildcard-free, so adding a direction is compile-guided in Lean (the list `TropicalDir.all` too, via `TropicalDir.mem_all`); the Python tables `_TROPICAL`/`_STATE_INIT` and the emitter strings are guarded by no compiler, only by the runner and fixtures (a missing Python row is a runtime `ValueError`). A gate-only change can no longer render
min-plus as real with init `0`. The emitter holds `tropicalAlgebraTag` (`max_plus` / `min_plus`), `tropicalSemantics`
(`ordered_max_plus_v1` / `ordered_min_plus_v1`) and `stateInitMarker` (`zero` / `neg_inf` / `pos_inf`), all wildcard-free, and
selects the node keys through `TropicalDir.ofAlgebra?`. The runtime holds two tables: `_TROPICAL` (`max_plus`, `min_plus`: semantics
string, ordered reduce op, reduce identity, display name) and `_STATE_INIT` (`zero`, `neg_inf`, `pos_inf`); `_algebra` returns a
5-tuple with an explicit tropical flag, and an unknown tag or marker raises, never defaults. A Boolean source read by a min-plus
statement is admitted (true -> `0`, false -> `+inf`, the exact checked cast flag preserved), and so is an Iverson factor
(a guard-false point is `+inf`). Empty factors contribute `0`; empty reductions and terms contribute `+inf`. At an exact tie
`_ordered_min` keeps its FIRST operand, so the first minimal element receives the gradient (the max-plus rule mirrored; pinned by
`min_multi_term_tie_grad`); `bool_min_tie_order` pins the signed-zero tie order of the forward value.

Min-plus scatter is admitted by the tropical-scatter slice ("Scatter steps" above), through the same runtime lines as max-plus. Boolean-destination scatter is admitted by Slice B2 (see above). Still refused: the einsum, candidate and evidence paths, and
cross-sort casts the DSL refuses (`sortCastUnsupported`). Pointwise and axiswise nodes carry no algebra field and are unchanged.

Silent-misrender hazards (each renders fine and computes the wrong thing, so each has a pin): (1) a gate that admits a direction
while the emitter picks record keys independently renders min-plus as real with init `0`; the single descriptor removes the class,
and the `MAX-T1-SCAN-MIN` (now an acceptance pin), `MIN-T1-SCAN-F32`, `MIN-T1-SCAN-MIXED` and `MIN-T2-NODE-KEYS` pins guard it;
(2) the runtime marker-to-value map: a `pos_inf` accepted without a `_STATE_INIT` row would start a min state at `-inf`
(`dp_min_segment`, `dp_min_empty` see it); (3) an empty-term base (`X[..., 0] := ∅`, abstaining from the sort vote) gets its keys from
the recurrence's algebra: an emitter that tags every empty node max-plus builds green and is killed only through the fixtures
`kv_nat_empty` (the only real-sort killer) and `dp_min_empty` (manual cycle MC-1 in the record).

The max-plus driver and runner also cover min-plus (counts at the min-plus slice's landing; current follow-up below): `EvalPlanMaxPlusSmoke.lean` (17 min-plus driver cases, among them the `tropicalRaw` raw
fixtures per direction and the `mixedMinProg` and `contextMinProg` scans) and `evalplan_maxplus_smoke.py` (max and min cases
merged by direction) print `106 checked views, 80 refusals, 56 source views, 5 gradient input points, 20 point-forward views,
20 gradient views, 8 min-plus gradient views` per precision (was `72 checked views, 54 refusals, 56 source views, 5 gradient input
points, 20 point-forward views, 20 gradient views`). Emission pins: `MAX-T1-SCAN-MIN`, `MIN-T1-SCAN-F32`, `MIN-T1-SCAN-MIXED`,
`MIN-T1-DEFAULT` (default profile stays real-only), `MIN-T2-NODE-KEYS`; `tropicalDirListed` in `test/Eval/Plan/ExecutableTest.lean`
pins that `TropicalDir.all` lists every constructor; `ScanIversonRefusalTest` carries the min-plus matrix (`minOverMin` accepted,
`realOverMin` refused, `minOverMax` a `sourceInvariant` refusal) and `ScanEmptyBaseTest` Row 17 the `∅` min-plus scan. The nonlin
differential gains `dp_min_segment`, `dp_min_realhist` and `dp_min_empty` (91/82 fixtures; the fast differential 24 fixtures).
Record: [`papers/min_plus_jax_record.md`](../../papers/min_plus_jax_record.md); mutation manifests
`papers/min_plus_jax_mutations_post.json` (Lean half, E-a..E-i, G-a..G-d and H-a..H-d) and `papers/min_plus_jax_mutations_python.json` (Python
half, R1..R6; R4, R5 and R6 need the gitignored `.cache/generated_evalplan_maxplus_smoke{64,32}.py` bundles: regenerate them with
`run-evalplan-maxplus.py --python <venv python>`).

### Zero-step validation follow-up (2026-12-06, audit E1/E2)

Zero steps still require supported step-node kinds (`assign`, `pointwise`, `axiswise`), supported nonlinear
function names, complete nonduplicated captures of block inputs, and valid local/external/state slot indices.
Base and step writes validate their state and local output slots; a captured input is a legal block output,
not necessarily a node destination. Step-stacked read/mask/include and step-write tables are empty at zero steps,
even when state and per-step output shapes are nonempty; a static axiswise mask is not step-stacked.
Validation neither divides by zero nor reshapes `(0, -1)`,
and never executes a hypothetical step: the result remains the initial state plus the base overlay.
This is targeted runtime metadata validation, not a general record parser or a change to Lean semantics.

`scan_context_zero`, `scan_context_zero_min` (consistent one-row `Y` inputs) and `bool_scan_zero` now come
from Lean's extent-one programs and reference execution. The old zero-step refusals clone these records,
not multi-step records with only `step_count` changed. The max-plus runner now prints **168 checked views,
82 refusals, 56 source views, 5 gradient input points, 20 point-forward views, 20 gradient views,
8 min-plus gradient views** per precision; the generator emits **20 max-plus/real, 19 min-plus,
14 state-scatter (max-plus and min-plus, `state_scatter_trop_max` / `state_scatter_trop_min`, the two-writer max-plus group
`state_scatter_group_max`, slice 2, see the record's section 39, and the diagonal row `state_scatter_diag_max` plus its externally driven
twin `state_scatter_ext_max`, slice 3 and the scan-dependence marker, section 40, and the two single-axis shifted writers
`state_scatter_shift_group_max`, the group trigger, section 41, the four `ctc_{shift,k}_max[_trap]` CTC forward fixtures, section 42, and their four batched twins `ctc_b{shift,k}_max[_trap]`, section 44),
31 Boolean** fixtures (among them the real-source casts `bool_real_cast` (both zeros, both widths' least subnormal,
NaN, infinity), `bool_real_cast_oob` (an out-of-range real read is not cast) and `bool_scan_real_cast` (in a scan base
and step), and `state_scatter_bool`, slice 1b, see the record's section 38, the four `ctc_{shift,k}_bool[_trap]` CTC forward fixtures, section 42, and their four batched twins, section 44).

`kv_nat_zero` / `kv_nat_zero32` retain exactly the same zero-step outputs and empty tables, with a
never-executed step-only `relu` added to provide a genuine pointwise donor (plan pin `(11, 1, 1)`,
formerly `(11, 0, 1)`). `kv_nat_zero_pins` runs rejection and accept-neighbour checks eagerly and under JIT,
including all supported nonlinear names, static axiswise masks, reordered captures and writes of captured inputs; it asserts
that no step block executes. Nonlin fixture counts stayed at **91/82** for that slice (now 93/84 with the 1-D U-Net fixtures and 95/86 with the 2-D ones).
For targeted regeneration use `bash run-evalplan-nonlin.sh --generate-only`, then
`MUTATION_ONLY=kv_nat_zero,kv_nat_zero_pins <python> evalplan_nonlin_ivlift_fast.py float64|float32 <generated>`.
The generation-only mode does not require Python; normal runs still validate the existing interpreter
before building. Historical audit observations and slice counts above are retained as dated evidence.

## Scaling probe

`run-scaling-probe.sh` measures one mid-sized contraction — `Y[i] := Σⱼ W[i,j]·x[j]`, `i,j` both
ranging over 64, a 4,096-coordinate iteration domain, 1,024× the corpus's maximum of four — against
native `jnp.einsum` computing the same contraction. Not a permanent test: this converts
`papers/jax_evalplan_architecture.md` §5.4's affine-table scaling risk from code inspection into a
measurement (§7.6 row 2).

Measured on the JAX CPU backend, 2026-08-13 (JAX/JAXlib 0.10.0):

- 177,547-byte generated artifact from this one fixture — about 5% of the entire 3,832-case corpus's
  3,424,195 bytes;
- 34 µs affine-table JIT steady-state call (median of 20) versus 7 µs for native `jnp.einsum`, about
  4.9× slower — measured with `.block_until_ready()` inside the timed region, since unblocked JAX
  dispatch understates completion time;
- 340 ms / 15 ms first-call (eager) times for the affine path and native `jnp.einsum` respectively —
  both pay real XLA compilation on first call (`jax.lax.fori_loop`/`jax.vmap` compile their bodies
  even outside an outer `jax.jit`), so this gap overstates the steady-state one.

## Last recorded validation (2026-08-10)

This section is a dated record, not the current setup. The commands that run today are under
[What runs today](#what-runs-today); the Lean toolchain is pinned in `leanncd/lean-toolchain`; and a
Lean build goes through `bash leanncd/scripts/lake-build.sh <leanncd-dir>` rather than the raw `lake build`
line below.

The completed smoke plan was verified on 2026-08-10 with:

- Lean 4.30.0 (`d024af099ca4bf2c86f649261ebf59565dc8c622`);
- Python 3.13.5;
- JAX/JAXlib 0.10.0;
- NumPy 2.5.2; and
- the JAX CPU backend.

The final validation commands were:

```bash
cd leanncd/jax_emit
./run-evalplan.sh
./run-evalplan-affine.sh
./run-evalplan-affine-corpus.sh
./run.sh

cd ../..
"$HOME/.elan/bin/lake" build
```

All four experiment runners passed, and the complete Lean build finished with 8,642 jobs.
