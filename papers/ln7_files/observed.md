# LN-7 observed values (real runs, base 91cfcac04 vs prototype)

Probe: `papers/ln7_files/probe.py <runtime dir> [new]` (same pins, run against the base runtime and the prototype
runtime; interpreter `leanncd/jax_emit/.cache/python/bin/python`, JAX 0.10.0 cpu, x64 on). Records are hand-built
zero-node/one-node plans; the base records carry no `storage`/`input_shapes`.

| Pin | Donor / neighbour | BASE (failing before) | PROTOTYPE (after) |
|---|---|---|---|
| P1 zero-node, same element count | donor `{"num_slots":1,"input_slots":[0],"nodes":[]}` with shape `[2]`; neighbour `(2,)/f64` | `(1,2)/f64` ACCEPTED, returns shape `(1, 2)` | `ValueError: input at position 0 expected shape (2,), got (1, 2)`; neighbour `(2,)/f64` accepted |
| P2 zero-node, empty buffer | clone P1, feed `(0,)`; neighbour: record shape `[0]` fed `(0,)` | `(0,)` ACCEPTED | `ValueError: input at position 0 expected shape (2,), got (0,)`; zero-size record `[0]` + `(0,)` accepted |
| P3 precision (review's `(2,)/f32` vs `(1,2)/f64` zero-node) | clone P1, feed `(2,)/f32` with `dtype=float32`; neighbour: record `storage=float32`, same call | ACCEPTED (record has no dtype) | `TypeError: plan storage is float64, but dtype is float32`; float32 record + float32 call accepted |
| P4 named entry | clone P1 as named (`required_inputs [("X",0)]`) feed `{"X": (1,2)}` | ACCEPTED, eager and under `jax.jit` | `ValueError: input X expected shape (2,), got (1, 2)` eager AND under `jax.jit` (shape is static on a tracer; refusal at trace time) |
| P5 one-node gather `Y[i]:=A[i]`, input `[[3,4]]` shape `(1,2)` | neighbour `(2,)` returns `[3.0, 4.0]` | ACCEPTED, reinterpreted flat: out `[3.0, 4.0]` | `ValueError: input at position 0 expected shape (2,), got (1, 2)` |
| P6 same gather, empty buffer `(0,)` | clone P5 | ACCEPTED, out `[0.0, 0.0]` (empty buffer became zeros, via the `_run_term` empty-source branch) | `ValueError: input at position 0 expected shape (2,), got (0,)` |
| P7 extra name in `run_named` | neighbour P4 | ACCEPTED (extra input `Y` silently ignored) | STILL ACCEPTED: parked sibling, see FINDINGS "Parked" |

The empty-buffer case needs no assertion of its own: the shape assertion covers it (P2/P6), and a record whose
checked shape really has a zero extent accepts the `(0,)` tensor.

## Pins in the committed smoke (`evalplan_affine_smoke.py::check_input_signatures`)

Run on the real generated records (`positionalGraph` fixture and hand-built zero-node records): the runner prints
`input signatures: wrong shape, empty buffer and wrong storage refused at both entry points`. Final set (fix dispatch A):
12 explicit refusal pins + 7 accepted neighbours + one refusal per input of the real positional graph (2 inputs). The
first prototype set had 5 explicit refusals + 3 accepted neighbours + the loop.

## Mutation observations (production code broken, fixture fails, restored)

| Mutant | Edit in `evalplan_affine_runtime.py` | Observed failure (exit 1) | Restored |
|---|---|---|---|
| M1 shape check off | `_require_signature`: `if tuple(tensor.shape) != want:` -> `if False and ...` | `AssertionError: zero-node same element count: accepted` (evalplan_affine_smoke.py `check_input_signatures`) | yes |
| M2 storage check off | `if _STORAGE_DTYPES[storage] != dtype:` -> `if False and ...` | `AssertionError: binary32 call on a binary64 record: accepted` | yes |

Not yet mutated (for the plan's cycle count): the named-entry call site and the positional call site (delete the
`_require_signature(...)` call in `run_named` / `run_plan_positional`): P4 and P1 respectively kill them (M3, M4).
Lean side: the `#guard` strings in `EvalPlanCodegenTest.lean` (ntRender x3, the PlanRec.encode guard and the f32 storage
guard) fail if `lowerInputShapes` or `storageName` is changed; one Lean mutant (swap `.float32`/`.float64` arms of
`storageName`) is the proposed T1 cycle. NOT RUN in this dispatch (budget).

## Lean-side test observations

Base+record change, before test repair: `lake-build.sh JaxEmit` fails with 7 `#guard` errors: `ScanAffineEmitTest:247`
(f32 and f64 renders byte-identical), `EvalPlanCodegenTest:1078` (same claim), `:1412 :1417 :1421` (exact record text),
`:1425` (dtype-free), `:1901` (a `PlanRec` literal missing the new fields). All re-pointed in the prototype; build green.

## Runners (prototype)

| Runner | Result | Wall |
|---|---|---|
| `run-evalplan-affine.sh` | exit 0, last line "Lean checked plan -> affine lookup tables -> ordered JAX reference -> Dense agreement passed" | 54.9 s (incl. a Tests build) |
| `run-evalplan-affine32.sh` (stride 100) | exit 0: 56 binary32 fixtures (46 named, 8 assign, 2 positional), 160 checks, bit-identical except pinned KNOWN_DIVERGENT | ~2-3 min |
| `run-evalplan-scatter.sh` | exit 0 | ~2 min |
| `run-evalplan-logic.sh` | exit 0 `PASS: 14 fixtures x reference/checked64/checked32` | ~1-2 min |
| `run-evalplan-maxplus.py --python <venv>` | exit 0 `PASS max-plus32: ...` | ~2 min |
| `run-evalplan.sh` (einsum path; untouched) | exit 0 | ~1 min |
| `run-evalplan-nonlin.sh` | see FINDINGS "Runners" | |

(Wall times other than the first are approximate: only the first run was timed with `/usr/bin/time`.)

## Golden

`golden.sh check` on base: `EMPTY DIFF (3907 hashes)`. On the prototype: `DIFF: 8 changed, 0 added, 0 removed`, all
JAX driver outputs: `jax/evalplan_affine_corpus.py`, `evalplan_affine_smoke.py`, `evalplan_affine_smoke32.py`,
`evalplan_logic_smoke.py`, `evalplan_nonlin_smoke32.py`, `evalplan_nonlin_smoke64.py`, `evalplan_scatter_smoke32.py`,
`evalplan_scatter_smoke64.py`. UNCHANGED: `evalplan_smoke.py` (einsum text) and `evalplan_maxplus_smoke.py`, and all
3,897 Lean-capture entries. So the recapture is driver-hash-only; no plan/value entry moves.
