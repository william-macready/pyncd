# pyncd

## Quickstart

### Python

From the repository root, use `uv` with Python 3.14:

```bash
uv run python tests/generate_cset_serialization.py
uv run pytest -q
```

The CSV fixtures are generated, gitignored artifacts; on a fresh clone, [the CSV round-trip tests](tests/test_cset_roundtrip.py) fail until the generator runs.

The [Tensor Logic example](minimum_working_example_tl.py) starts or reuses a local diagram server and prints an interactive menu; this smoke command selects Quit:

```bash
uv run python minimum_working_example_tl.py <<< q
```

### Lean (`leanncd/`)

Documented in the [Lean guide](leanncd/AGENTS.md#invoking-lake) and its [gate table](leanncd/AGENTS.md#entry-points); the Python tests do not run these commands. From the repository root:

In a worktree, first run `bash .claude/skills/new-slice/prepare-worktree.sh` (see the [worktree setup guide](.claude/skills/new-slice/)): a cold Mathlib build takes hours.

- Build the default or named Lean targets: `bash leanncd/scripts/lake-build.sh /path/to/checkout/leanncd [target...]`
- Run the full native build and static gates (not golden identity or JAX execution): `bash leanncd/scripts/full-build.sh <leanncd-dir>`
- Check the static hygiene ratchets: `python3 -I leanncd/scripts/check-hygiene.py <leanncd-dir>`
- Check golden identity: `bash leanncd/golden/golden.sh check`

Use the absolute path to your `leanncd/` directory for the path placeholders; omit `[target...]` for the default targets.

### JAX (`leanncd/jax_emit/`)

From [the JAX runner directory](leanncd/jax_emit/), after the Lean worktree preparation above if applicable, use the [documented setup and smoke runner](leanncd/jax_emit/README.md#run-1); the Python tests do not run these commands:

```bash
./setup-python.sh
./run-evalplan.sh
```

For the [ordered affine checks](leanncd/jax_emit/README.md#ordered-affine-reference-and-full-corpus), run `./run-evalplan-affine.sh` (curated fixtures) or `./run-evalplan-affine-corpus.sh` (generated corpus). The [binary32 full-corpus command](leanncd/jax_emit/README.md#binary32-orderedreference32-slice-f32-jax) is `./run-evalplan-affine32.sh 1 1`.

## What is supported and how it is checked

| Capability | Status | How it is checked | Source |
| --- | --- | --- | --- |
| Python `TL` to PyTorch, including scans and `where` masks on softmax and sum-normalization | Tested | `test_dsl_lowering_regressions.py` compares lowered scan fixtures using `where` with a plain PyTorch loop. | [Test module](tests/test_dsl_lowering_regressions.py): “Public-DSL lowering regressions: each case compiles through TL -> morphism -> torch and is checked against a value computed by hand or by a plain torch loop, so a lowering that silently changes the program (rather than failing) is caught.” [Masked scan test](tests/test_dsl_lowering_regressions.py): `@pytest.mark.parametrize('op', [softmax, normalize])`, `def test_where_inside_a_scan_sum_matches_plain_torch(op, mask):`. |
| Python ACSet/CSV export and structural round trip | Tested | `test_cset_roundtrip.py` compares the CSV fixtures with freshly built ACSet instances. | [ACSet guide](acset/AGENTS.md#entry-points): “Write/read acset tables to/from CSV”. [Test module](tests/test_cset_roundtrip.py): “Load the CSV back into an SBrInstance. […] Rebuild the same TensorProgram from scratch and convert it freshly. […] Compare structural properties between the two instances.” |
| Python terminal display of an affine `Reindex` | Tested | `test_display_category.py` checks the affine label in the rendered text. | [Rendering test](tests/test_display_category.py): `assert '1+y' in display_category(reindex).render()` |
| Live browser diagrams via [tsncd](https://github.com/mit-zardini-lab/tsncd) (end-to-end verification) | Not claimed | The documented `make diagram-check` checks readiness, not rendered output. | [Viewing modes](README_DIAGRAMS.md#what-you-can-view): “Live browser rendering through tsncd (TypeScript frontend) via websocket.” [Readiness check](README_DIAGRAMS.md#makefile-targets): “Check whether websocket server (127.0.0.1:8765) and tsncd frontend (127.0.0.1:3000) are reachable.” |
| Lean binary64 reference evaluator | Tested | `DifferentialTest.lean` compares `evalScheduled`, checked plans, and an independent scan-free oracle on scan fixtures. | [Lean plan guide](leanncd/LeanNCD/Eval/Plan/AGENTS.md#entry-points): “`scanParityCheck` (checked plan vs legacy vs scan-free oracle)” and “The 3,832-case scan-free and 17-case scan corpora are binary64 reference gates.” [Differential test](leanncd/test/Eval/Plan/DifferentialTest.lean): `let refReport ← match evalScheduled sched inputs with`. |
| Lean reference evaluator agreement with Python `TL`/PyTorch execution | Not claimed | The cited differential check compares Lean evaluators, not the Python `TL` path. | [Differential test](leanncd/test/Eval/Plan/DifferentialTest.lean): “compiled checked Plan, legacy `evalScheduled`, and the independent `PropertyOracle.independentRun` unroller must agree on every materialized state, and scratch stays private on all three legs.” |
| Lean checked-plan compiler and graph checker | Tested | `DifferentialTest.lean` compiles scheduled scan fixtures with `prepareEvalPlan`; `EvalPlanTest.lean` checks graph acceptance and a forward-read rejection. | [Compiler fixture](leanncd/test/Eval/Plan/DifferentialTest.lean): `let prepared ← match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with`. [Checker fixtures](leanncd/test/Eval/Plan/EvalPlanTest.lean): `#guard isOk (checkPlan outerPlan)` and `#guard errOf (checkPlan forwardReadPlan) == some (Located.mk [.node 0, .term 0, .factor 0] (.plan (.forwardRead 2)))`. |
| Lean-to-JAX affine plan export and named/positional runners | Specialised; Tested | Affine plan records carry checked storage and input shapes; the named and positional runners assert them at runtime. Runner checks cover curated fixtures and generated cases, not every admitted input. | **Specialised** — [Input signatures](leanncd/jax_emit/README.md#input-signatures): “Every affine plan record carries `"storage"` (`"float32"` or `"float64"`, the dtype every input must have) and `"input_shapes"` (the checked shape of each input, in `input_slots` order), read from the plan's own signature table.” “`run_plan_positional` and `run_named` assert both”. **Tested** — [Runner guide](leanncd/jax_emit/README.md#ordered-affine-reference-and-full-corpus): “`run-evalplan-affine.sh` checks 20 curated fixtures eagerly and under JIT.” [Binary32 fixtures](leanncd/jax_emit/README.md#binary32-orderedreference32-slice-f32-jax): “`EvalPlanAffineSmoke32.lean` and `evalplan_affine_smoke32.py` exercise four routes: the named `PreparedPlan` route (7 fixtures: the 6 spike fixtures plus `termSum64`), the corpus route (all `enumPrograms` cases retagged `.typedTensor .f32`), the standalone-assign route (8 fixtures, including `f32Identity` and the zero-pad `f32Pad`) and the positional-plan route (2 fixtures, `f32ProductChain` and `f32ReductionGraph`).” |
| Lean CSV reader/encoder on its fixtures | Tested | `IoTest.lean` checks CSV-text round trips on concrete instances, and `FixtureTest.lean` reads five CSVs generated by Python and reproduces them byte for byte. The CSV-text round trip is not a theorem; the field encoding assumes no embedded commas or quotes, and that assumption is unchecked. These tests belong to the non-default `CategoricalSpecTests` library, which the full gate builds. | [CSV fixture guards](leanncd/test/Acset/IoTest.lean): `#guard readSBr (wr inst) == .ok inst`, `#guard readSBr (wr emptyInst) == .ok emptyInst`, and `#guard readSBr (wr inst2) == .ok inst2`. [Python-fixture cross-check](leanncd/test/Acset/FixtureTest.lean): “runs Lean's `readSBr` on them, then `writeSBr` the result and asserts each file is reproduced **byte-for-byte**.” [Lake targets](leanncd/lakefile.toml): `CategoricalSpec` is “Deliberately absent from `defaultTargets`; `full-build.sh` builds it.” [Lean ACSet guide](leanncd/LeanNCD/Acset/AGENTS.md#contracts): “No embedded commas/quotes assumed — acset CSV data is comma-split with no quoting […] a documented, **unchecked** assumption, not proved.” [Lean ACSet pitfalls](leanncd/LeanNCD/Acset/AGENTS.md#pitfalls): “The CSV-text round trip `readSBr (writeSBr inst) = .ok inst` is NOT a proven theorem anywhere in the repo”. |
| Lean in-memory ACSet encoder-image round trip (not CSV text) | Proved | `toThreadedComposed_fromThreadedComposed` assumes `tc.WellFormed` and `tc.WellShaped` and states `toThreadedComposed (fromThreadedComposed tc) = tc`. The theorem is in the non-default `CategoricalSpec` library, which the Lake file marks historical. | [Lake targets](leanncd/lakefile.toml): “Historical: nothing in `DSL`, `Eval` or `Semantics` imports it”; “Deliberately absent from `defaultTargets`; `full-build.sh` builds it.” [Theorem statement](leanncd/LeanNCD/Bridge/AcsetCodec.lean): `theorem toThreadedComposed_fromThreadedComposed (tc : ThreadedComposed) (h : tc.WellFormed) (hs : tc.WellShaped) : toThreadedComposed (fromThreadedComposed tc) = tc`. [Bridge scope](leanncd/LeanNCD/Bridge/AGENTS.md#purpose): “a codec round trip, not CSV text or Python interop”. |
| Python ↔ Lean CSV interoperability and native execution agreement through the bridge | Not claimed | The Bridge's in-memory round trip checks neither cross-language CSV nor native execution. | [Bridge guide](leanncd/LeanNCD/Bridge/AGENTS.md#contracts): “Round-trip fidelity here does not imply Python-CSV fidelity (`../Acset/`'s separate, weaker guarantee).” Its [agreement entry](leanncd/LeanNCD/Bridge/AGENTS.md#find-it-fast) says “not CSV text, not Python, not execution”. |

**Tested**: exercised by the named repo tests. **Proved**: stated by the named Lean theorem under its stated hypotheses.<br>
**Specialised**: the runner asserts the checked shapes and dtypes rather than generalising. **Not claimed**: no repo source backs the claim.

### Known limits

- Masked softmax and normalize require materializable `where` predicates. [PyTorch compiler guide](torch_compile/AGENTS.md#contracts)
- `display_category` raises `NotImplementedError` for unrendered variants such as `Scatter`. [Display guide](display/AGENTS.md#pitfalls)
- Reference/plan agreement under a guard holds only while the guard-false cells hold values the reader's annihilator absorbs. [Lean plan guide](leanncd/LeanNCD/Eval/Plan/AGENTS.md#contracts)
- No theorem connects the formal `Semantics/Plan` language to the checked `Eval/Plan` backend. [Semantics plan guide](leanncd/LeanNCD/Semantics/Plan/AGENTS.md#pitfalls)
- JAX CPU ordered-reference comparisons do not cover subnormals or JIT signed-zero behavior. [Lean plan guide](leanncd/LeanNCD/Eval/Plan/AGENTS.md#pitfalls)
- Lean CSV assumes no embedded commas or quotes; it does not quote or unquote fields. [Lean ACSet guide](leanncd/LeanNCD/Acset/AGENTS.md#contracts)

## Diagram Usage Guide

For a practical walkthrough of Makefile commands and HTML visualization workflows, see [README_DIAGRAMS.md](README_DIAGRAMS.md). This includes:

- `make` targets for server/frontend/check/export workflows
- Running `minimum_working_example.py` for live browser rendering via `tsncd`
- Running `minimum_working_example_html.py` for standalone HTML exports
- Troubleshooting common setup issues

```python
import construction_helpers as ch # Needed for algebraic manipulation
import data_structure.Category as cat
import data_structure.Operators as ops


qk_matmul = ops.Einops.template('q h d, x h d -> h q d')
softmax = ops.SoftMax.template()
mask = ops.WeightedTriangularLower()
sv_matmul = ops.Einops.template('h q x, x h d -> q h d')
attention_core = qk_matmul @ softmax @ mask @ sv_matmul
```
 ![The Pythonic algebraic expression above generates an aligned attention algorithm.](_guide/figures/alignment.png)

## Description

This is a package for formally expressing deep learning models based on [Neural Circuit Diagrams](https://openreview.net/forum?id=RyZB4qXEgt), [FlashAttention on a Napkin](https://openreview.net/forum?id=pF2ukh7HxA), [Spherical Attention](https://arxiv.org/abs/2505.09326) and a [GPU Mode presentation](https://www.youtube.com/watch?v=hAoY2bpRIKg). The main goal of this package is to provide a simple and intuitive way to define and visualize deep learning models, while also allowing for formal reasoning about their properties. In `data_structure`, you will find a high-level implementation of the structural aspects of deep learning models.

The other folders provide utilities. These are;

 - `construction_helpers`: Allows models to be defined via operator overloading, `@` (for sequential composition), `*` (for parallel "products") and `>>` (for batch lifting). When using `@`, axes are automatically aligned.
 - `data_transfer` and `websocket_transfer`: These packages provide JSON encoding and communication over WebSockets, integrating with the [`tsncd`](https://github.com/mit-zardini-lab/tsncd) package for displaying diagrams.
 - `torch_compile`: This package allows algebraic descriptions to be converted into PyTorch modules.
 - `display`: This package allows for textual display of algebraic expressions.
 - `graphs`: This package implements the mathematical process of [converting morphisms in a symmetric monoidal category into hypergraphs](https://arxiv.org/pdf/2305.08768), which opens up flexible algebraic manipulation in the future.

These utilities build on the core data structure. They feed into a "web" of tools that allow for algebraic manipulation, diagrammatic visualization, and execution of deep learning models. For instance, we can compose from algebraic constructs to the Python data structure, to PyTorch or diagrammatic visualizations. Given the underlying mathematical structure of the data structure, we can imitate mathematical transforms such as product categories to hypergraphs.

*The modularized tools in this package generate a "web" of features which integrate into each other.*
![alt text](_guide/figures/the_web_tsncd.png)

 ## The Structure
 We implement mathematical expressions with `Term`s. We keep everything in a high-level structure, and leave evaluation to specific tools such as the Torch compiler or TypeScript diagramming. Deep learning models and their components are morphisms in the `BroadcastedCategory`. (Product) Categories are compositional structures that allow for components called **morphisms** to be sequentially **composed** and placed into parallel **products**, forming new morphisms. Composition is anchored by **objects**. We also have a special morphism to **rearrange** objects in a product.
 
 The structure of a deep learning model consists of these constructed terms ultimately referencing seed morphisms. In the case of the `BroadcastedCategory`, representing deep learning models, the seed morphisms are single, broadcasted operations called `Broadcasted`, and the objects are `Array`s.

 The broadcasting semantics of this package are defined through `Weave`s and the `StrideCategory`. Weaves indicate which axes are tiled or form part of the "target" operation. The output along indexes of tiled axes are defined relative to indexes along the inputs by passing through a morphism of the `StrideCategory`, which corresponds to an affine transform. This relationship may be direct, for example, the `i, j` output index may correspond to the `i, j` input index, or they may take a stride manipulation. These are always affine. This allows more complex patterns to be enforced. The `i, j` output index may correspond to the `j, i` input index, enforcing a transpose. The `i` output index may correspond to the `i, i` input index, giving a diagonalization. Or, the `x, k` output index may correspond to the `x + k` input index, giving a convolution.
 
  *Here, the p0, p1 indexes of the output correspond to the reindexed locations along the input.*
 ![The p0, p1 indexes of the output correspond to the reindexed locations along the input.]( _guide/figures/broadcast_weave.png)

# Setup
 - ***This package requires Python 3.14.***

 - For diagrammatic visualization, the [`tsncd`](https://github.com/mit-zardini-lab/tsncd) package is required. We run `python run_server.py` (requires `pip install websockets`) in an independent terminal. When the server is running, the browser connects on refresh. As in `Transformer.ipynb`, we connect from Python, updating the data in the server.

 - The `minimum_working_example.py` both hosts a server and has command line inputs for various components which are sent to the server for visaulization.

 - For compiling deep learning models, [PyTorch](https://pytorch.org/) and [Einops](https://einops.rocks/) (`pip install einops`) are required.