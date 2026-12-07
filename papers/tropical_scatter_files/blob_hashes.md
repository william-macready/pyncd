# Blob hashes (git rev-parse <rev>:<path>), base 0d95710c and after each task
Generated mechanically from the prototype commits; the per-task patches in `patches/` produce exactly these blobs.

## task1: Lean gate: checkJaxScatterSupport takes a JaxRenderProfile; render path passes .booleanReach

| File | before | after |
|---|---|---|
| `leanncd/LeanNCD/Eval/Plan/Executable.lean` | `245cec8157ba` | `fd1830477e41` |
| `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` | `cf2b9622db11` | `91d6d0623720` |
| `leanncd/test/Eval/Plan/ExecutableTest.lean` | `13662a1fa91a` | `596f30011429` |

## task2: Runtime and fixtures: tropical and Boolean-source scatter from one TropicalDir loop

| File | before | after |
|---|---|---|
| `leanncd/experiments/jax_bridge/EvalPlanScatterSmoke.lean` | `3934eb727ca3` | `33f6ea79e245` |
| `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py` | `17a310d752b3` | `5d2a3f70d473` |
| `leanncd/experiments/jax_bridge/evalplan_scatter_smoke.py` | `059d1b670e7a` | `fb825ff16c12` |
| `leanncd/experiments/jax_bridge/run-evalplan-scatter.sh` | `354367d8667d` | `18114063ca40` |

## task3: Mutation manifests, driver direction assertion, rewrites for the profile-aware gate

| File | before | after |
|---|---|---|
| `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` | `91d6d0623720` | `c9e5a09ed9e1` |
| `leanncd/experiments/jax_bridge/evalplan_scatter_smoke.py` | `fb825ff16c12` | `9cb1f741270d` |
| `papers/f32_jax_mutations_post.json` | `26c063b32e67` | `4eef93b058e6` |
| `papers/min_plus_jax_mutations_post.json` | `9d911355425b` | `ff4661d2d81b` |
| `papers/semantics/jax_boolean_reach_mutations_post.json` | `6ff56d6f516b` | `5a03e76b4cb3` |
| `papers/semantics/jax_scan_mutations_post.json` | `f8d21ac34e32` | `106666321832` |
| `papers/semantics/jax_scatter_mutations_post.json` | `31cce1d36b47` | `b8bf76008f61` |
| `papers/semantics/jax_scatter_mutations_python.json` | `81212be3b131` | `3beedc78dc2b` |
| `papers/tropical_scatter_mutations.json` | `(absent)` | `b59f26f33494` |
| `papers/tropical_scatter_mutations_python.json` | `(absent)` | `55ba8c47add7` |

## task4: Documentation sweep and slice record

| File | before | after |
|---|---|---|
| `leanncd/AGENTS.md` | `3d191bf24ee6` | `d35e4aad2ce8` |
| `leanncd/LeanNCD/Eval/Plan/AGENTS.md` | `ae9af855141a` | `d3f53cd47239` |
| `leanncd/docs/test_portfolio.md` | `1e39912ae2c2` | `8a8e6adfb8ef` |
| `leanncd/experiments/jax_bridge/README.md` | `9aaf42f00fbd` | `801e27778183` |
| `papers/backend_missing_functionality.md` | `dab9aec02bb9` | `ed89fc320de2` |
| `papers/min_plus_jax_record.md` | `a5701cf8eb65` | `ca36ff300dee` |
| `papers/semantics/jax_scatter_record.md` | `e7013f552c94` | `76401f20fd5c` |
| `papers/tropical_scatter_record.md` | `(absent)` | `4673314295bd` |
