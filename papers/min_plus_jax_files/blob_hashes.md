# Post-apply blob hashes (v2)

After applying `taskN.patch` (and all earlier patches) in order onto base `598e92f8`, each path below must hash to the value shown (`git hash-object <path>`).

NOTE: these hashes are for base `598e92f8` (main after the tooling merge). The post-apply blobs of Task 6's `leanncd/AGENTS.md` and `leanncd/experiments/jax_bridge/README.md` differ from the authoring values because the tooling merge edited both files; every other blob is unchanged (verified by applying all six patches to a detached worktree at `598e92f8`).

## Task 1 (T1 refactor: TropicalDir descriptor (max-plus only), behaviour-preserving, legacy manifest re-anchors)

Tree after this task: `1afb566cebaafaa7a9cd65e596f32ffa7053f0bc`

| path | status | blob |
|---|---|---|
| `leanncd/LeanNCD/Eval/Plan/Executable.lean` | M | `8ca61db619c3e73c758e98bf0f06e4f389e8c65f` |
| `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` | M | `c368f6ae384c003d47fa193da0b522347ae7ecc7` |
| `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py` | M | `a1d5b2fad933616011799b392dee80abc3eb8fa9` |
| `papers/f32_jax_mutations_post.json` | M | `aed0f1b6c6c5cecefd4438026126cc281f5a2c6c` |
| `papers/semantics/jax_boolean_reach_mutations_post.json` | M | `2416ddca608e7c112b54d1e20bd167893de03b5b` |
| `papers/semantics/jax_maxplus_mutations_post.json` | M | `e8fd00ece6c38ba02d06bd6b09290a422ec61825` |
| `papers/semantics/jax_maxplus_mutations_python.json` | M | `c6e5ca094bd63ecedb73b990b7225477ad38698a` |
| `papers/semantics/jax_scan_mutations_post.json` | M | `8d30b9c57514292b05d6241ee16f6b7537574406` |

## Task 2 (T2 min-plus, Lean side)

Tree after this task: `51782583f97df2a0f8ba5110b0cc800636ba231b`

| path | status | blob |
|---|---|---|
| `leanncd/LeanNCD/Eval/Plan/Executable.lean` | M | `7f60d869850271cee8cf7046997224c05c5651fe` |
| `leanncd/experiments/jax_bridge/EvalPlanCodegen.lean` | M | `4dd43986b8d58f0490ff01c7148de27f1429607f` |
| `leanncd/experiments/jax_bridge/EvalPlanMaxPlusSmoke.lean` | M | `3be8c26e38da46e30cf0f845e952c142c867637c` |
| `leanncd/experiments/jax_bridge/ScanEmptyBaseTest.lean` | M | `ea067d4800f8f6c81a9d012150db597250084964` |
| `leanncd/experiments/jax_bridge/ScanIversonRefusalTest.lean` | M | `b65a3bf35cddf7bc464078305914ad7313fa77c4` |
| `leanncd/test/Eval/Plan/ExecutableTest.lean` | M | `13662a1fa91a2ca9bd3fd8139d1c274845818d2e` |

## Task 3 (T3 min-plus, Python runtime and runner)

Tree after this task: `262a365504f0f441e7ce196349a5ef89ca147e23`

| path | status | blob |
|---|---|---|
| `leanncd/experiments/jax_bridge/evalplan_affine_runtime.py` | M | `8da242efc5558049d1698519712c18688f284bcb` |
| `leanncd/experiments/jax_bridge/evalplan_maxplus_smoke.py` | M | `5ab6f73b9c3d194cdd9730da479d74a11de61a4a` |

## Task 4 (T4 fixtures dp_min_*)

Tree after this task: `8325bc944f8165d851bd95b14c3fa873519d0fe4`

| path | status | blob |
|---|---|---|
| `leanncd/experiments/jax_bridge/EvalPlanNonlinSmoke.lean` | M | `908c0788b9d6727ab8657a3d504cdd741d246813` |
| `leanncd/experiments/jax_bridge/evalplan_nonlin_ivlift_fast.py` | M | `9d18b94ec1abba4323eba5582cf468ce82e47d2f` |
| `leanncd/experiments/jax_bridge/evalplan_nonlin_smoke.py` | M | `fa72653e0b1dd76cda5d110ef11876ae52971eb3` |

## Task 5 (T5 manifests (legacy repairs J15/JS-L-e4, new Lean and Python manifests))

Tree after this task: `a309750962ace280417e176a16bc88106342c34a`

| path | status | blob |
|---|---|---|
| `papers/f32_jax_mutations_post.json` | M | `26c063b32e6793853aad9fd1e6b398845882612d` |
| `papers/min_plus_jax_mutations_post.json` | A | `4554eaa3071a46ac942a975f6cfeefd302370073` |
| `papers/min_plus_jax_mutations_python.json` | A | `44300b8b12208bbe4eaae0c3edefd386ba096ebb` |
| `papers/semantics/jax_scan_mutations_post.json` | M | `f8d21ac34e32925aa309378a7f9933c65dafe701` |
| `papers/semantics/jax_boolean_reach_mutations_post.json` | M | `6ff56d6f516b80b5b00b7451b345a705bdea40ce` |

## Task 6 (T6 docs and record)

Tree after this task: `5877a40388671abbab65cf7ca1bc04757a4b8297`

| path | status | blob |
|---|---|---|
| `leanncd/AGENTS.md` | M | `4ad03bacc4e60b6ba4e952c494bcc88f3dc06fba` |
| `leanncd/LeanNCD/Eval/Plan/AGENTS.md` | M | `89ac64431fcb8e85257c70462925a9271e669e05` |
| `leanncd/docs/test_portfolio.md` | M | `de23ebbb377c146012a7c3a29c1f8c166da2376e` |
| `leanncd/experiments/jax_bridge/README.md` | M | `d300851363d70c9ee0cb625dfe867129c77395c8` |
| `papers/min_plus_jax_record.md` | A | `e3453d11387c71a05bfdf21069d4d225433cd954` |

