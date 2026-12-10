# Design: scatter into scan scratch (U-Net inside a scan)

Status: LANDED 2026-12-08 (approach A; B and C parked), base local main 157f4cb7. Process path: Full (new capability on the scan checker/compile/reference/JAX surface). Outcome and parked list: section 35 of `jax_scan_record.md`.
Evidence is scratch probes only (Lean `prepareEvalPlan` + `affineReferenceRender` + Dense run); JAX was not run and no value was compared with a model. "Observed" below means that Lean-side result.

## 1. Intent and why

The owner is developing U-Nets in tensor logic and wants a U-Net as the body of a scan (a denoiser: the state is the image, one step is one full U-Net pass, e.g. `Z[o,c,t+1] := Z[o,c,t] + Y3[o,c]`). Feed-forward 1-D and 2-D U-Nets already run on Lean and JAX (record sections 33, 34). The owner's wider question was whether tensor logic needs a new capability to make real U-Nets expressible; the answer from the probes is no new surface syntax, one missing admission: the upsample and flatten steps are scatters, and a scan step may not contain a scatter into step-local scratch.

## 2. Evidence (observed, Lean side only)

Inside a 3-step scan, state `Z(o,c,t)`, stencil convs, pools and a residual state write:

| Body | Result |
|---|---|
| stencil conv + relu + skip | accepted |
| max/mean pool of a step-local intermediate that FEEDS the state | accepted |
| nearest-neighbour upsample, two scatters into scratch `Up` | `ScanCompileError.scatterScratchNotAdmitted` |
| single-writer scatter into scratch `Up[2*p,d] := Q[p,d]` | `scatterScratchNotAdmitted` (blanket refusal in `Compile.lean`, not a soundness rule) |
| transposed-conv upsample `Up[2*p+k,d] := Wt[d,k,f]·E2[p,f]` | `CapabilityError.multiAxisScatterLhs` (scan-local multi-axis rows are refused by `checkScatterAffineExpr`, `multiAxisAdmitted := false`) |
| full ResBlock: GroupNorm chain, SiLU as `x·sigmoid(x)`, conv, `sin` of a `Tt[t,m]` table row, residual | accepted |
| flatten `Fl[3*a+b,d] := M[a,b,d,t]` + attention + unflatten read `Ao[3*a+b,k]` | flatten refused (`multiAxisScatterLhs`) |

At top level, all of these pass: single-writer nn upsample `Up[2*p+k,d] := Q[p,d]` (k only on the left-hand side), the 2-D form `Up[2*p+a,2*r+b,d] := Ones[a,b]·Q[p,r,d]`, GroupNorm, SiLU, `sin` embedding, flatten-attend-unflatten.

Correction of record section 33: two of its four "Lean-side admissions" were probe artifacts. `readsPerStepIntermediate` fired because that probe's pool did not feed the state; `duplicateStateResult` fires only when two scatters write the STATE name. The real blockers are both "scatter into step-local scratch": any scatter (single-axis) and multi-axis rows. Scratch has a second rule, `duplicateScratchProducer` (one producer per scratch), which also blocks the two-scatter nn-upsample spelling.

Merging (upsample, flatten) is a scatter; splitting (pool, unflatten) is a read and already works.

## 3. Goals, non-goals, anti-goals

Goals
- A scan step may contain a SINGLE-WRITER scatter into step-local scratch, with single-axis and multi-axis (`2*p+k`) placement rows, in both binary64 and binary32.
- A 1-D U-Net in a scan, both skip variants (`unet1d_add`-style transposed-conv upsample with sum skip; a `unet1d_cat`-style nearest-neighbour upsample with a concatenation skip written as split weights, see section 5), runs on the Lean reference, the checked Dense path and JAX (eager and jit), differential-tested against the numpy loop model.
- The reference evaluator (`Eval/Scan.lean`) and the checked plan agree on the new admission (reference-alignment rule: the reference rejects what the checked plan rejects). Today the reference also refuses it (`invalidScanNode .onlyAssignInSlice`), so both sides change.

Non-goals (parked, own slices)
- Scatter into the STATE with collisions or partial writes ("B": new `WriteRowKind`, multi-coefficient state rows, `commitWrite` combine and copy-on-untouched; the F3-b record sizes it at about 8 mutants). Not needed by any U-Net probed. State writes stay on `classifyWriteRow` unchanged. (Update 2026-12-09: a MULTI-AXIS state row, `Z[2*p + k, c, t +1]`, is now accepted by rewriting it to scratch scatter plus commit, `desugarStateScatter`, record section 37; native state rows with collisions or several writers are still open.)
- Multi-writer scratch (several scatters into one scratch), and any change to `duplicateScratchProducer`.
- Division/modulo in index expressions (declined 2026-11-09; U-Net does not need it).
- Gradients through the scan scatter, a 2-D U-Net in a scan, non-U-Net variants (parked unless cheap, see section 5).

Anti-goals
- A scratch-only scatter executor. The new in-block step must reuse the top-level placement and ⊕-fold code (`ScatterPlan` in `Kernel.lean`, the checker's extent/range formulas, the existing JAX scatter emission) so that a later "B" changes only the state commit. A design that bakes in a zero base or a single writer in the SHARED code, rather than in checker rules, fails this goal.
- Weakening any existing scan refusal (state-row multi-axis, `duplicateStateResult`, `scanWriteRowNotAdmitted`).

## 4. Approaches considered

- A (chosen by the owner): single-writer collision-free-by-checker-or-⊕ scatter into scratch; about 3 dispatches by the earlier estimate (re-estimate after the prototype).
- B: A plus scatter into the state with collisions; about 2-3 times A; no probed U-Net needs it. Parked.
- C: floor-div/mod reads. Avoids scatter entirely but reopens the closed affine `IdxExpr`. Parked.
Why A: the U-Net decoder writes the state with an ordinary dense row; every scatter feeds scratch.

Reuse reasoning (read from code, not prototyped): scratch scatter needs a new in-block step because later steps in the same iteration read the scratch (`BlockStep` has `assign | pointwise | axiswise`, no `.scatter`); state writes are a separate end-of-step commit (`StateWriteMap` + `commitWrite`, overwrite via `set!`). They share placement arithmetic, extent/range checks, the ⊕ fold and JAX scatter emission, which already exist for top-level scatter.

## 5. Decisions

Owner decided: do A, park B, park C; the shared-code constraint above (as the owner's follow-up question and my recommendation, confirmed by "go with A").

My calls (marked for correction):
- Collision semantics inside scratch = the top-level rule (⊕ in the destination sort over a fresh identity-filled scratch each step, out-of-range write is an error). Alternative: require injective rows. Reason: no new semantics to define, and it is what the shared code already does.
- Scratch is rebuilt from the identity every step; nothing carries across steps.
- Fixtures: 1-D `unet1d_add_scan` and `unet1d_cat_scan` in both precisions first. A 2-D scan pair is optional and only if it costs about one extra fixture pair (same machinery: two multi-axis slots).
- The checked path and the reference are both changed; the JAX runtime emits the step.
- Process: prototype dispatch on real module split, then a write-up dispatch (slice-plan section 6), worktree per Rule 13.
- Acceptance rule: the checker does NOT prove injectivity. It enforces what top-level scatter enforces: one producer per scratch (`duplicateScratchProducer` stays), the destination extent derived from the placement rows (the corner formula `scatterDestExtent` uses at top level) or taken from a declaration, and an out-of-range image is a PREPARE-time shape error (top-level `ShapeError.scatterImageOutOfRange` precedent), identical in the reference and the checked plan. Cells no write covers hold the identity. Because collisions are legal, the plan MUST include one small non-U-Net fixture with a real collision (e.g. overlapping stride-1 `Up[p+j,d] := W[d,j,f]·E[p,f]` in a scan) so the ⊕ rule and the mutation "wrong collision rule" are actually pinned; none of the U-Net fixtures collides.
- Sort: a scratch scatter's ⊕ comes from the statement's `agg` annotation exactly as at top level (`AggOp.algebra`; plain contraction = real sum). Only the real (sum) sort is admitted in scratch; a tropical or predicate scratch scatter is refused with a typed error (parked, nothing probed needs it). **Superseded by slice 1b (2026-12-10, record section 38): every sort is admitted and the typed error `scatterScratchNotAdmitted` is gone.**
- The concatenation variant in a scan uses SPLIT WEIGHTS (concat-then-conv == a sum of two convs, probe-verified at top level), not the two-scatter `Cat` of the feed-forward fixture: two scatters into one `Cat` is multi-writer scratch, a non-goal. The nearest-neighbour upsample is written as the single-writer `Up[2*p+k,d] := Ones[k]·Q[p,d]` (a multi-axis row, so it is the same admission as the transposed conv), not as two `Up[2*p]`/`Up[2*p+1]` scatters. The numpy oracle model is unchanged; only the program text differs from the feed-forward fixtures.
- Stop condition: the prototype dispatch ends with an explicit go/no-go report. If it needs a refactor of the top-level scatter code beyond a behaviour-preserving extraction, or exceeds Rule 6 (about 60 turns, 250k context), it stops and reports instead of continuing; the "about 3 dispatches" figure is an estimate, not a gate.
- Shared-code requirement: the plan's first task audits whether `ScatterPlan` placement and the ⊕ fold are callable unchanged from a block step. If not, the first implementation task is a behaviour-preserving extraction, gated by the existing top-level scatter mutation manifests and a green full build before any scan work starts.

## 6. Left to the builder

- Where the in-block step lives (a new `BlockStep` case carrying a `ScatterPlan`, versus another representation), provided the shared-code constraint holds; how `checkPlanBlock`, the Dense runner, `Adapter32`, the codegen and the Python runtime scan-body interpreter handle it.
- How the checker proves/enforces in-range placement for scratch given the scan step extents.
- The exact fixture programs, tolerances (binary32 `MODEL_TOL`; the 2-D precedent needed 1e-5 per fixture) and the mutation set (at least: write phase `Up[2*k+p]`, dropped skip, wrong collision rule, scratch not re-zeroed per step, scratch leaking across steps).
- Value-checking the Lean-side probe results above against a numpy model (not yet done), and checking the nn single-writer form with `k` only on the left-hand side on JAX.
- AGENTS.md updates under `leanncd/LeanNCD/Eval/` and a correction note for record section 33 (new section 35).
