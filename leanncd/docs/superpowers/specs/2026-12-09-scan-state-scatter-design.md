# Scatter into a scan state, slice 1: multi-axis rows (design)

Date: 2026-12-09. Status: proposed, awaiting approval. Size: small change (Direct path, see Process).

## Intent

A scan recurrence statement may write its state through an affine slot that names more than one source
axis, for example `Z[2*p + k, c, t +1] := Wt[c, k, f] · E2[p, f]` (a transposed convolution or a
nearest-neighbour upsample written straight into the carried state). Today the checked path refuses it
(`CapabilityError.multiAxisScatterLhs`, `classifyWriteRow` has no kind for a multi-coefficient row).

This is slice 1 of three. The owner wants all of: (1) multi-axis rows into the state, (2) several
writers to one state name, (3) colliding placements inside one step. Cross-step collisions (a step
writing a cell it reads, loop-order dependence) are out of scope for all three and stay refused. Each slice
is planned only after the previous one lands. Slices 2 and 3 must reuse what slice 1 builds, which is the
main design constraint here.

## Why the rewrite and not a native state path

Step-local scratch already places a scatter by the top-level `ScatterPlan` worker: multi-axis rows,
repeated axes and ⊕-folded collisions are all admitted there, on the reference evaluator, the checked
plan and JAX, with fixtures (`unet1d_*_scan`, `unet2d_*_scan`, `scan_scratch_collide`, `_diag`,
`_stride`). The same effect is already writable by hand as two statements:

```
Tmp[2*p + k, c]  := Wt[c, k, f] · E2[p, f]      # scratch scatter (admitted today)
Z[o, c, t +1]    := Tmp[o, c]                   # plain state write (admitted today)
```

So the feature is a surface rewrite onto forms every backend already accepts. No change to
`Eval/Scan.lean`, `Eval/Plan/*`, the JAX emitter, or the oracles.

## Approaches considered

- **A (chosen). Pipeline rewrite** to scratch scatter plus plain commit. Maximal reuse, no backend
  change, and slices 2 and 3 inherit scratch's collision folding. Costs one scratch buffer per step and
  inherits scratch's limits (one producer per scratch; real-sum only until slice 1b, which widened scratch to every sort).
- **B. Native state rows** (F3-b stage 2): a new `WriteRowKind`, a `commitWrite` fold, JAX scatter-add in the
  carry. About 2-3x the cost, duplicates the scratch worker, and slices 2 and 3 would repeat it.
- **C. Hybrid:** `commitWrite` and the JAX carry call the scratch worker. Touches all three backends for
  little saving over B.

## The rewrite

A new phase `desugarStateScatter : ResolvedProgram → FreshM ResolvedProgram` (name is the builder's call),
placed in `TLProgram.compile` and `TLProgram.compileToScheduled` (`DSL/Compile.lean`) after
`checkScatterNonlin` and before `lowerArith`.

Why there: every original-statement validation (`checkReadRanks`, `checkDtypes`, `checkScatterNonlin`)
has already run on the statement the user wrote, so its diagnostics keep the user's names; and
`lowerArith` then classifies the new scratch statement as a scatter by the same rule it applies to a
hand-written one.

**Trigger.** An `.assign` whose destination is a state (its LHS carries an `.iterNext` slot, as left by
`reclassifyIterSlots`) with at least one `.affine` slot that `scatterAffineClass` (`DSL/Ast.lean`) calls
`.multiAxis`. Reuse `scatterAffineClass`; do not re-derive the predicate.

**Scan membership guard (added after review).** `finalizeScans` keeps a non-iteration statement in the
recurrence only if it transitively reads a scan state. A scratch whose right-hand side reads none (only
externals, e.g. `Z[2*p + k, t +1] := U[p, t]`) would be hoisted out and `t` contracted, a silent wrong
value. SUPERSEDED (record section 40): such a scratch is now MARKED scan-dependent (`scanSeeds`, seeded into
`scanDependence` by `finalizeScans`) instead of the rewrite being refused, so externally driven state scatters
are accepted. The marker is explicit because "an external read indexed by the iteration axis is dependent" is
unsafe in general (a legitimate loop-invariant `Tot[j] := X[j, t]`).

**Rewrite.** For `S[s₁ … sₙ, iterNext] := rhs`:
1. a fresh scratch `Tmp` declared as the state's declaration with the iteration dimension(s) removed
   (same axes, same element type);
2. `Tmp[s without the iterNext slot] := rhs` (the original right-hand side, unchanged);
3. `S[free axes of the state's own declaration, iterNext] := Tmp[the same free axes]`.

The scratch's dimensions are the state's own declared axes, so a mismatch between what the scatter covers
and the state's extent is refused by the existing extent agreement, exactly as for the hand-written pair.

**Left alone (existing path unchanged, so no existing fixture or mutation manifest moves).**
- State rows the native path already admits (constant, strided single-axis, free). Only `.multiAxis`
  triggers the rewrite. Unifying them onto the rewrite is parked.
- (Slice 1 only; widened by slice 1b, see the last bullet of the non-goals.) A state that is not plain
  real-sum was left as written. Now only a `linear` state, or a state with another NON-NEUTRAL writer whose `agg`
  differs from the trigger's (a sum base under a max recurrence keeps its `scanStateAlgebraMismatch`), is.
- Base statements (`.iterAt`), `recurMorphism`, and anything with a non-identity nonlinearity (already
  refused earlier by `checkScatterNonlin`).

## Goals

- `Z[2*p + k, c, t +1] := …` compiles and runs on the Lean reference, the checked plan, and JAX (f64 and f32),
  bit-for-bit equal to the hand-written two-statement form and matching an independent numpy model.
- The rewrite is a single reusable function. Slice 2 (several writers) LANDED 2026-12-11 (record section 39):
  the function now rewrites the group of recurrence writers of one state (one scratch per writer that is not a
  commit term, ONE commit after the last writer, in the state's own sort), slice 1 being a group of one. Slice 3
  (LANDED 2026-12-11, record section 40) widened the trigger (`Stmt.needsStateScratch`) by the repeated-axis state row. The group trigger
  (LANDED 2026-12-13, record section 41) added a second, group-level condition: a state with at least two recurrence writers, one not a commit
  term (a shifted/strided single-axis row or a nonlinear writer), is rewritten too (the CTC shape); record section 43 (2026-12-13) dropped the
  "one not a commit term" condition, so any two recurrence writers trigger it (identity-row-only groups merge into one commit); record section 45
  (2026-12-14) narrowed it: a group with a source-free affine row (`Z[0 * j, t +1]`, not the constant `[=n]`) is left as written, so the reference and the plans keep
  refusing it consistently (`duplicateStateResult`). None re-implements placement.

## Non-goals and anti-goals

- No change to `Eval/Scan.lean`, `Eval/Plan/*`, JAX emission, or `classifyWriteRow` / `WriteRowKind`.
- Not slices 2 or 3, scratch refusal wording, or gradients through the scan.
- (Slice 1 only.) Tropical/Boolean state scatter was left to slice 1b, which LANDED 2026-12-10 (record section 38):
  scan scratch scatter is admitted in every sort (`scatterScratchNotAdmitted` deleted), the scratch is allocated
  at its DECLARED extent (`checkScatter` admits a destination at least as wide as the image), and the rewrite's
  sort guard became "every non-neutral writer carries the trigger's `agg`". Agreed order from here: slice 2, then 3.
- Anti-goal: a rewrite that silently changes the meaning of a program accepted today. The trigger is
  narrow for that reason, and a fixture pins that an already-admitted strided state write is unchanged.

## Constraints

- Axis identity is by `UID`, never by name (Global Invariant): scratch axes are the state declaration's own
  `AxisSpec`s, not re-created by name.
- The scratch name must not collide with a user name (collision is a compile error or is avoided), and
  must be a valid identifier in the generated Lean and Python.
- Both pipeline compositions in `DSL/Compile.lean` change together. The three test files that re-compose the
  phases by hand (`StructuralTest`, `MaskPropagationTest`, `RouteWeaveTest`) were left unchanged: none of their
  programs triggers the rewrite, so they equal production.

## What is left to the builder (measure, then decide)

- Scratch naming scheme and whether `FreshM` or a suffix loop makes it collision-free.
- Whether the diagnostic of a rejected rewritten statement can name the user's statement (cheap) or
  names the scratch (acceptable, say so in the record).
- Does `finalizeScans` place a scratch whose right-hand side reads no state inside the scan or hoist it?
  Either is value-equivalent; confirm with a fixture.
- Whether the source-differential and direct-evaluator entries (`SourceDifferential*`) route through
  `compileToScheduled` or compose phases themselves.

## Process and verification

Direct path (`slice-plan` section 0): a localized pipeline change onto already-admitted forms, no new
backend surface, and the JAX/Lean/numpy differential already sees it. No plan document. One test-first
implementer; the full build is run by the controller before merge.

Fixtures (clone the donor, change one field):
1. `unet1d_add_scan` with the two-statement upsample collapsed into `Z[2*p + k, …, t +1] := …`
   (donor: `unetAddScanProg`), f64 and f32, equal to the existing fixture's values.
2. `unet2d_add_scan` with a 2-D transposed-conv write straight into the state.
3. Accept-neighbour: a single-axis strided state write (donor: an existing strided scan fixture) is
   byte-identical before and after.
4. Refusals unchanged: a tropical/Boolean state with a multi-axis row still gives `multiAxisScatterLhs`;
   an extent mismatch is still refused.

Hand mutants (reported in the commit body): trigger accepts non-`.multiAxis` rows; scratch drops a free
axis; commit uses the wrong axis order; iteration slot kept on the scratch statement; rewrite applied to a
non-real-sum state. Docs: a value-grep sweep for the `multiAxisScatterLhs` / "state rows still refuse"
claims (`Eval/Scan.lean` and `Eval/Plan/Compile.lean` docstrings, `scan_scratch_scatter_design.md`,
`jax_scan_record.md`), plus a record section.
