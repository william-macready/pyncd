# a0 report: fepprobes (P-2, P-5)

> Provenance: reviewer-agent report, A0 of `../refactor_program.md`, run at main `2c890f1f`+. Probe sources are kept as `probes/*.lean.txt` in this directory; to re-run, copy one to `leanncd/probes/<name>.lean` and use `bash scripts/lean-file.sh $PWD probes/<name>.lean`. Paths below that say `probes/<file>.lean` refer to those copies.

| probe | outcome | evidence |
|---|---|---|
| P-2 [01 F1] AxisKind never consulted | CONFIRMED | `axis m : ℕ` + `S[i, m.] := softmax(X[i, m])` compiles through compileToScheduled and prepareEvalPlan; the same program with `axis m : ℝ = 3` or with no axis decl gives byte-identical plan text (1943 chars, `==` true). Only the decl's own stored `AxisSpec.kind` differs. |
| P-5 [02 F7] idxDensify vs normalizeCoeffs may disagree | FALSIFIED for values (coeffs, bias, source-free, multiAxis); one benign ordering difference found | 18124-expression grid, 0 disagreements on net coefficient per uid, bias, source-free classification, and multiAxis classification. The two LISTS differ in order in 6160 cases (first-seen vs sorted by UID). |

## P-2 details
Fixture: /Users/williammacready/code/python/pyncd/.claude/worktrees/refactor-a0-probes/leanncd/probes/p2_axiskind.lean
Run: `bash scripts/lean-file.sh $PWD probes/p2_axiskind.lean`
```
nat : ok [plan text length 1943, ...]      (axis m : ℕ = 3)
real: ok [plan text length 1943, ...]      (axis m : ℝ = 3)
none: ok [plan text length 1943, ...]      (no axis decls at all)
plan text nat==real: true; nat==none: true
realIter: compileToScheduled REFUSED scanAxisNotIter "l"   (axis l : ℝ + G[l + 1]; refused for lacking an `iter` decl, not for its kind)
scheduled decls equal: false   -- only because the `.axis` decl records kind nat vs real
```
Use-site occurrences in the scheduled decls are `kind := .real` in BOTH variants (X(i, m) and S(i, m) tensor decls show `AxisKind.real` even for the ℕ-declared m). So the declared kind never reaches the use site that the check reads.

Readers of `.kind` on AxisSpec (grep over LeanNCD/, experiments/, test/ for `\.kind`, `AxisKind`, `axisKind`):
- LeanNCD/DSL/Pipeline/Structural.lean:968 (`isNat a.kind` on iterAt/iterNext LHS slots) and :970 (`isReal a.kind` on freeNorm). These are the ONLY semantic readers. Inputs: iterAt axis is `scanAxis ""` = .nat (Elab.lean:115), iterNext is forced `.nat` by `reclassifyLHSSlot` (Structural.lean:807), freeNorm is `idxAxis` = .real (Elab.lean:285,110). So neither error can fire from surface syntax.
- Proofs only (kind preserved by mapUID): LeanNCD/DSL/Traverse.lean:12, LeanNCD/Semantics/Source/RawCorrespondence.lean:7 and :519.
- Type-level only: `Semantics/Source/Adapter.lean:44` constructor `axisKind (uid) (actual : AxisKind)`: no producer and no consumer anywhere (grep `axisKind` hits only its declaration).
- Writers/constructors: Elab.lean:54,73,75,80,110,115; Check.lean:407 and Compile.lean:638-639 (synthetic `.nat` axes).
- Derived `DecidableEq` on AxisSpec means kind participates in `==` on AxisSpec/Decl values (not a semantic read, but equality-affecting; e.g. the `decls equal: false` above).
- Tests: only hand-built wrong-kinded specs exercise the two errors (test/DSL/Pipeline/StructuralTest.lean:876,897; test/Eval/Plan/CompileTest.lean:2488-2609). test/Semantics/SourceAdmissionAcceptanceTest.lean:55-58 pins that admission accepts copy snapshots with kind .real AND .nat.
Verdict: AxisKind is effectively dead for surface programs: the two checks are unreachable from `tl!`/`tlprog!` (the review's word "placeholder check" is accurate), and changing the declared kind changes neither accept/refuse nor the plan. It is not literally unreferenced (the checks exist, and hand-built ScheduledPrograms can trip them), so "dead for surface source, live only for hand-built schedules."

## P-5 details
Locations: `idxDensify` at LeanNCD/DSL/Ast.lean:69 (users: Ast.lean:83 scatterAffineClass, Ast.lean:514 outExtent, Lowering.lean:256 idxToRow, StateScatter.lean:91 placementUids). `SizeSolve.normalizeCoeffs` at LeanNCD/Eval/SizeSolve.lean:115 (users: Eval/Scan.lean:32,181,226, Eval/SizeInfer.lean:42, Eval/Plan/Compile.lean:514,520, SizeSolve itself). Both consume `idxAffineForm` (Ast.lean:59), which is the single shared primitive, so they can be compared directly with no conversion.
Fixture: /Users/williammacready/code/python/pyncd/.claude/worktrees/refactor-a0-probes/leanncd/probes/p5_normalisers.lean (slow: ~5.5 min under the interpreter; no `lake build`).
Grid: const n (n in -2..2), axis a/b/c, scale c x (c in -2..2), shift x n (n in -3..3), affine n xs for every term list of length 0..3 over 3 axes with coeffs -2..2 (covers zero coeffs, cancelling pairs like `a - a`, repeated axes like `a + a`, mixed `2*a - a + 1`, `0*j + t`), total 18124 expressions. Independent oracle computes the net coefficient per uid directly from the IdxExpr without idxAffineForm.
```
grid size 18124
FE (idxDensify) != oracle: 0
SZ (normalizeCoeffs) != oracle: 0
FE != SZ as uid->coeff maps: 0
bias != oracle bias: 0
source-free / multiAxis classification disagreements: 0
axis LIST ORDER differs FE(first-seen) vs SZ(sorted by uid): 6160
axis LIST ORDER differs reference scanScatterSourceAxes vs SZ: 6160
witness affine 0 [(1, b), (1, a)]: FE [(2,1),(1,1)] (uid,coeff), SZ [(1,1),(2,1)], refAxes [2, 1]
scale 0 a / affine 0 [(1,a),(-1,a)] / affine 3 [(0,a)]: szEmpty=true feEmpty=true, scatterAffineClass=bounded
const 3: szEmpty=true feEmpty=true, scatterAffineClass=const
```
Interpretation:
- Values agree everywhere: same net coefficients, same bias (both read idxAffineForm.1), same source-free (empty) and multi-axis (more than one nonzero) classification. The F7 worry ("may disagree") is falsified at the IdxExpr level, which is where every surface slot lands (Elab produces only .axis/.const/.scale/.shift/.affine, zero coefficients and repeated axes kept unmerged).
- Ordering is the only difference: idxDensify-based consumers (`StateScatter.placementUids`) list axes first-seen; `normalizeCoeffs`-based consumers (`Compile.scanOutputUids`/`scanPlacementUids`) list them sorted by UID; the reference `scanScatterSourceAxes` is first-seen. Of the three consumers of the list shape I checked, repeated-axis tests are order-insensitive. The plan's `scanOutputUids` order determines output-position order and loop order for a multi-axis slot; I did NOT run an end-to-end differential for that (a sum's value is order-independent except floating-point summation order). Treat as a latent risk, not a demonstrated bug.
- Documented non-equivalence (not a normaliser disagreement): "normalised coefficients empty" (true for `.scale 0 a`, `a - a`, `.const n`) is NOT the same predicate as `scatterAffineClass == .constant` (true only for `.const`). Confirmed above; the code comment at Compile.lean:122 already explains it.
- Not tested: the private `baseDimOf` / `affineWithoutSource` / `scanPlacementRows` call sites themselves (private); they call the same `normalizeCoeffs`, so they inherit the value-agreement above. UID 0 and uids beyond {1,2,3} not in the grid.
