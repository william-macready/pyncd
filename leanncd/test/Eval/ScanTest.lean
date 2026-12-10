import Eval.ExplicitF64
import LeanNCD.Eval.Scan
import LeanNCD.Eval.Eval   -- `evalPlain`, exercised directly by the f32 entry-guard fixtures below
import LeanNCD.Eval.Plan.Compile   -- `prepareEvalPlan`, for the F3-a (g) reference-vs-checked bit fixture
import LeanNCD.Eval.Plan.Adapter   -- `runPreparedDense`, same
import Eval.Plan.ScanCompileTest   -- the checked-plan fixtures the pinned-state-read twins below reuse
namespace LeanNCD.Eval
open Std
private def ax (nm : String) (u : Nat) : AxisSpec := { name := nm, uid := u, kind := .real }
private def tensorOf (shape : List Nat) (xs : List Float) : DenseTensor := ⟨shape, xs.toArray⟩

-- helpers of the reference-alignment structural-rejection fixtures at the end of this file
private def raRhs (nm : String) (idx : List IdxExpr) : RHSExpr :=
  { body := { terms := [{ factors := [.read nm idx] }] }, nonlin := .identity }

private def raAccepted (outs : List (String × DenseTensor)) : String :=
  s!"expected a rejection, but the scan was accepted: {outs.map (fun (n, t) => (n, t.shape, t.data))}"

-- LINEAR scan, single state: S[j,0] := X[j]; S[j,l+1] := S[j,l] · A[j]   (elementwise, no contraction)
--   X = [1, 10] (j=0,1), A = [2, 3], L = 3  ⇒  S[:,0]=[1,10], S[:,1]=[2,30], S[:,2]=[4,90].
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let X := tensorOf [2] [1, 10]; let A := tensorOf [2] [2, 3]
  let env : HashMap String DenseTensor := (({} : HashMap String DenseTensor).insert "X" X).insert "A" A
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3   -- j↦2, l↦3
  let base : Stmt := .assign "S" [.free j, .iterAt l 0] { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free j, .iterNext l] { body := { terms := [{ factors := [.read "S" [.axis j, .axis l], .read "A" [.axis j]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs =>
      match outs.find? (·.1 == "S") with
      | some (_, S) =>
          unless DenseTensor.approxEq S (tensorOf [2,3] [1,2,4, 10,30,90]) do throwError s!"linear scan wrong: {repr S.data}"
      | none => throwError "no S"

-- relu scan, single state: S[j,0]:=X[j]; S[j,l+1] := relu(S[j,l]·A[j])  with A negative ⇒ clamped to 0
--   X=[1], A=[-1], L=2 ⇒ S[:,0]=[1], S[:,1]=relu(1·-1)=relu(-1)=0.
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let X := tensorOf [1] [1]; let A := tensorOf [1] [-1]
  let env : HashMap String DenseTensor := (({} : HashMap String DenseTensor).insert "X" X).insert "A" A
  let sizes := (({} : HashMap UID Nat).insert 1 1).insert 9 2
  let base : Stmt := .assign "S" [.free j, .iterAt l 0] { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free j, .iterNext l] { body := { terms := [{ factors := [.read "S" [.axis j, .axis l], .read "A" [.axis j]] }] }, nonlin := .pointwise .relu }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [1,2] [1, 0]) do throwError s!"relu scan wrong: {repr S.data}"
    | none => throwError "no S"

-- COUPLED scan: two states G,H sharing l, each recur reading both.
--   G[0]:=1; H[0]:=1; G[l+1]:=G[l]+H[l]; H[l+1]:=G[l]  (Fibonacci-ish), L=4 (scalar, single axis l)
--   G: 1, 1+1=2, 2+1=3, 3+2=5  => [1,2,3,5]
--   H: 1, 1,     2,     3       => [1,1,2,3]
run_cmd do
  let l := ax "l" 9
  let one := tensorOf [] [1]
  let env : HashMap String DenseTensor := (({} : HashMap String DenseTensor).insert "C" one)
  let sizes := (({} : HashMap UID Nat).insert 9 4)
  let baseG : Stmt := .assign "G" [.iterAt l 0] { body := { terms := [{ factors := [.read "C" []] }] }, nonlin := .identity }
  let baseH : Stmt := .assign "H" [.iterAt l 0] { body := { terms := [{ factors := [.read "C" []] }] }, nonlin := .identity }
  let recurG : Stmt := .assign "G" [.iterNext l] { body := { terms := [{ factors := [.read "G" [.axis l]] }, { factors := [.read "H" [.axis l]] }] }, nonlin := .identity }
  let recurH : Stmt := .assign "H" [.iterNext l] { body := { terms := [{ factors := [.read "G" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "G" [l] [baseG, baseH] [recurG, recurH] false) with
  | .error e => throwError (toString e)
  | .ok outs =>
      match outs.find? (·.1 == "G"), outs.find? (·.1 == "H") with
      | some (_, G), some (_, H) =>
          unless DenseTensor.approxEq G (tensorOf [4] [1,2,3,5]) do throwError s!"coupled G wrong: {repr G.data}"
          unless DenseTensor.approxEq H (tensorOf [4] [1,1,2,3]) do throwError s!"coupled H wrong: {repr H.data}"
      | _, _ => throwError "missing G or H"

-- plain errors (handled by evalScheduled, not evalScan)
run_cmd do
  match evalScanF64 [] {} {} (.plain (.assign "x" [] { body := { terms := [] }, nonlin := .identity })) with
  | .error (.invalidScanNode .plainNotHandledHere) => pure ()
  | .error e => throwError s!"expected invalidScanNode plainNotHandledHere, got {e}"
  | .ok _ => throwError "expected plain to error"

-- 4c: a predicate contraction inside a one-step "scan" (empty seed) must agree with the plain
-- path — both now route through combineFor via evalAssignDtypedSeeded.
run_cmd do
  let t := ax "t" 1; let i := ax "i" 2; let j := ax "j" 3
  let F := tensorOf [1, 2] [1, 1]
  let edge := tensorOf [2, 2] [1, 0, 0, 1]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "F" F).insert "edge" edge
  let sizes : HashMap UID Nat :=
    ((({} : HashMap UID Nat).insert 1 1).insert 2 2).insert 3 2
  let rhs : RHSExpr :=
    { body := { terms := [{ factors :=
        [.read "F" [.axis t, .axis i], .read "F" [.axis t, .axis j], .read "edge" [.axis i, .axis j]] }] },
      nonlin := .identity }
  let decls := [Decl.predicate "Result" []]
  match evalAssignDtypedF64 decls env sizes "Result" [] rhs,
        evalStmtSliceSeededF64 decls env sizes {} (.assign "Result" [] rhs) with
  | .ok (_, plainR), .ok (_, scanR) =>
      unless DenseTensor.approxEq plainR scanR do
        throwError s!"4c: plain {repr plainR.data} ≠ scan-slice {repr scanR.data}"
  | .error e, _ => throwError s!"4c: plain path errored: {e}"
  | _, .error e => throwError s!"4c: scan-slice path errored: {e}"

-- 4c mutation check: if the scan path ever regresses to always using Combine.real (i.e. loses
-- decls), the test above must fail. Confirm directly: Combine.real on this same rhs gives 2.0
-- (real sum-product over 2 satisfying assignments), not the correct Boolean-OR-AND 1.0.
run_cmd do
  let t := ax "t" 1; let i := ax "i" 2; let j := ax "j" 3
  let F := tensorOf [1, 2] [1, 1]
  let edge := tensorOf [2, 2] [1, 0, 0, 1]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "F" F).insert "edge" edge
  let sizes : HashMap UID Nat :=
    ((({} : HashMap UID Nat).insert 1 1).insert 2 2).insert 3 2
  let rhs : RHSExpr :=
    { body := { terms := [{ factors :=
        [.read "F" [.axis t, .axis i], .read "F" [.axis t, .axis j], .read "edge" [.axis i, .axis j]] }] },
      nonlin := .identity }
  match evalAssignSeeded Combine.real.mul Combine.real.combine Combine.real.unit0
      Combine.real.unit1 env sizes {} "Result" [] rhs with
  | .error e => throwError s!"4c mutation check: unexpected error {e}"
  | .ok (_, R) => unless DenseTensor.approxEq R (tensorOf [] [2.0]) do
      throwError s!"4c mutation check: Combine.real should give 2.0 on this rhs, got {repr R.data} \
(if this fails, the test above may be passing for the wrong reason)"

-- A real (sum) scatter into per-step scratch is admitted (scan scratch scatter): it is placed onto a
-- fresh `0_K` tensor every step. A tropical one is still refused before evaluating the scratch RHS,
-- even when the extent-one scan has no dynamic recurrence iterations.
run_cmd do
  let i := ax "i" 1; let l := ax "l" 9
  let Z := tensorOf [] [0]; let X := tensorOf [2] [1, 2]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "Z" Z).insert "X" X
  -- `Tmp` is declared over an extent-3 axis `e`: the image `2*i` (i < 2) reaches coordinate 2, and the
  -- scratch image must stay within the declared extent (an undeclared `Tmp` would be given the
  -- source axis `i` by `explicitF64Decls`, extent 2, and rightly refused).
  let e := ax "e" 4
  let sizes := ((({} : HashMap UID Nat).insert 1 2).insert 9 1).insert 4 3
  let base : Stmt := .assign "S" [.iterAt l 0]
    { body := { terms := [{ factors := [.read "Z" []] }] }, nonlin := .identity }
  let scratch : Stmt := .scatter "Tmp" [.affine (.scale 2 i)]
    { body := { terms := [{ factors := [.read "X" [.axis i]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [Decl.typedTensor .f64 "Tmp" [e]] env sizes (.scan "S" [l] [base] [scratch, recur] false) with
  | .ok _ => pure ()
  | .error e => throwError s!"scan-scatter scratch: expected admission, got {e}"
  let scratchMax : Stmt := .scatter "Tmp" [.affine (.scale 2 i)]
    { body := { terms := [{ factors := [.read "X" [.axis i]] }] }, nonlin := .identity, agg := .max }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [scratchMax, recur] false) with
  | .error (.invalidScanNode .onlyAssignInSlice) => pure ()
  | .error e => throwError s!"tropical scan-scatter scratch: wrong error: {e}"
  | .ok _ => throwError "tropical scan-scatter scratch: expected rejection"

-- (a) External read at the CURRENT coordinate: S[l+1] := S[l] + X[l], X plain, indexed by the
-- loop axis itself (distinct from RC4's rejected look-AHEAD X[l+1] case). Verified: S=[1,11,31].
run_cmd do
  let l := ax "l" 9
  let S0 := tensorOf [] [1]; let X := tensorOf [3] [10, 20, 30]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "S0" S0).insert "X" X
  let sizes := (({} : HashMap UID Nat).insert 9 3)
  let base : Stmt := .assign "S" [.iterAt l 0] { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis l]] }, { factors := [.read "X" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [3] [1,11,31]) do throwError s!"external-read wrong: {repr S.data}"
    | none => throwError "no S"

-- (b) Deep history look-back (k=2): G[l+1] := G[l-2], base G[0]=5, axis size 5. q=0/1 read
-- out-of-range (zero pad); q=2 reads G[0]=5; q=3 reads G[1]=0 (the padded value from q=0).
-- Verified: G=[5,0,0,5,0].
run_cmd do
  let l := ax "l" 9
  let G0 := tensorOf [] [5]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "G0" G0
  let sizes := (({} : HashMap UID Nat).insert 9 5)
  let base : Stmt := .assign "G" [.iterAt l 0] { body := { terms := [{ factors := [.read "G0" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "G" [.iterNext l]
    { body := { terms := [{ factors := [.read "G" [.shift l (-2)]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "G" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "G") with
    | some (_, G) => unless DenseTensor.approxEq G (tensorOf [5] [5,0,0,5,0]) do throwError s!"deep-history wrong: {repr G.data}"
    | none => throwError "no G"

-- (c) Extent one (base-only): axis size 1, recurrence domain empty (`stepExtents = [0]`); the
-- state must equal exactly its base value. Verified: S=[7].
run_cmd do
  let l := ax "l" 9
  let S0 := tensorOf [] [7]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "S0" S0
  let sizes := (({} : HashMap UID Nat).insert 9 1)
  let base : Stmt := .assign "S" [.iterAt l 0] { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.iterNext l] { body := { terms := [{ factors := [.read "S" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [1] [7]) do throwError s!"extent-one wrong: {repr S.data}"
    | none => throwError "no S"

-- (d) Extent zero: axis size 0. `evalScan`'s own comment flags this as an "untested adjacent
-- case" -- observed (not assumed): a graceful `Except.error` from the base write's coordinate-
-- range check ("seed coordinate 0 for axis ... is out of range [0, 0)"), not a panic. Pins
-- CURRENT behavior; Wave F's typed rejection (§5.3) replaces this ad hoc bounds error with a
-- named `ScanPlanError` constructor -- it does not fix a crash, because there is none.
run_cmd do
  let l := ax "l" 9
  let S0 := tensorOf [] [7]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "S0" S0
  let sizes := (({} : HashMap UID Nat).insert 9 0)
  let base : Stmt := .assign "S" [.iterAt l 0] { body := { terms := [{ factors := [.read "S0" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.iterNext l] { body := { terms := [{ factors := [.read "S" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error (.invalidSeed "S" 9 0 0) => pure ()
  | .error e => throwError s!"extent-zero: expected invalidSeed \"S\" (uid 9) 0 0, got {e}"
  | .ok _ => throwError "extent-zero: expected an error (out-of-range base coordinate), got ok"

-- Zero pin: S[j, iterAt l 0] := W[j, l]. The base RHS reads W indexed by the SAME axis it pins to
-- a literal -- confirms the pin substitutes into the read, not just the write coordinate. The
-- recur is an identity copy (S[j,l+1] := S[j,l]), so the base value propagates across the whole
-- history -- this is why the verified result has constant columns per row, not a coincidence.
-- Verified: S[0,:] = [10,10,10] (= W[0,0] repeated), S[1,:] = [20,20,20] (= W[1,0] repeated).
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let W := tensorOf [2, 3] [10, 11, 12, 20, 21, 22]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "W" W
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let base : Stmt := .assign "S" [.free j, .iterAt l 0]
    { body := { terms := [{ factors := [.read "W" [.axis j, .axis l]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free j, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis j, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [2,3] [10,10,10, 20,20,20]) do
        throwError s!"zero-pin wrong: {repr S.data}"
    | none => throwError "no S"

-- Nonzero pin, tested directly via `evalStmtSliceSeeded` (the exact primitive a compiler-inserted
-- point-override write, e.g. `dp[1,0]`, would drive): seed l=2 into a base-shaped statement that
-- reads W indexed by that same axis. Verified: slice = [W[0,2], W[1,2]] = [12, 22].
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let W := tensorOf [2, 3] [10, 11, 12, 20, 21, 22]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "W" W
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let base : Stmt := .assign "S" [.free j, .iterAt l 2]
    { body := { terms := [{ factors := [.read "W" [.axis j, .axis l]] }] }, nonlin := .identity }
  match evalStmtSliceSeededF64 [] env sizes (({} : HashMap UID Int).insert 9 2) base with
  | .error e => throwError (toString e)
  | .ok (_, slice) => unless DenseTensor.approxEq slice (tensorOf [2] [12, 22]) do
      throwError s!"nonzero-pin wrong: {repr slice.data}"

-- === Wave F F0 Task 3: Jacobi/Gauss-Seidel snapshot-safety discriminator ===
-- A[l+1] := A[l] + ONE (ordinary predecessor read); B[l+1] := A[.const 1] (a FIXED literal read
-- of A's position 1, ignoring the loop axis entirely). readsIterAhead only matches `.shift a n,
-- n > 0`, so this constant read is not flagged as look-ahead by the source pipeline's causality
-- check. recur order [recurA, recurB]: at q=0 (writing position 1 for both), recurA runs first
-- and writes stepEnv["A"][1]=1 BEFORE recurB reads it -- so B[1] observes the just-written value,
-- not the pre-step zero. Verified: A=[0,1,2], B=[0,1,1].
run_cmd do
  let l := ax "l" 9
  let zero := tensorOf [] [0]; let one := tensorOf [] [1]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "Z" zero).insert "ONE" one
  let sizes := (({} : HashMap UID Nat).insert 9 3)
  let baseA : Stmt := .assign "A" [.iterAt l 0] { body := { terms := [{ factors := [.read "Z" []] }] }, nonlin := .identity }
  let baseB : Stmt := .assign "B" [.iterAt l 0] { body := { terms := [{ factors := [.read "Z" []] }] }, nonlin := .identity }
  let recurA : Stmt := .assign "A" [.iterNext l]
    { body := { terms := [{ factors := [.read "A" [.axis l]] }, { factors := [.read "ONE" []] }] }, nonlin := .identity }
  let recurB : Stmt := .assign "B" [.iterNext l]
    { body := { terms := [{ factors := [.read "A" [.const 1]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "A" [l] [baseA, baseB] [recurA, recurB] false) with
  | .error e => throwError (toString e)
  | .ok outs =>
      match outs.find? (·.1 == "A"), outs.find? (·.1 == "B") with
      | some (_, A), some (_, B) =>
          unless DenseTensor.approxEq A (tensorOf [3] [0,1,2]) do throwError s!"jacobi A wrong: {repr A.data}"
          unless DenseTensor.approxEq B (tensorOf [3] [0,1,1]) do throwError s!"jacobi B wrong: {repr B.data}"
      | _, _ => throwError "missing A or B"

-- Mutation: swap recur order to [recurB, recurA] (B evaluated BEFORE A writes this step). If the
-- leak above is genuinely order-sensitive, B[1] must now read A's still-zero value: B=[0,0,1].
run_cmd do
  let l := ax "l" 9
  let zero := tensorOf [] [0]; let one := tensorOf [] [1]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "Z" zero).insert "ONE" one
  let sizes := (({} : HashMap UID Nat).insert 9 3)
  let baseA : Stmt := .assign "A" [.iterAt l 0] { body := { terms := [{ factors := [.read "Z" []] }] }, nonlin := .identity }
  let baseB : Stmt := .assign "B" [.iterAt l 0] { body := { terms := [{ factors := [.read "Z" []] }] }, nonlin := .identity }
  let recurA : Stmt := .assign "A" [.iterNext l]
    { body := { terms := [{ factors := [.read "A" [.axis l]] }, { factors := [.read "ONE" []] }] }, nonlin := .identity }
  let recurB : Stmt := .assign "B" [.iterNext l]
    { body := { terms := [{ factors := [.read "A" [.const 1]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "A" [l] [baseA, baseB] [recurB, recurA] false) with
  | .error e => throwError (toString e)
  | .ok outs =>
      match outs.find? (·.1 == "B") with
      | some (_, B) => unless DenseTensor.approxEq B (tensorOf [3] [0,0,1]) do
          throwError s!"jacobi mutation: order-sensitivity not observed, B = {repr B.data}"
      | none => throwError "missing B"

-- Two same-named base statements for state "dp": a row-0 face write (free over column) plus a
-- fully-pinned point override at (1,0) -- the accepted shape from
-- papers/wave_f_scanplan_proposal.md §5.1. Verified: dp = [[0,1],[1,1]] (row-major [0,1,1,1]) --
-- the row-0 face [0,1], the point override at (1,0)=1, and the single fully-advanced recur cell
-- dp[1,1] = dp[0,0] + T[0,0] = 0 + 1 = 1.
run_cmd do
  let r := ax "r" 1; let c := ax "c" 2
  let rowFace := tensorOf [2] [0, 1]; let one := tensorOf [] [1]; let ones2 := tensorOf [2,2] [1,1,1,1]
  let env : HashMap String DenseTensor :=
    ((({} : HashMap String DenseTensor).insert "ROWFACE" rowFace).insert "ONE" one).insert "T" ones2
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 2 2
  let baseFace : Stmt := .assign "dp" [.iterAt r 0, .free c]
    { body := { terms := [{ factors := [.read "ROWFACE" [.axis c]] }] }, nonlin := .identity }
  let basePoint : Stmt := .assign "dp" [.iterAt r 1, .iterAt c 0]
    { body := { terms := [{ factors := [.read "ONE" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "dp" [.iterNext r, .iterNext c]
    { body := { terms := [{ factors := [.read "dp" [.axis r, .axis c]] }, { factors := [.read "T" [.axis r, .axis c]] }] },
      nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "dp" [r, c] [baseFace, basePoint] [recur] false) with
  | .error e => throwError (toString e)
  | .ok outs => match outs.find? (·.1 == "dp") with
    | some (_, dp) => unless DenseTensor.approxEq dp (tensorOf [2,2] [0,1,1,1]) do
        throwError s!"multi-base wrong: {repr dp.data}"
    | none => throwError "no dp"

-- Collision mutation: shrink the point override so it collides with the face write, both landing
-- on (0,0). Wave F's checker rejects this outright (§5.1), and since reference-alignment (shape 5)
-- so does the reference evaluator. It USED to silently apply last-write-wins in declared order
-- (basePoint overwrote baseFace's value at (0,0)); observed then: dp = [[1,1],[0,2]] (row-major
-- [1,1,0,2]). That old value is kept in the FLIPPED note below, not asserted.
run_cmd do
  let r := ax "r" 1; let c := ax "c" 2
  let rowFace := tensorOf [2] [0, 1]; let one := tensorOf [] [1]; let ones2 := tensorOf [2,2] [1,1,1,1]
  let env : HashMap String DenseTensor :=
    ((({} : HashMap String DenseTensor).insert "ROWFACE" rowFace).insert "ONE" one).insert "T" ones2
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 2 2
  let baseFace : Stmt := .assign "dp" [.iterAt r 0, .free c]
    { body := { terms := [{ factors := [.read "ROWFACE" [.axis c]] }] }, nonlin := .identity }
  let collidingPoint : Stmt := .assign "dp" [.iterAt r 0, .iterAt c 0]
    { body := { terms := [{ factors := [.read "ONE" []] }] }, nonlin := .identity }
  let recur : Stmt := .assign "dp" [.iterNext r, .iterNext c]
    { body := { terms := [{ factors := [.read "dp" [.axis r, .axis c]] }, { factors := [.read "T" [.axis r, .axis c]] }] },
      nonlin := .identity }
  -- FLIPPED (reference-alignment, shape 5): this used to assert last-write-wins, dp = [1,1,0,2]
  -- (old value, observed). The reference now refuses overlapping base writes outright, matching
  -- the checked backend's `baseWritesOverlap`; there is no declared-order precedence.
  match evalScanF64 [] env sizes (.scan "dp" [r, c] [baseFace, collidingPoint] [recur] false) with
  | .error (.baseWritesOverlap "dp" "dp" 0 1) => pure ()
  | .error e => throwError s!"collision mutation: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)

-- S-B 1: a strided base computes X[j] densely, places it at even state coordinates, then a dense
-- recurrence copies the complete six-cell state slice through history.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free o, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis o, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError s!"S-B strided base errored: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless S.shape == [6,3] do throwError s!"S-B strided base shape: {S.shape}"
        unless DenseTensor.approxEq S
            (tensorOf [6,3] [1,1,1, 0,0,0, 2,2,2, 0,0,0, 3,3,3, 0,0,0]) do
          throwError s!"S-B strided base data: {repr S.data}"
    | none => throwError "S-B strided base: no S"

-- S-B 2: a dense base initializes all six state coordinates; the recurrence computes three dense
-- source values and places them at odd coordinates `2*j+1`.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [6] [1, 2, 3, 4, 5, 6]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  let base : Stmt := .assign "S" [.free o, .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis o]] }] }, nonlin := .identity }
  let recur : Stmt := .scatter "S" [.affine (.affine 1 [(2, j)]), .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.scale 2 j, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError s!"S-B strided recurrence errored: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless S.shape == [6,3] do throwError s!"S-B strided recurrence shape: {S.shape}"
        unless DenseTensor.approxEq S
            (tensorOf [6,3] [1,0,0, 2,1,0, 3,0,0, 4,3,0, 5,0,0, 6,5,0]) do
          throwError s!"S-B strided recurrence data: {repr S.data}"
    | none => throwError "S-B strided recurrence: no S"

-- S-B 3: two source-ordered base contributions interleave even and odd coordinates. Neither base
-- may reinitialize the persistent state before overlay; the dense recurrence copies the result.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let E := tensorOf [3] [1, 2, 3]; let O := tensorOf [3] [10, 20, 30]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "E" E).insert "O" O
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 2
  let evenBase : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "E" [.axis j]] }] }, nonlin := .identity }
  let oddBase : Stmt := .scatter "S" [.affine (.affine 1 [(2, j)]), .iterAt l 0]
    { body := { terms := [{ factors := [.read "O" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free o, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis o, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [evenBase, oddBase] [recur] false) with
  | .error e => throwError s!"S-B base interleave errored: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless S.shape == [6,2] do throwError s!"S-B base interleave shape: {S.shape}"
        unless DenseTensor.approxEq S
            (tensorOf [6,2] [1,1, 10,10, 2,2, 20,20, 3,3, 30,30]) do
          throwError s!"S-B base interleave data: {repr S.data}"
    | none => throwError "S-B base interleave: no S"

-- S-B 4: k is RHS-only. The evaluator must contract k into one dense value per j before affine
-- placement, rather than treating k as another placement coordinate.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let k := ax "k" 3; let l := ax "l" 9
  let X := tensorOf [3,2] [1,10, 2,20, 3,30]; let W := tensorOf [2] [1,2]
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "X" X).insert "W" W
  let sizes := (((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 3 2).insert 9 2
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j, .axis k], .read "W" [.axis k]] }] },
      nonlin := .identity }
  let recur : Stmt := .assign "S" [.free o, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis o, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError s!"S-B contracted base errored: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless S.shape == [6,2] do throwError s!"S-B contracted base shape: {S.shape}"
        unless DenseTensor.approxEq S
            (tensorOf [6,2] [21,21, 0,0, 42,42, 0,0, 63,63, 0,0]) do
          throwError s!"S-B contracted base data: {repr S.data}"
    | none => throwError "S-B contracted base: no S"

-- S-B 5: the scan dimension is first, before the affine state dimension. Placement follows the
-- original slot order rather than assuming iteration axes trail the dense source slice.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [4, 5, 6]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  let base : Stmt := .scatter "S" [.iterAt l 0, .affine (.affine 1 [(2, j)])]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.iterNext l, .free o]
    { body := { terms := [{ factors := [.read "S" [.axis l, .axis o]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [base] [recur] false) with
  | .error e => throwError s!"S-B non-trailing scan dimension errored: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless S.shape == [3,6] do throwError s!"S-B non-trailing scan dimension shape: {S.shape}"
        unless DenseTensor.approxEq S
            (tensorOf [3,6] [0,4,0,5,0,6, 0,4,0,5,0,6, 0,4,0,5,0,6]) do
          throwError s!"S-B non-trailing scan dimension data: {repr S.data}"
    | none => throwError "S-B non-trailing scan dimension: no S"

/-! ### f32 Task 1, fixtures 11-13: each public scan-path entry refuses f32 on its own

All three reuse "S-B 1: a strided base" above. That fixture passes `decls := []`, so the f32
declarations for `X` and `S` are constructed explicitly here; each fixture additionally plants a
COMPETING defect that the entry would otherwise report first, which is what makes the ordering
observable rather than merely the rejection. -/

-- Fixture 11: S-B 1's `base` scatter statement, called directly through `evalPlain`, with the
-- output axis `j` unsized. `evalPlain`'s scatter arm computes `scatterOutShape` before anything
-- else, so without an ENTRY guard this would report `.shape (.unsizedScatterOutput …)`.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := (({} : HashMap UID Nat).insert 2 6).insert 9 3   -- `j` (uid 1) deliberately unsized
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let decls : List Decl := [.typedTensor .f32 "X" [j], .typedTensor .f32 "S" [o, l]]
  match evalPlainF64 decls env sizes base with
  | Except.error (.unsupportedDtype "S") => pure ()
  | Except.error e => throwError s!"fixture 11: expected the dtype refusal before scatterOutShape, got {e}"
  | Except.ok _ => throwError "fixture 11: an f32 scatter was evaluated by evalPlain"
-- Control: with the same statement declared f64, `evalPlain` reaches and reports the planted
-- unsized-output defect — so fixture 11's ordering claim is about precedence, not about the
-- competing error being absent.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := (({} : HashMap UID Nat).insert 2 6).insert 9 3
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  match evalPlainF64 [.typedTensor .f64 "X" [j], .typedTensor .f64 "S" [o, l]] env sizes base with
  | Except.error (.shape (.unsizedScatterOutput _)) => pure ()
  | Except.error e => throwError s!"fixture 11 control: expected the unsized-output error, got {e}"
  | Except.ok _ => throwError "fixture 11 control: the planted unsized output was not reported"

-- Fixture 12: the SAME S-B 1 `base` statement through `evalStmtSliceSeeded`, carrying a
-- non-identity scatter nonlinearity. The scatter arm checks that nonlinearity itself and never
-- reaches `evalAssignDtypedSeeded`'s guard, so the refusal has to come from the public entry.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .pointwise .relu }
  let seed : HashMap UID Int := {}
  match evalStmtSliceSeededF64 [.typedTensor .f32 "X" [j], .typedTensor .f32 "S" [o, l]]
      env sizes seed base with
  | Except.error (.unsupportedDtype "S") => pure ()
  | Except.error e =>
      throwError s!"fixture 12: expected the dtype refusal before unsupportedScatterNonlin, got {e}"
  | Except.ok _ => throwError "fixture 12: an f32 scatter slice was evaluated"
-- Control: the same statement declared f64 reaches and reports the planted nonlinearity defect.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .pointwise .relu }
  let seed : HashMap UID Int := {}
  match evalStmtSliceSeededF64 [.typedTensor .f64 "X" [j], .typedTensor .f64 "S" [o, l]] env sizes seed base with
  | Except.error (.unsupportedScatterNonlin "S") => pure ()
  | Except.error e => throwError s!"fixture 12 control: expected unsupportedScatterNonlin, got {e}"
  | Except.ok _ => throwError "fixture 12 control: the planted scatter nonlinearity was not reported"

-- Fixture 13: the complete S-B 1 `evalScan` fixture, with f32 declarations replacing its empty
-- declaration list and the scan iteration axis `l` removed from `sizes`. `evalScan` raises the
-- unsized-iteration error itself, before any (also-guarded) `evalStmtSliceSeeded` call, so this
-- pins `evalScan`'s own public door rather than inheriting a deeper one.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := (({} : HashMap UID Nat).insert 1 3).insert 2 6   -- `l` (uid 9) deliberately unsized
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free o, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis o, .axis l]] }] }, nonlin := .identity }
  let decls : List Decl := [.typedTensor .f32 "X" [j], .typedTensor .f32 "S" [o, l]]
  match evalScanF64 decls env sizes (.scan "S" [l] [base] [recur] false) with
  | Except.error (.unsupportedDtype "S") => pure ()
  | Except.error e =>
      throwError s!"fixture 13: expected the dtype refusal before the unsized-iteration error, got {e}"
  | Except.ok _ => throwError "fixture 13: an f32 scan was evaluated"
-- Control: the same scan declared f64 reaches and reports the planted unsized-iteration error.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let l := ax "l" 9
  let X := tensorOf [3] [1, 2, 3]
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := (({} : HashMap UID Nat).insert 1 3).insert 2 6
  let base : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .identity }
  let recur : Stmt := .assign "S" [.free o, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis o, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [.typedTensor .f64 "X" [j], .typedTensor .f64 "S" [o, l]] env sizes
      (.scan "S" [l] [base] [recur] false) with
  | Except.error (.shape (.unsizedAxis 9 (.scanIteration "l"))) => pure ()
  | Except.error e => throwError s!"fixture 13 control: expected the unsized-iteration error, got {e}"
  | Except.ok _ => throwError "fixture 13 control: the planted unsized iteration axis was not reported"

/-! ### Reference-alignment, scan group: structural rejections

The checked backend rejects these scans on principle (`ScanCompileError`); the reference used to
evaluate them to a silently wrong or order-dependent value. Each REJECT fixture pins the typed
`EvalError` constructor and payload, and sits next to an ACCEPT fixture for its nearest legal
neighbour so the guard cannot be satisfied by rejecting more than it should. Accepted values were
observed from a real run, never hand-derived. -/

-- Shape 4. REJECT donor: "COUPLED scan" fixture above, cloned to ONE state `h` with lag 2
--   (`h[l+1] := h[l] + h[l-1]`), change: add a second base pinned at index 1 (`h1 = 5`, L = 4).
--   The step overwrites index 1, so the seed `5` is silently lost (the old reference answered
--   [1, 1, 2, 3], identical to the run without that base).
run_cmd do
  let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "H0" (tensorOf [] [1])).insert "H1" (tensorOf [] [5])
  let sizes := (({} : HashMap UID Nat).insert 9 4)
  let recur : Stmt := .assign "h" [.iterNext l]
    { body := { terms := [{ factors := [.read "h" [.axis l]] }, { factors := [.read "h" [.shift l (-1)]] }] }, nonlin := .identity }
  let b0 : Stmt := .assign "h" [.iterAt l 0] (raRhs "H0" [])
  let b1 : Stmt := .assign "h" [.iterAt l 1] (raRhs "H1" [])
  match evalScanF64 [] env sizes (.scan "h" [l] [b0, b1] [recur] false) with
  | .error (.baseWriteNotAtBoundary "h" "h" 1) => pure ()
  | .error e => throwError s!"shape 4: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: same program with only the boundary base (clone, drop `b1`).
  match evalScanF64 [] env sizes (.scan "h" [l] [b0] [recur] false) with
  | .error e => throwError s!"shape 4 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "h") with
    | some (_, h) => unless DenseTensor.approxEq h (tensorOf [4] [1, 1, 2, 3]) do
        throwError s!"shape 4 accept: lag-2 scan wrong: {repr h.data}"
    | none => throwError "shape 4 accept: no h"

-- Shape 4, ACCEPT neighbour in 2-D. Donor: none in this file (first 2-D scan here); the base is
--   pinned at index 1 on `c` but at index 0 on `r`, so it DOES touch the boundary and is legal.
--   `G[0, 1] := Y[0]`, recurrence `G[r+1, c+1] := G[r, c]`, r = c = 3.
run_cmd do
  let r := ax "r" 1; let c := ax "c" 2
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "Y" (tensorOf [3] [10, 20, 30])
  let sizes := (({} : HashMap UID Nat).insert 1 3).insert 2 3
  let recur : Stmt := .assign "G" [.iterNext r, .iterNext c] (raRhs "G" [.axis r, .axis c])
  let pt : Stmt := .assign "G" [.iterAt r 0, .iterAt c 1] (raRhs "Y" [.const 0])
  match evalScanF64 [] env sizes (.scan "G" [r, c] [pt] [recur] false) with
  | .error e => throwError s!"shape 4 2-D accept: {e}"
  | .ok outs => match outs.find? (·.1 == "G") with
    | some (_, G) => unless DenseTensor.approxEq G (tensorOf [3, 3] [0, 10, 0, 0, 0, 10, 0, 0, 0]) do
        throwError s!"shape 4 2-D accept: wrong: {repr G.data}"
    | none => throwError "shape 4 2-D accept: no G"

-- Shape 5. 2-D state G[r, c] (axes r, c; r = c = 3), recurrence `G[r+1, c+1] := G[r, c]`.
--   `face0` = `G[r, 0] := Z[r]` (column 0), `row0` = `G[0, c] := Y[c]` (row 0), `pt` = `G[0, 1] := Y[0]`.
--   Z[0] = 1 and Y[0] = 10 differ, so at the shared corner G[0, 0] "last write wins" (10) and
--   "first wins" (1) disagree: the decided behaviour is a refusal with NO declared-order precedence.
private def raFaceEnv : HashMap String DenseTensor :=
  (({} : HashMap String DenseTensor).insert "Z" (tensorOf [3] [1, 2, 3])).insert "Y" (tensorOf [3] [10, 20, 30])

run_cmd do
  let r := ax "r" 1; let c := ax "c" 2
  let sizes := (({} : HashMap UID Nat).insert 1 3).insert 2 3
  let recur : Stmt := .assign "G" [.iterNext r, .iterNext c] (raRhs "G" [.axis r, .axis c])
  let face0 : Stmt := .assign "G" [.free r, .iterAt c 0] (raRhs "Z" [.axis r])
  let row0 : Stmt := .assign "G" [.iterAt r 0, .free c] (raRhs "Y" [.axis c])
  let pt : Stmt := .assign "G" [.iterAt r 0, .iterAt c 1] (raRhs "Y" [.const 0])
  -- REJECT: corner overlap (row 0 x column 0 share G[0, 0]).
  match evalScanF64 [] raFaceEnv sizes (.scan "G" [r, c] [face0, row0] [recur] false) with
  | .error (.baseWritesOverlap "G" "G" 0 1) => pure ()
  | .error e => throwError s!"shape 5 corner: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- REJECT: exact duplicate (clone, change: second base is a copy of the first).
  match evalScanF64 [] raFaceEnv sizes (.scan "G" [r, c] [face0, face0] [recur] false) with
  | .error (.baseWritesOverlap "G" "G" 0 1) => pure ()
  | .error e => throwError s!"shape 5 duplicate: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: disjoint face + point (clone of the corner fixture, change: `row0` -> `pt`,
  --   whose column pin 1 differs from the face's column pin 0).
  match evalScanF64 [] raFaceEnv sizes (.scan "G" [r, c] [face0, pt] [recur] false) with
  | .error e => throwError s!"shape 5 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "G") with
    | some (_, G) =>
        unless DenseTensor.approxEq G (tensorOf [3, 3] [1, 10, 0, 2, 1, 10, 3, 2, 1]) do
          throwError s!"shape 5 accept: wrong: {repr G.data}"
    | none => throwError "shape 5 accept: no G"

-- Shape 6. REJECT donor: "COUPLED scan" fixture, cloned to ONE scalar state `S` (L = 3, base
--   `S[0] := C`, C = 1), change: TWO results with different bodies, `rA: S[l+1] := S[l]` and
--   `rB: S[l+1] := S[l] + S[l]`. Single-result runs give [1,1,1] (rA) and [1,2,4] (rB), so
--   "second wins" (old behaviour, [1,2,4]) and "first wins" differ: refusal pins neither.
run_cmd do
  let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "C" (tensorOf [] [1])
  let sizes := (({} : HashMap UID Nat).insert 9 3)
  let b : Stmt := .assign "S" [.iterAt l 0] (raRhs "C" [])
  let rA : Stmt := .assign "S" [.iterNext l] (raRhs "S" [.axis l])
  let rB : Stmt := .assign "S" [.iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis l]] }, { factors := [.read "S" [.axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [b] [rA, rB] false) with
  | .error (.duplicateStateResult "S" "S" 0 1) => pure ()
  | .error e => throwError s!"shape 6: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: the same scan with only the second result (clone, drop `rA`).
  match evalScanF64 [] env sizes (.scan "S" [l] [b] [rB] false) with
  | .error e => throwError s!"shape 6 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [3] [1, 2, 4]) do
        throwError s!"shape 6 accept: wrong: {repr S.data}"
    | none => throwError "shape 6 accept: no S"

-- Shape 6, scan-local SCATTER results (probe C13). Donor: the fixture above, change: state `S`
--   is 6 wide, two parity-split base scatters `S[2*j,0] := X[j]`, `S[2*j+1,0] := Y[j]` (residue-
--   disjoint, legal) and two parity-split scatter results `S[2*j,l+1] := S[2*j,l]`,
--   `S[2*j+1,l+1] := S[2*j+1,l]` (j = 3, L = 3). Each result alone is legal and leaves the other
--   parity frozen at its base; the pair is a duplicate result for the state, whatever the cells.
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "X" (tensorOf [3] [1, 2, 3])).insert "Y" (tensorOf [3] [10, 20, 30])
  let sizes := (({} : HashMap UID Nat).insert 1 3).insert 9 3
  let ev := IdxExpr.scale 2 j
  let od := IdxExpr.affine 1 [(2, j)]
  let bE : Stmt := .scatter "S" [.affine ev, .iterAt l 0] (raRhs "X" [.axis j])
  let bO : Stmt := .scatter "S" [.affine od, .iterAt l 0] (raRhs "Y" [.axis j])
  let rE : Stmt := .scatter "S" [.affine ev, .iterNext l] (raRhs "S" [ev, .axis l])
  let rO : Stmt := .scatter "S" [.affine od, .iterNext l] (raRhs "S" [od, .axis l])
  match evalScanF64 [] env sizes (.scan "S" [l] [bE, bO] [rE, rO] false) with
  | .error (.duplicateStateResult "S" "S" 0 1) => pure ()
  | .error e => throwError s!"shape 6 scatter: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: only the even-parity result (clone, drop `rO`).
  match evalScanF64 [] env sizes (.scan "S" [l] [bE, bO] [rE] false) with
  | .error e => throwError s!"shape 6 scatter accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless DenseTensor.approxEq S (tensorOf [6, 3] [1, 1, 1, 10, 0, 0, 2, 2, 2, 20, 0, 0, 3, 3, 3, 30, 0, 0]) do
          throwError s!"shape 6 scatter accept: wrong: {repr S.data}"
    | none => throwError "shape 6 scatter accept: no S"

-- Shape 7. REJECT donor: the shape 6 fixture, cloned to a 2-wide state `S[j,l]` (j = 2, L = 3,
--   base `S[j,0] := X0[j]`, X0 = [1, 10]), change: the step block is `T := S[l]; U := T; T := X0;
--   S[l+1] := U + T`. `T` is produced at recurrence positions 0 and 2 with a READ of it between,
--   so only a count over the whole block (not adjacent pairs) sees it. The old reference ran `T`
--   as a mutable variable and answered [1,2,3, 10,20,30] (U saw the first T, the sum the second).
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "X0" (tensorOf [2] [1, 10])
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let b : Stmt := .assign "S" [.free j, .iterAt l 0] (raRhs "X0" [.axis j])
  let t0 : Stmt := .assign "T" [.free j] (raRhs "S" [.axis j, .axis l])
  let u1 : Stmt := .assign "U" [.free j] (raRhs "T" [.axis j])
  let t2 : Stmt := .assign "T" [.free j] (raRhs "X0" [.axis j])
  let v2 : Stmt := .assign "V" [.free j] (raRhs "X0" [.axis j])
  let sum (x y : String) : Stmt := .assign "S" [.free j, .iterNext l]
    { body := { terms := [{ factors := [.read x [.axis j]] }, { factors := [.read y [.axis j]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "S" [l] [b] [t0, u1, t2, sum "U" "T"] false) with
  | .error (.duplicateScratchProducer "S" "T" 0 2) => pure ()
  | .error e => throwError s!"shape 7: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ADJACENT duplicate (clone, change: `T := S[l]; T := X0; S[l+1] := T + T`, no read between).
  match evalScanF64 [] env sizes (.scan "S" [l] [b] [t0, t2, sum "T" "T"] false) with
  | .error (.duplicateScratchProducer "S" "T" 0 1) => pure ()
  | .error e => throwError s!"shape 7 adjacent: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: the second producer renamed (clone, change: `t2` -> `v2`, sum `U + V`).
  match evalScanF64 [] env sizes (.scan "S" [l] [b] [t0, u1, v2, sum "U" "V"] false) with
  | .error e => throwError s!"shape 7 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) => unless DenseTensor.approxEq S (tensorOf [2, 3] [1, 2, 3, 10, 20, 30]) do
        throwError s!"shape 7 accept: wrong: {repr S.data}"
    | none => throwError "shape 7 accept: no S"

-- Shape 8. REJECT donor: the shape 6 scatter fixture, cloned to ONE stride-2 base scatter
--   `S[2*j,0] := X[j]` (j = 3, so 6 wide) and an ordinary result `S[k,l+1] := S[k,l]` over a
--   declared axis `k` (L = 3), change: `k` is 5 or 7 instead of 6. The old reference allocated the
--   BASE shape and silently cropped the result: a [6,3] state, identical for k = 5, 6 and 7.
run_cmd do
  let j := ax "j" 1; let k := ax "k" 2; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" (tensorOf [3] [1, 2, 3])
  let b : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0] (raRhs "X" [.axis j])
  let r : Stmt := .assign "S" [.free k, .iterNext l] (raRhs "S" [.axis k, .axis l])
  let run (kk : Nat) := evalScanF64 [] env ((({} : HashMap UID Nat).insert 1 3).insert 2 kk |>.insert 9 3)
    (.scan "S" [l] [b] [r] false)
  match run 5 with
  | .error (.inconsistentStateExtent "S" "S" 0 6 5) => pure ()
  | .error e => throwError s!"shape 8 k=5: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match run 7 with
  | .error (.inconsistentStateExtent "S" "S" 0 6 7) => pure ()
  | .error e => throwError s!"shape 8 k=7: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: k = 6 = 2 * j (clone, change: k).
  match run 6 with
  | .error e => throwError s!"shape 8 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless DenseTensor.approxEq S (tensorOf [6, 3] [1, 1, 1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 3, 3, 3, 0, 0, 0]) do
          throwError s!"shape 8 accept: wrong: {repr S.data}"
    | none => throwError "shape 8 accept: no S"
  -- EVERY base counts, not just the first: a second base `S[2*m+1,0] := Y[m]` (residue-disjoint
  --   from the first, so shapes 4/5 stay quiet) is 4 wide for m = 2, and the first base and the
  --   result agree at 6. The old reference let the LAST base's shape win ([4,3], cropping the
  --   first base's rows). Accept neighbour: m = 3 makes it 6 wide.
  let m := ax "m" 3
  let b2 : Stmt := .scatter "S" [.affine (.affine 1 [(2, m)]), .iterAt l 0] (raRhs "Y" [.axis m])
  let env2 := env.insert "Y" (tensorOf [3] [10, 20, 30])
  let run2 (mm : Nat) := evalScanF64 [] env2 (((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 3 mm |>.insert 9 3)
    (.scan "S" [l] [b, b2] [r] false)
  match run2 2 with
  | .error (.inconsistentStateExtent "S" "S" 0 6 4) => pure ()
  | .error e => throwError s!"shape 8 second base: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match run2 3 with
  | .error e => throwError s!"shape 8 second base accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless DenseTensor.approxEq S (tensorOf [6, 3] [1, 1, 1, 10, 10, 10, 2, 2, 2, 20, 20, 20, 3, 3, 3, 30, 30, 30]) do
          throwError s!"shape 8 second base accept: wrong: {repr S.data}"
    | none => throwError "shape 8 second base accept: no S"

-- Shape 9. REJECT donor: the shape 8 fixture, change: the base is the ZERO-SCALE write
--   `S[0*j,0] := X[j]` (names no source axis) with `k = 3`. The old reference allocated an EMPTY
--   `[0,3]` state and returned it. Variants: the same row as the SECOND base (index 1), and as the
--   recurrence RESULT placement (`isBase = false`).
run_cmd do
  let j := ax "j" 1; let k := ax "k" 2; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" (tensorOf [3] [1, 2, 3])
  let sizes := ((({} : HashMap UID Nat).insert 1 3).insert 2 3).insert 9 3
  let wr (c : Int) (lit : Nat) : Stmt :=
    .scatter "S" [.affine (.scale c j), .iterAt l lit] (raRhs "X" [.axis j])
  let r : Stmt := .assign "S" [.free k, .iterNext l] (raRhs "S" [.axis k, .axis l])
  match evalScanF64 [] env sizes (.scan "S" [l] [wr 0 0] [r] false) with
  | .error (.scanWriteRowNotAdmitted "S" "S" true 0 0) => pure ()
  | .error e => throwError s!"shape 9: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- second base (clone, change: a legal stride-2 base first, k = 6; the zero-scale base second).
  let sizes6 := ((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 9 3
  match evalScanF64 [] env sizes6 (.scan "S" [l] [wr 2 0, wr 0 0] [r] false) with
  | .error (.scanWriteRowNotAdmitted "S" "S" true 1 0) => pure ()
  | .error e => throwError s!"shape 9 second base: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- result placement (clone, change: the result is the zero-scale scatter).
  let rz : Stmt := .scatter "S" [.affine (.scale 0 j), .iterNext l] (raRhs "S" [.axis j, .axis l])
  match evalScanF64 [] env sizes6 (.scan "S" [l] [wr 2 0] [rz] false) with
  | .error (.scanWriteRowNotAdmitted "S" "S" false 0 0) => pure ()
  | .error e => throwError s!"shape 9 result: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: scale 1 instead of 0 (clone, change: `wr 0 0` -> `wr 1 0`).
  match evalScanF64 [] env sizes (.scan "S" [l] [wr 1 0] [r] false) with
  | .error e => throwError s!"shape 9 accept: {e}"
  | .ok outs => match outs.find? (·.1 == "S") with
    | some (_, S) =>
        unless DenseTensor.approxEq S (tensorOf [3, 3] [1, 1, 1, 2, 2, 2, 3, 3, 3]) do
          throwError s!"shape 9 accept: wrong: {repr S.data}"
    | none => throwError "shape 9 accept: no S"

-- Shape 10. REJECT donor: "COUPLED scan" fixture, cloned to two 2-wide states A, B (j = 2, L = 3,
--   X0 = [1, 10]): `A[j,l+1] := A[j,l]`, `B[j,l+1] := B[j,l] + A[j,l]`, base `A[j,0] := X0[j]`;
--   change: base `B[j,0] := A[j,0]` READS state A instead of X0. The old reference's value depended
--   on base statement ORDER (A-before-B seeded B from A's seed, B-before-A from zeros), so BOTH
--   orders are refused; the payload names the reading base's index.
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X0" (tensorOf [2] [1, 10])
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let baseA : Stmt := .assign "A" [.free j, .iterAt l 0] (raRhs "X0" [.axis j])
  let baseBReadsA : Stmt := .assign "B" [.free j, .iterAt l 0] (raRhs "A" [.axis j, .const 0])
  let baseB : Stmt := .assign "B" [.free j, .iterAt l 0] (raRhs "X0" [.axis j])
  let recA : Stmt := .assign "A" [.free j, .iterNext l] (raRhs "A" [.axis j, .axis l])
  let recB : Stmt := .assign "B" [.free j, .iterNext l]
    { body := { terms := [{ factors := [.read "B" [.axis j, .axis l]] }, { factors := [.read "A" [.axis j, .axis l]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "A" [l] [baseA, baseBReadsA] [recA, recB] false) with
  | .error (.stateReadInBaseBlock "A" 1 "A") => pure ()
  | .error e => throwError s!"shape 10 A-before-B: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match evalScanF64 [] env sizes (.scan "A" [l] [baseBReadsA, baseA] [recA, recB] false) with
  | .error (.stateReadInBaseBlock "A" 0 "A") => pure ()
  | .error e => throwError s!"shape 10 B-before-A: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- ACCEPT neighbour: independent bases (clone, change: `baseBReadsA` -> `baseB`, reads X0).
  match evalScanF64 [] env sizes (.scan "A" [l] [baseA, baseB] [recA, recB] false) with
  | .error e => throwError s!"shape 10 accept: {e}"
  | .ok outs =>
      match outs.find? (·.1 == "A"), outs.find? (·.1 == "B") with
      | some (_, A), some (_, B) =>
          unless DenseTensor.approxEq A (tensorOf [2, 3] [1, 1, 1, 10, 10, 10]) do
            throwError s!"shape 10 accept: A wrong: {repr A.data}"
          unless DenseTensor.approxEq B (tensorOf [2, 3] [1, 2, 3, 10, 20, 30]) do
            throwError s!"shape 10 accept: B wrong: {repr B.data}"
      | _, _ => throwError "shape 10 accept: missing A or B"

-- CHECK ORDER (multi-fault). Each program has TWO faults; the first listed check in
--   `checkScanStructure`'s documented order must win. Scalar-over-`j` state `S` (j = 2, k = 5,
--   L = 3), donor: shape 6/7/8/9/10 fixtures. The scan is named "scn" and its state "S", so a
--   payload that swapped the two strings would fail. Pairs pinned (and ONLY these):
--   (a) shape 6 over 4: two results AND a base pinned at index 1 only.
--   (b) shape 6 over 8: two results, the first of which is 5 wide against a 2-wide base.
--   (c) shape 7 over 6, and 6 over 7: whichever repeat appears first in `recur` order wins.
--   (d) shape 9 over 10: a zero-scale base that also reads the state.
--   (e) shape 10 over 4: a base reading the state AND pinned at index 1 only.
--   (f) shape 4 over 5: two bases both pinned at index 1 (so also overlapping each other).
--   (g) shape 8 over 10: a base reading the state whose extent (2) differs from the result's (5).
--   (h) shape 9 over 8: a zero-scale base against a result of a different extent.
--   (i) `baseMustBeAssign` over shape 6: a non-assign base AND a duplicated result.
run_cmd do
  let j := ax "j" 1; let k := ax "k" 2; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X0" (tensorOf [2] [1, 10])
  let sizes := ((({} : HashMap UID Nat).insert 1 2).insert 2 5).insert 9 3
  let b0 : Stmt := .assign "S" [.free j, .iterAt l 0] (raRhs "X0" [.axis j])
  let b1 : Stmt := .assign "S" [.free j, .iterAt l 1] (raRhs "X0" [.axis j])
  let step : Stmt := .assign "S" [.free j, .iterNext l] (raRhs "S" [.axis j, .axis l])
  let stepK : Stmt := .assign "S" [.free k, .iterNext l] (raRhs "S" [.axis k, .axis l])
  let tS : Stmt := .assign "T" [.free j] (raRhs "S" [.axis j, .axis l])
  let scanOf (b r : List Stmt) := evalScanF64 [] env sizes (.scan "scn" [l] b r false)
  match scanOf [b1] [step, step] with
  | .error (.duplicateStateResult "scn" "S" 0 1) => pure ()
  | .error e => throwError s!"order (a): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf [b0] [stepK, stepK] with
  | .error (.duplicateStateResult "scn" "S" 0 1) => pure ()
  | .error e => throwError s!"order (b): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf [b0] [tS, tS, step, step] with
  | .error (.duplicateScratchProducer "scn" "T" 0 1) => pure ()
  | .error e => throwError s!"order (c) scratch first: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf [b0] [step, step, tS, tS] with
  | .error (.duplicateStateResult "scn" "S" 0 1) => pure ()
  | .error e => throwError s!"order (c) state first: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  let zeroReads : Stmt := .scatter "S" [.affine (.scale 0 j), .iterAt l 0] (raRhs "S" [.axis j, .const 0])
  match scanOf [zeroReads] [step] with
  | .error (.scanWriteRowNotAdmitted "scn" "S" true 0 0) => pure ()
  | .error e => throwError s!"order (d): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  let readsAt1 : Stmt := .assign "S" [.free j, .iterAt l 1] (raRhs "S" [.axis j, .const 0])
  match scanOf [readsAt1] [step] with
  | .error (.stateReadInBaseBlock "scn" 0 "S") => pure ()
  | .error e => throwError s!"order (e): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf [b1, b1] [step] with
  | .error (.baseWriteNotAtBoundary "scn" "S" 0) => pure ()
  | .error e => throwError s!"order (f): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  let readsAt0 : Stmt := .assign "S" [.free j, .iterAt l 0] (raRhs "S" [.axis j, .const 0])
  match scanOf [readsAt0] [stepK] with
  | .error (.inconsistentStateExtent "scn" "S" 0 2 5) => pure ()
  | .error e => throwError s!"order (g): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  let zeroBase : Stmt := .assign "S" [.affine (.scale 0 j), .iterAt l 0] (raRhs "X0" [.axis j])
  match scanOf [zeroBase] [stepK] with
  | .error (.scanWriteRowNotAdmitted "scn" "S" true 0 0) => pure ()
  | .error e => throwError s!"order (h): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf [.recurMorphism "S" l default] [step, step] with
  | .error (.invalidScanNode .baseMustBeAssign) => pure ()
  | .error e => throwError s!"order (i): wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)

-- Strided overlap (shape 5, REJECT). Donor: the S-B 3 even/odd interleave (`S[2*j,0]`/`S[2*j+1,0]`,
--   residue-disjoint, ACCEPTED above); change: the second base is `S[2*j+2,0]`, the same residue at
--   the same scale, so the two bases genuinely overwrite each other's rows. The scan is named "scn"
--   and the state "S": the payload is `(scan, state, first base, second base)`.
run_cmd do
  let j := ax "j" 1; let o := ax "o" 2; let m := ax "m" 3; let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "E" (tensorOf [3] [1, 2, 3])).insert "F" (tensorOf [2] [10, 20])
  -- `S[2*j]` (j = 3) and `S[2*m+2]` (m = 2) are both 6 wide, so only the overlap check can fire.
  let sizes := (((({} : HashMap UID Nat).insert 1 3).insert 2 6).insert 3 2).insert 9 2
  let evenBase : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0] (raRhs "E" [.axis j])
  let shifted : Stmt :=
    .scatter "S" [.affine (.affine 2 [(2, m)]), .iterAt l 0] (raRhs "F" [.axis m])
  let recur : Stmt := .assign "S" [.free o, .iterNext l] (raRhs "S" [.axis o, .axis l])
  match evalScanF64 [] env sizes (.scan "scn" [l] [evenBase, shifted] [recur] false) with
  | .error (.baseWritesOverlap "scn" "S" 0 1) => pure ()
  | .error e => throwError s!"strided overlap: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)

-- Shapes 3 + 11 (reduction-marker agreement). Helper: one statement through `evalPlain`.
private def mkRhs (nm : String) (idx : List IdxExpr) (nl : Nonlin) : RHSExpr :=
  { body := { terms := [{ factors := [.read nm idx] }] }, nonlin := nl }

private def mkPlain (stmt : Stmt) (env : List (String × DenseTensor)) (sizes : List (Nat × Nat)) :
    Except EvalError (String × DenseTensor) :=
  evalPlainF64 [] (HashMap.ofList env) (HashMap.ofList sizes) stmt

-- Shape 3 (marker on a non-axiswise statement). REJECT donor: "f32 entry-guard" is unrelated, so
--   the donor is the NonlinCompileTest `spuriousMarkerPointwise` program, cloned from surface
--   syntax to a hand-built `Stmt`; changes: identity/pointwise/scatter variants. The old reference
--   ignored the marker, so each of these evaluated exactly as its unmarked twin.
run_cmd do
  let i := ax "i" 1; let j := ax "j" 2
  let X := tensorOf [3] [1, -2, 3]
  -- plain identity: `Y[i.] := X[i]`
  match mkPlain (.assign "Y" [.freeNorm i] (mkRhs "X" [.axis i] .identity)) [("X", X)] [(1, 3)] with
  | .error (.unmarkedReductionAxis "Y" 0) => pure ()
  | .error e => throwError s!"shape 3 identity: wrong rejection: {e}"
  | .ok (_, Y) => throwError s!"shape 3 identity: accepted: {repr Y.data}"
  -- plain pointwise: `Y[i.] := relu(X[i])`
  match mkPlain (.assign "Y" [.freeNorm i] (mkRhs "X" [.axis i] (.pointwise .relu))) [("X", X)] [(1, 3)] with
  | .error (.unmarkedReductionAxis "Y" 0) => pure ()
  | .error e => throwError s!"shape 3 pointwise: wrong rejection: {e}"
  | .ok (_, Y) => throwError s!"shape 3 pointwise: accepted: {repr Y.data}"
  -- ACCEPT neighbour (clone, change: pointwise -> axiswise normalize): the marker is the reduction
  --   axis. `Y[i.] := normalize(X[i])` over X = [1,2,3] gives [1/6, 1/3, 1/2].
  match mkPlain (.assign "Y" [.freeNorm i] (mkRhs "X" [.axis i] (.axiswise .normalize none)))
      [("X", tensorOf [3] [1, 2, 3])] [(1, 3)] with
  | .error e => throwError s!"shape 3 accept: {e}"
  | .ok (_, Y) =>
      unless DenseTensor.approxEq Y (tensorOf [3] [1/6, 2/6, 3/6]) do
        throwError s!"shape 3 accept: wrong: {repr Y.data}"
  -- marker position is the index into the WHOLE slot list: `Y[i, j.]` -> 1
  match mkPlain (.assign "Y" [.free i, .freeNorm j] (mkRhs "A" [.axis i, .axis j] .identity))
      [("A", tensorOf [2, 2] [1, 2, 3, 4])] [(1, 2), (2, 2)] with
  | .error (.unmarkedReductionAxis "Y" 1) => pure ()
  | .error e => throwError s!"shape 3 position: wrong rejection: {e}"
  | .ok (_, Y) => throwError s!"shape 3 position: accepted: {repr Y.data}"

-- Shape 11 (two markers on an axiswise statement). REJECT donor: NonlinCompileTest
--   `doubleMarkerAxiswise` (`Y[q., s.] := normalize(A[q, s])`, A = [[1,3],[2,2]]), as a `Stmt`.
--   The old reference reduced along the FIRST marked axis (`q`: columns [1/3,3/5 ; 2/3,2/5]);
--   marking only `s` reduces rows ([1/4,3/4 ; 1/2,1/2]), so the two readings differ.
run_cmd do
  let q := ax "q" 1; let s := ax "s" 2
  let A := tensorOf [2, 2] [1, 3, 2, 2]
  let rhs := mkRhs "A" [.axis q, .axis s] (.axiswise .normalize none)
  match mkPlain (.assign "Y" [.freeNorm q, .freeNorm s] rhs) [("A", A)] [(1, 2), (2, 2)] with
  | .error (.multipleMarkedReductionAxes "Y" 0 1) => pure ()
  | .error e => throwError s!"shape 11: wrong rejection: {e}"
  | .ok (_, Y) => throwError s!"shape 11: accepted: {repr Y.data}"
  -- ACCEPT neighbour (clone, change: drop the marker on q): reduces along s.
  match mkPlain (.assign "Y" [.free q, .freeNorm s] rhs) [("A", A)] [(1, 2), (2, 2)] with
  | .error e => throwError s!"shape 11 accept: {e}"
  | .ok (_, Y) =>
      unless DenseTensor.approxEq Y (tensorOf [2, 2] [0.25, 0.75, 0.5, 0.5]) do
        throwError s!"shape 11 accept: wrong: {repr Y.data}"

-- Shape 3 through the SCATTER arms (the audit finding): `evalPlain`'s scatter arm and the scan-local
--   scatter arm never call `resolveNonlin`, so a check there alone is blind. REJECT donor: the
--   "upsample" fixture in ScatterTest (`Out[2*i, 2*j] := X[i,j]`), changed: slot 1 is `.freeNorm j`
--   (`Out[2*i, j.] := X[i,j]`, one affine slot + one marked free slot).
run_cmd do
  let i := ax "i" 1; let j := ax "j" 2
  let X := tensorOf [2, 2] [1, 2, 3, 4]
  let rhs := mkRhs "X" [.axis i, .axis j] .identity
  match mkPlain (.scatter "Out" [.affine (.scale 2 i), .freeNorm j] rhs) [("X", X)] [(1, 2), (2, 2)] with
  | .error (.unmarkedReductionAxis "Out" 1) => pure ()
  | .error e => throwError s!"shape 3 scatter: wrong rejection: {e}"
  | .ok (_, Out) => throwError s!"shape 3 scatter: accepted: {repr Out.data}"
  -- ACCEPT neighbour (clone, change: `.freeNorm j` -> `.free j`).
  match mkPlain (.scatter "Out" [.affine (.scale 2 i), .free j] rhs) [("X", X)] [(1, 2), (2, 2)] with
  | .error e => throwError s!"shape 3 scatter accept: {e}"
  | .ok (_, Out) =>
      unless Out.shape == [4, 2] && Out.data == #[1, 2, 0, 0, 3, 4, 0, 0] do
        throwError s!"shape 3 scatter accept: wrong: {Out.shape} {repr Out.data}"
  -- scan-local scatter arm, called directly (`evalStmtSliceSeeded`): base `S[2*j, k., 0] := X[j,k]`.
  let k := ax "k" 3; let l := ax "l" 9
  let seed : HashMap UID Int := ({} : HashMap UID Int).insert 9 0
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" X
  let sizes := ((({} : HashMap UID Nat).insert 2 2).insert 3 2).insert 9 3
  let sc (m : LHSSlot) : Stmt :=
    .scatter "S" [.affine (.scale 2 j), m, .iterAt l 0] (mkRhs "X" [.axis j, .axis k] .identity)
  match evalStmtSliceSeededF64 [] env sizes seed (sc (.freeNorm k)) with
  | .error (.unmarkedReductionAxis "S" 1) => pure ()
  | .error e => throwError s!"shape 3 scan scatter: wrong rejection: {e}"
  | .ok (_, t) => throwError s!"shape 3 scan scatter: accepted: {repr t.data}"
  match evalStmtSliceSeededF64 [] env sizes seed (sc (.free k)) with
  | .error e => throwError s!"shape 3 scan scatter accept: {e}"
  | .ok _ => pure ()

-- Shapes 3 + 11 inside a scan (scan-local assigns), the realistic trigger: a softmax scan whose BASE
--   carries a stray marker. REJECT donor: "LINEAR scan" (`S[j,0] := X[j]`, X = [1,10], L = 3 ... ),
--   changed: base slot `.free j` -> `.freeNorm j` (`S[j.,0] := X0[j]`), and separately a step
--   with two markers. ACCEPT neighbour: the unmarked base, and a step marked once.
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X0" (tensorOf [2] [1, 10])
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let base (m : LHSSlot) : Stmt := .assign "S" [m, .iterAt l 0] (raRhs "X0" [.axis j])
  let step (m : LHSSlot) (nl : Nonlin) : Stmt :=
    .assign "S" [m, .iterNext l] (mkRhs "S" [.axis j, .axis l] nl)
  let soft := Nonlin.axiswise .softmax none
  let scanOf (b r : Stmt) := evalScanF64 [] env sizes (.scan "S" [l] [b] [r] false)
  match scanOf (base (.freeNorm j)) (step (.free j) .identity) with
  | .error (.unmarkedReductionAxis "S" 0) => pure ()
  | .error e => throwError s!"shape 3 scan base: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf (base (.free j)) (step (.freeNorm j) (.pointwise .relu)) with
  | .error (.unmarkedReductionAxis "S" 0) => pure ()
  | .error e => throwError s!"shape 3 scan step: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match scanOf (base (.free j)) (step (.free j) .identity) with
  | .error e => throwError s!"shape 3 scan accept (unmarked): {e}"
  | .ok _ => pure ()
  match scanOf (base (.free j)) (step (.freeNorm j) soft) with
  | .error e => throwError s!"shape 3 scan accept (softmax step): {e}"
  | .ok _ => pure ()
  -- two markers on one scan step: both slots are retained axes (`S[p., j., l+1]`)
  let p := ax "p" 4
  let env2 := env.insert "X1" (tensorOf [2, 2] [1, 2, 3, 4])
  let sizes2 := sizes.insert 4 2
  let base2 : Stmt := .assign "S" [.free p, .free j, .iterAt l 0] (raRhs "X1" [.axis p, .axis j])
  let step2 (m1 m2 : LHSSlot) : Stmt :=
    .assign "S" [m1, m2, .iterNext l] (mkRhs "S" [.axis p, .axis j, .axis l] soft)
  match evalScanF64 [] env2 sizes2 (.scan "S" [l] [base2] [step2 (.freeNorm p) (.freeNorm j)] false) with
  | .error (.multipleMarkedReductionAxes "S" 0 1) => pure ()
  | .error e => throwError s!"shape 11 scan: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  match evalScanF64 [] env2 sizes2 (.scan "S" [l] [base2] [step2 (.free p) (.freeNorm j)] false) with
  | .error e => throwError s!"shape 11 scan accept: {e}"
  | .ok _ => pure ()

-- Shape 1 (top-level max/min scatter: unwritten cells are the sort's 0_K, not `0`). Formerly a REJECT
--   (`scatterFillNotIdentity`); S3b T3 flips it to a VALUE test. Donor: ScatterTest
--   "upsample"/"4g regression" scatter, here as an `evalPlain` `.scatter` statement
--   `Out[2*i] := maxreduce(X[i])`, X = [-1,-2,-3]. The old reference filled the gaps with 0
--   ([-1,0,-2,0,-3,0]); now they are -inf (max-plus) / +inf (min-plus). The min twin uses the
--   negated data X = [1,2,3].
run_cmd do
  let i := ax "i" 1
  let X := tensorOf [3] [-1, -2, -3]
  let Xn := tensorOf [3] [1, 2, 3]
  let ninf : Float := -1.0 / 0.0
  let pinf : Float := 1.0 / 0.0
  let rhsAgg (agg : AggOp) : RHSExpr := { mkRhs "X" [.axis i] .identity with agg := agg }
  let stmtAgg (agg : AggOp) : Stmt := .scatter "Out" [.affine (.scale 2 i)] (rhsAgg agg)
  match mkPlain (stmtAgg .max) [("X", X)] [(1, 3)] with
  | .error e => throwError s!"shape 1 max: {e}"
  | .ok (_, Out) =>
      unless Out.data == #[-1, ninf, -2, ninf, -3, ninf] do throwError s!"shape 1 max: {repr Out.data}"
  match mkPlain (stmtAgg .min) [("X", Xn)] [(1, 3)] with
  | .error e => throwError s!"shape 1 min: {e}"
  | .ok (_, Out) =>
      unless Out.data == #[1, pinf, 2, pinf, 3, pinf] do throwError s!"shape 1 min: {repr Out.data}"
  -- ACCEPT neighbour (clone, change: agg .max -> .sum): a sum scatter's identity IS the fill 0.
  match mkPlain (stmtAgg .sum) [("X", X)] [(1, 3)] with
  | .error e => throwError s!"shape 1 accept (sum): {e}"
  | .ok (_, Out) =>
      unless Out.data == #[-1, 0, -2, 0, -3, 0] do throwError s!"shape 1 accept (sum): {repr Out.data}"

-- Shape 1, the `+`-joined two-term max (no gap cells: the terms cover every output cell). Formerly a
--   REJECT; now a VALUE test. Donor: ScatterTest '4g regression' (A = [1,5,2], B = [10,-1,-1],
--   `Out[i] := A[i] + B[i]` with agg .max, per-position max [10,5,2]). The min twin uses the
--   negated data (A = [-1,-5,-2], B = [-10,1,1]): per-position min [-10,-5,-2].
--   The same scan-LOCAL scatter stays accepted (below).
run_cmd do
  let i := ax "i" 1
  let env := [("A", tensorOf [3] [1, 5, 2]), ("B", tensorOf [3] [10, -1, -1])]
  let envn := [("A", tensorOf [3] [-1, -5, -2]), ("B", tensorOf [3] [-10, 1, 1])]
  let rhsOf (agg : AggOp) : RHSExpr :=
    { body := { terms := [{ factors := [.read "A" [.axis i]] }, { factors := [.read "B" [.axis i]] }] }
      nonlin := .identity, agg := agg }
  match mkPlain (.scatter "Out" [.affine (.axis i)] (rhsOf .max)) env [(1, 3)] with
  | .error e => throwError s!"shape 1 joined max: {e}"
  | .ok (_, Out) => unless Out.data == #[10, 5, 2] do throwError s!"shape 1 joined max: {repr Out.data}"
  match mkPlain (.scatter "Out" [.affine (.axis i)] (rhsOf .min)) envn [(1, 3)] with
  | .error e => throwError s!"shape 1 joined min: {e}"
  | .ok (_, Out) => unless Out.data == #[-10, -5, -2] do throwError s!"shape 1 joined min: {repr Out.data}"
  -- ACCEPT: the SCAN-LOCAL max-reduce scatter (the checked path accepts it; the check is not in
  --   `evalScatter` nor in the scan arm): slice `S[2*j, 0]` with agg .max over X = [3, 7].
  let j := ax "j" 2; let l := ax "l" 9
  let seed : HashMap UID Int := ({} : HashMap UID Int).insert 9 0
  let senv : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" (tensorOf [2] [3, 7])
  let ssizes := (({} : HashMap UID Nat).insert 2 2).insert 9 3
  let sstmt : Stmt := .scatter "S" [.affine (.scale 2 j), .iterAt l 0]
    { mkRhs "X" [.axis j] .identity with agg := .max }
  match evalStmtSliceSeededF64 [] senv ssizes seed sstmt with
  | .error e => throwError s!"shape 1 scan-local max scatter: {e}"
  | .ok (_, t) =>
      unless t.data == #[3, 7] do throwError s!"shape 1 scan-local max scatter: {repr t.data}"
  -- ACCEPT: a plain max over a CONTRACTION axis (not a scatter): `Y[q] := maxreduce(A[q, r])`.
  let q := ax "q" 3; let r := ax "r" 4
  match mkPlain (.assign "Y" [.free q] { mkRhs "A" [.axis q, .axis r] .identity with agg := .max })
      [("A", tensorOf [2, 2] [1, 9, 4, 2])] [(3, 2), (4, 2)] with
  | .error e => throwError s!"shape 1 accept (plain max): {e}"
  | .ok (_, Y) => unless Y.data == #[9, 4] do throwError s!"shape 1 accept (plain max): {repr Y.data}"

-- Shape 2 (top-level scatter into a `predicate` destination). `evalScatter` took no declarations,
--   so it always ran the real (×, Σ) algebra and left {0,1}. Donor: the CompileTest
--   CompileTest program `predicate Out(i); Out[2*i] := E[i] + E[i]`, E = [1,0,1] (the checked path
--   now runs it too, see `BoolDestScatterTest`; this is the reference's own semantics).
--   The two readings differ: real sum doubles to [2,0,0,0,2,0]; Boolean ∃ keeps [1,0,0,0,1,0].
private def mkPlainD (decls : List Decl) (stmt : Stmt) (env : List (String × DenseTensor))
    (sizes : List (Nat × Nat)) : Except EvalError (String × DenseTensor) :=
  evalPlainF64 decls (HashMap.ofList env) (HashMap.ofList sizes) stmt

run_cmd do
  let i := ax "i" 1
  let E := tensorOf [3] [1, 0, 1]
  let rhs : RHSExpr :=
    { body := { terms := [{ factors := [.read "E" [.axis i]] }, { factors := [.read "E" [.axis i]] }] }
      nonlin := .identity }
  let st : Stmt := .scatter "Out" [.affine (.scale 2 i)] rhs
  match mkPlainD [.predicate "Out" [i]] st [("E", E)] [(1, 3)] with
  | .error e => throwError s!"shape 2 predicate: {e}"
  | .ok (_, Out) =>
      unless Out.shape == [6] && Out.data == #[1, 0, 0, 0, 1, 0] do
        throwError s!"shape 2 predicate: {Out.shape} {repr Out.data}"
  -- ACCEPT neighbour / contrast (clone, change: declaration `predicate` -> `tensor`): a real
  --   destination still sums, so the dtype is what changed the answer.
  match mkPlainD [.typedTensor .f64 "Out" [i]] st [("E", E)] [(1, 3)] with
  | .error e => throwError s!"shape 2 real twin: {e}"
  | .ok (_, Out) =>
      unless Out.data == #[2, 0, 0, 0, 2, 0] do throwError s!"shape 2 real twin: {repr Out.data}"
  -- The `.sum` COLLISION policy into a predicate: `Out[0] := E[i]` folds three writes (1,0,1).
  --   Real fold gives 2; the Boolean destination folds with ∃ and stays 1.
  let collide (decls : List Decl) :=
    mkPlainD decls (.scatter "Out" [.affine (.const 0)]
      { body := { terms := [{ factors := [.read "E" [.axis i]] }] }, nonlin := .identity }) [("E", E)] [(1, 3)]
  match collide [.predicate "Out" [i]] with
  | .error e => throwError s!"shape 2 collide predicate: {e}"
  | .ok (_, Out) => unless Out.data == #[1] do throwError s!"shape 2 collide predicate: {repr Out.data}"
  match collide [] with
  | .error e => throwError s!"shape 2 collide real: {e}"
  | .ok (_, Out) => unless Out.data == #[2] do throwError s!"shape 2 collide real: {repr Out.data}"

-- Shape 2, the diagonal shape the Boolean path was always meant for: `predicate Eye(i,j);
--   Eye[i,i] := V[i]`, V = [1,1,1] is still the identity matrix (unchanged by the fix).
run_cmd do
  let i := ax "i" 1; let j := ax "j" 2
  let V := tensorOf [3] [1, 1, 1]
  let st : Stmt := .scatter "Eye" [.free i, .free i]
    { body := { terms := [{ factors := [.read "V" [.axis i]] }] }, nonlin := .identity }
  match mkPlainD [.predicate "Eye" [i, j]] st [("V", V)] [(1, 3)] with
  | .error e => throwError s!"shape 2 eye: {e}"
  | .ok (_, Eye) =>
      unless Eye.shape == [3, 3] && Eye.data == #[1, 0, 0, 0, 1, 0, 0, 0, 1] do
        throwError s!"shape 2 eye: {Eye.shape} {repr Eye.data}"

-- S3b-ii T3a (D1, reference side): a `real -> bool` read coerces (stored != 0) in a scan too. Both
-- fixtures read the real tensor {0.25, 0.75, 0, NaN, -2} into a `predicate` state `S`; `evalScan`
-- reaches `evalAssignDtypedSeeded` for the base and for every step alike.
private def d1ScanReal : DenseTensor := tensorOf [5] [0.25, 0.75, 0, 0.0 / 0.0, -2]
private def d1ScanRun (decls : List Decl) (env : HashMap String DenseTensor) (base recur : Stmt) :
    Except EvalError DenseTensor :=
  let sizes := (({} : HashMap UID Nat).insert 1 5).insert 9 2   -- j↦5, l↦2
  (evalScanF64 decls env sizes (.scan "S" [ax "l" 9] [base] [recur] false)).map fun outs =>
    (outs.find? (·.1 == "S")).elim (tensorOf [0] []) (·.2)
private def d1ScanRhs (fs : List Factor) : RHSExpr :=
  { body := { terms := [{ factors := fs }] }, nonlin := .identity }

-- scan BASE: S[j,0] := X[j] (X real), S[j,l+1] := S[j,l] (a bool read, unchanged)
--   ⇒ S[:,0] = S[:,1] = [1, 1, 0, 1, 1], laid out j-major.
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" d1ScanReal
  let base : Stmt := .assign "S" [.free j, .iterAt l 0] (d1ScanRhs [.read "X" [.axis j]])
  let recur : Stmt := .assign "S" [.free j, .iterNext l] (d1ScanRhs [.read "S" [.axis j, .axis l]])
  match d1ScanRun [.predicate "S" []] env base recur with
  | .error e => throwError s!"D1 scan base: {e}"
  | .ok S => unless S.data == #[1, 1, 1, 1, 0, 0, 1, 1, 1, 1] do
      throwError s!"D1 scan base must coerce a real read: {repr S.data}"

-- scan STEP: the base reads a PREDICATE tensor P (all true, unchanged), the step reads the real Y:
--   S[j,l+1] := S[j,l] · Y[j]  ⇒  S[:,1] = min(1, [Y != 0]) = [1, 1, 0, 1, 1]
--   (uncoerced it would be min(1, Y) = [0.25, 0.75, 0, NaN, -2]).
run_cmd do
  let j := ax "j" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    (({} : HashMap String DenseTensor).insert "P" (tensorOf [5] [1, 1, 1, 1, 1])).insert "Y" d1ScanReal
  let base : Stmt := .assign "S" [.free j, .iterAt l 0] (d1ScanRhs [.read "P" [.axis j]])
  let recur : Stmt := .assign "S" [.free j, .iterNext l]
    (d1ScanRhs [.read "S" [.axis j, .axis l], .read "Y" [.axis j]])
  match d1ScanRun [.predicate "S" [], .predicate "P" []] env base recur with
  | .error e => throwError s!"D1 scan step: {e}"
  | .ok S => unless S.data == #[1, 1, 1, 1, 1, 0, 1, 1, 1, 1] do
      throwError s!"D1 scan step must coerce a real read: {repr S.data}"

-- F3-a: scan-local state writes fold in the STATE's sort (`⊕`) and an out-of-range write is an ERROR.
-- Every program below is HAND-BUILT: the checked scan path refuses these slots (`multiAxisScatterLhs`,
-- `scanWriteRowNotAdmitted`), so only the reference reaches the collision / range behaviour. All
-- values are observed from a real run, never derived. Fixtures (a)-(c) make sum and overwrite differ
-- (none has an out-of-range write, so skip is a distinct reading only in (d)). A CONSTANT slot cannot collide here (its source axis is
-- contracted by the RHS before placement), so the collisions come from a two-axis slot `j+q`.
-- Donors: the S-B 1/2 scatter-in-scan fixtures above (`.scatter "S" [slot, .iterAt l 0]` base plus a
-- dense copy recurrence `S[o,l+1] := S[o,l]`), the shape-1 tropical fixtures (`agg := .max/.min`),
-- and ScanCompileTest `s6NegBiasBase`/`s6NegBase` (negative bias/scale slots).
private def f3Run (env : List (String × DenseTensor)) (sizes : List (Nat × Nat)) (base recur : Stmt) :
    Except EvalError DenseTensor :=
  (evalScanF64 [] (HashMap.ofList env) (HashMap.ofList sizes)
      (.scan "S" [ax "l" 9] [base] [recur] false)).map fun outs =>
    (outs.find? (·.1 == "S")).elim (tensorOf [0] []) (·.2)

private def f3Copy (agg : AggOp) : Stmt :=
  .assign "S" [.free (ax "o" 3), .iterNext (ax "l" 9)]
    { body := { terms := [{ factors := [.read "S" [.axis (ax "o" 3), .axis (ax "l" 9)]] }] },
      nonlin := .identity, agg := agg }

private def f3Base (slot : LHSSlot) (fs : List Factor) (agg : AggOp) : Stmt :=
  .scatter "S" [slot, .iterAt (ax "l" 9) 0]
    { body := { terms := [{ factors := fs }] }, nonlin := .identity, agg := agg }

-- (a) COLLISION SUMS, real. Base `S[j+q, 0] := X[j]` (q a broadcast axis the RHS never reads),
--   X = [1,10,100], j<3, q<2: cell c receives X[j] for every (j,q) with j+q=c, so
--   S[:,0] = [1, 1+10, 10+100, 100] = [1,11,110,100] (rows are cells, columns l=0,1; the copy fills l=1).
--   Overwrite would give [1,10,100,100] (the last write per cell).
run_cmd do
  let j := ax "j" 1; let q := ax "q" 2
  match f3Run [("X", tensorOf [3] [1, 10, 100])] [(1, 3), (2, 2), (3, 4), (9, 2)]
      (f3Base (.affine (.affine 0 [(1, j), (1, q)])) [.read "X" [.axis j]] .sum) (f3Copy .sum) with
  | .error e => throwError s!"F3-a (a): {e}"
  | .ok S =>
      unless S.shape == [4, 2] && S.data == #[1, 1, 11, 11, 110, 110, 100, 100] do
        throwError s!"F3-a (a) collisions must sum: {S.shape} {repr S.data}"

-- (b) MULTI-AXIS slot, two read source axes: `S[j+q, 0] := X[j] · Y[q]`, X = [1,10,100], Y = [3,7]:
--   anti-diagonal sums [1·3, 1·7 + 10·3, 10·7 + 100·3, 100·7] = [3,37,370,700]. Overwrite would give
--   [3,30,300,700] (the last (j,q) per cell).
run_cmd do
  let j := ax "j" 1; let q := ax "q" 2
  match f3Run [("X", tensorOf [3] [1, 10, 100]), ("Y", tensorOf [2] [3, 7])]
      [(1, 3), (2, 2), (3, 4), (9, 2)]
      (f3Base (.affine (.affine 0 [(1, j), (1, q)])) [.read "X" [.axis j], .read "Y" [.axis q]] .sum)
      (f3Copy .sum) with
  | .error e => throwError s!"F3-a (b): {e}"
  | .ok S =>
      unless S.shape == [4, 2] && S.data == #[3, 3, 37, 37, 370, 370, 700, 700] do
        throwError s!"F3-a (b) anti-diagonals must sum: {S.shape} {repr S.data}"

-- (c) TROPICAL twin of (a), with gaps: base `S[2j+2q, 0] := maxreduce(X[j])` (`agg := .max` on the base
--   and the copy), X = [-1,-10,-100], j<3, q<2: cells 0,2,4,6 are written (2 and 4 twice), cells 1,3,5
--   are untouched. Collisions fold with MAX, untouched cells are -inf. A sum fold would give
--   [-1,0,-11,0,-110,0,-100] (observed), overwrite [-1,-inf,-10,-inf,-100,-inf,-100].
--   The min twin uses X = [1,10,100]: collisions fold with MIN, untouched cells are +inf.
run_cmd do
  let j := ax "j" 1; let q := ax "q" 2
  let ninf : Float := -1.0 / 0.0
  let pinf : Float := 1.0 / 0.0
  let slot : LHSSlot := .affine (.affine 0 [(2, j), (2, q)])
  let sizes := [(1, 3), (2, 2), (3, 7), (9, 2)]
  match f3Run [("X", tensorOf [3] [-1, -10, -100])] sizes
      (f3Base slot [.read "X" [.axis j]] .max) (f3Copy .max) with
  | .error e => throwError s!"F3-a (c) max: {e}"
  | .ok S =>
      unless S.shape == [7, 2] &&
          S.data == #[-1, -1, ninf, ninf, -1, -1, ninf, ninf, -10, -10, ninf, ninf, -100, -100] do
        throwError s!"F3-a (c) max collisions must fold with max: {S.shape} {repr S.data}"
  match f3Run [("X", tensorOf [3] [1, 10, 100])] sizes
      (f3Base slot [.read "X" [.axis j]] .min) (f3Copy .min) with
  | .error e => throwError s!"F3-a (c) min: {e}"
  | .ok S =>
      unless S.shape == [7, 2] &&
          S.data == #[1, 1, pinf, pinf, 1, 1, pinf, pinf, 10, 10, pinf, pinf, 100, 100] do
        throwError s!"F3-a (c) min collisions must fold with min: {S.shape} {repr S.data}"

-- (d) OUT OF RANGE IS AN ERROR (it used to be skipped). Donors `s6NegBiasBase` / `s6NegBase`, here as
--   reference scan bases over X = [1,10,100]: `S[j-1, 0]` has extent 2 and its write at j=0 lands on
--   -1; `S[-2*j, 0]` has extent 0 (a non-positive scale) and its write at j=0 lands on 0. Skipping
--   would drop that write and return the rest. ACCEPT neighbour (clone, change: bias -1 -> 0): the
--   same program with the in-range placement `S[j, 0]` is accepted with S = X in both columns.
run_cmd do
  let j := ax "j" 1
  let env := [("X", tensorOf [3] [1, 10, 100])]
  match f3Run env [(1, 3), (3, 2), (9, 2)]
      (f3Base (.affine (.affine (-1) [(1, j)])) [.read "X" [.axis j]] .sum) (f3Copy .sum) with
  | .error (.scatterWriteOutOfRange "S" [-1, 0] [0]) => pure ()
  | .error e => throwError s!"F3-a (d) negative bias: wrong error: {e}"
  | .ok S => throwError s!"F3-a (d) negative bias: expected an error, got {repr S.data}"
  match f3Run env [(1, 3), (3, 0), (9, 2)]
      (f3Base (.affine (.scale (-2) j)) [.read "X" [.axis j]] .sum) (f3Copy .sum) with
  | .error (.scatterWriteOutOfRange "S" [0, 0] [0]) => pure ()
  | .error e => throwError s!"F3-a (d) negative scale: wrong error: {e}"
  | .ok S => throwError s!"F3-a (d) negative scale: expected an error, got {repr S.data}"
  match f3Run env [(1, 3), (3, 3), (9, 2)]
      (f3Base (.affine (.affine 0 [(1, j)])) [.read "X" [.axis j]] .sum) (f3Copy .sum) with
  | .error e => throwError s!"F3-a (d) in-range neighbour: {e}"
  | .ok S =>
      unless S.shape == [3, 2] && S.data == #[1, 1, 10, 10, 100, 100] do
        throwError s!"F3-a (d) in-range neighbour: {S.shape} {repr S.data}"

-- (e) The injective ACCEPT neighbour is NOT duplicated: the S-B 1 / S-B 2 / S-B 3 fixtures above
--   (`.scatter "S" [.affine (.scale 2 j), .iterAt l 0]` etc.) are the unchanged-value guards.

-- (f) RECURRENCE-SITE COLLISION SUMS (the recur call of `writeScanStmtSlice`; (a)-(d) collide only in
--   the BASE). Base `S[o,0] := X[o]`, X = [1,10,100,1000]; recurrence `S[j+q,l+1] := S[j+q,l]`
--   (j<3, q<2, l<3): cell c is written by every (j,q) with j+q=c, i.e. 1,2,2,1 times per step, so each
--   step multiplies S[:,l] by [1,2,2,1]: columns l=1,2 are [1,20,200,1000], [1,40,400,1000]. Overwrite
--   at the recur site would keep [1,10,100,1000] in every column.
run_cmd do
  let j := ax "j" 1; let q := ax "q" 2; let o := ax "o" 3; let l := ax "l" 9
  let slot : IdxExpr := .affine 0 [(1, j), (1, q)]
  let base : Stmt := .assign "S" [.free o, .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis o]] }] }, nonlin := .identity }
  let recur : Stmt := .scatter "S" [.affine slot, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [slot, .axis l]] }] }, nonlin := .identity }
  match f3Run [("X", tensorOf [4] [1, 10, 100, 1000])] [(1, 3), (2, 2), (3, 4), (9, 3)] base recur with
  | .error e => throwError s!"F3-a (f): {e}"
  | .ok S =>
      unless S.shape == [4, 3] &&
          S.data == #[1, 1, 1, 10, 20, 40, 100, 200, 400, 1000, 1000, 1000] do
        throwError s!"F3-a (f) recurrence-site collisions must sum: {S.shape} {repr S.data}"

-- (g) SIGN OF A WRITTEN ZERO, reference vs checked path. `S[j,0] := leakyrelu(X[j])`,
--   `S[j,l+1] := S[j,l]`, j<1, l<2, X = [-5e-324]: `leakyrelu` gives 0.01 * -5e-324, which rounds to
--   -0.0. The checked path COPIES a single write, so S[0,0] keeps the bits 0x8000000000000000; the
--   reference starts the cell at `0_K = +0.0` and `0.0 + -0.0 = +0.0`, so it must copy onto an
--   untouched cell too (`writeScanStmtSlice`), else the two backends differ by one sign bit. The
--   comparison is on `Float.toBits` (`==` and `approxEq` equate the two zeros). Bits are observed.
open LeanNCD.Eval.Plan in
run_cmd do
  let j := ax "j" 1; let l : AxisSpec := ⟨"l", 9, .nat⟩
  let base : Stmt := .assign "S" [.free j, .iterAt l 0]
    { body := { terms := [{ factors := [.read "X" [.axis j]] }] }, nonlin := .pointwise .leakyrelu }
  let recur : Stmt := .assign "S" [.free j, .iterNext l]
    { body := { terms := [{ factors := [.read "S" [.axis j, .axis l]] }] }, nonlin := .identity }
  let sched0 : ScheduledProgram :=
    { decls := [.iter l 2, .axis j (some 1)], stmts := [.scan "S" [l] [base] [recur] false]
    , env := {}, extNames := {"X"}, explicitSizes := {} }
  let sched : ScheduledProgram :=
    { sched0 with decls := LeanNCD.Eval.ExplicitF64.explicitF64Decls sched0.decls (sched0.stmts.flatMap ScanStmt.sourceStmts) }
  let inputs : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "X" (tensorOf [1] [-5e-324])
  let bitsOf (t : DenseTensor) : List UInt64 := t.data.toList.map Float.toBits
  let negZero : UInt64 := 0x8000000000000000
  let ref ← match evalScheduled sched inputs with
    | .error _ => throwError "F3-a (g): reference evalScheduled failed"
    | .ok report => match report.env["S"]? with
        | some t => pure t | none => throwError "F3-a (g): reference produced no S"
  let chk ← match prepareEvalPlan sched (InputSignature.ofDenseInputs inputs) with
    | .error _ => throwError "F3-a (g): the checked path refused the program"
    | .ok p => match runPreparedDense p inputs with
        | .error _ => throwError "F3-a (g): the checked run failed"
        | .ok report => match report.env["S"]? with
            | some t => pure t | none => throwError "F3-a (g): checked produced no S"
  unless ref.shape == [1, 2] && chk.shape == [1, 2] do
    throwError s!"F3-a (g) shapes: {ref.shape} {chk.shape}"
  unless bitsOf chk == [negZero, 0] do
    throwError s!"F3-a (g) checked bits: {bitsOf chk}"
  unless bitsOf ref == bitsOf chk do
    throwError s!"F3-a (g) the reference must be bit-identical to the checked path: {bitsOf ref} vs {bitsOf chk}"

/-! ### Reference-alignment: a plain read of a scan state pinned out of range on an advancing dimension

Twins of the checked-plan fixtures in `ScanCompileTest` (`plainReadAfterScans`, `plainReadAfterCoupled`,
whose doc states the geometry): a plain statement reading a scan state at a literal outside
`[0, extent)` on an ADVANCING dimension names a history slot that does not exist, so the reference
rejects it exactly where `prepareEvalPlan` does (`plainStatePinOutOfRange`). Free, shifted and
non-advancing-dimension reads keep the zero-pad. Each REJECT is pinned on both backends at once. -/

/-- The reference's outcome for `sched` against `ScanCompileTest`'s explicit-f64 declarations. -/
private def refPlain (sched : ScheduledProgram) (inputs : HashMap String DenseTensor) :
    Except EvalFailure EvalReport :=
  evalScheduled (Plan.ScanCompileTest.explicitF64Sched sched) inputs

/-- A REJECT row: the reference raises the wanted `EvalError` AND the checked plan the wanted cause. -/
private def rejectedOnBoth (what : String) (ref : Except EvalFailure EvalReport)
    (chk : Option Plan.PlanCompileCause) (wantRef : EvalError → Bool)
    (wantChk : Plan.PlanCompileCause) : Except String Unit :=
  match ref with
  | .ok _ => .error s!"{what}: the reference accepted a pinned out-of-range state read"
  | .error f =>
      if !wantRef f.error then .error s!"{what}: wrong reference rejection: {f.error}"
      else if chk != some wantChk then .error s!"{what}: the checked plan disagrees"
      else .ok ()

private def pinnedStateReadRejects : Except String Unit := do
  let one (lhs : List LHSSlot) (f : Factor) :=
    (refPlain (Plan.ScanCompileTest.plainReadAfterScans lhs f) Plan.ScanCompileTest.rejInputs,
     Plan.ScanCompileTest.plainReadAfterScansCause lhs f)
  let coupled (lhs : List LHSSlot) (f : Factor) :=
    (refPlain (Plan.ScanCompileTest.plainReadAfterCoupled lhs f) Plan.ScanCompileTest.coupledInputs,
     Plan.ScanCompileTest.plainReadAfterCoupledCause lhs f)
  -- one-axis state `S`, extent 3: pinned at the extent, pinned negative, through a unary factor.
  let (r, c) := one [] (.read "S" [.const 3])
  rejectedOnBoth "S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := one [] (.read "S" [.const (-1)])
  rejectedOnBoth "S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  let (r, c) := one [] (.unaryFn .exp "S" [.const 3])
  rejectedOnBoth "exp S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  -- the same read through a top-level scatter (`Y[2l] += S[k] * X[l]`): both backends check it.
  let scat (k : Int) :=
    (refPlain (Plan.ScanCompileTest.scatterReadAfterScans k) Plan.ScanCompileTest.rejInputs,
     Plan.ScanCompileTest.scatterReadAfterScansCause k)
  let (r, c) := scat 3
  rejectedOnBoth "scatter S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := scat (-1)
  rejectedOnBoth "scatter S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  -- two-axis state `G` (dims `(r, j, c)`, advancing 0 and 2), each advancing dim on its own.
  let (r, c) := coupled [.free Plan.ScanCompileTest.axJ]
    (.read "G" [.const 3, .axis Plan.ScanCompileTest.axJ, .const 2])
  rejectedOnBoth "G[3,j,2]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
  let (r, c) := coupled [.free Plan.ScanCompileTest.axJ]
    (.read "G" [.const 0, .axis Plan.ScanCompileTest.axJ, .const 3])
  rejectedOnBoth "G[0,j,3]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 2 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 3 3))

run_cmd do
  match pinnedStateReadRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- A LATER scan's base or step block reading an earlier scan's state `S` at a pinned out-of-range
-- literal is the same error on both backends (`laterScanReadsState`, third statement `T`; the
-- reference names the block statement's lhs `T` as the offender).
private def laterScanReadRejects : Except String Unit := do
  let one (inBase : Bool) (f : Factor) :=
    (refPlain (Plan.ScanCompileTest.laterScanReadsState inBase f) Plan.ScanCompileTest.rejInputs,
     Plan.ScanCompileTest.laterScanReadCause inBase f)
  let (r, c) := one true (.read "S" [.const 3])
  rejectedOnBoth "base S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 3 3))
  let (r, c) := one true (.read "S" [.const (-1)])
  rejectedOnBoth "base S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 0 0 (-1) 3))
  let (r, c) := one false (.read "S" [.const 3])
  rejectedOnBoth "step S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 3 3))
  let (r, c) := one false (.read "S" [.const (-1)])
  rejectedOnBoth "step S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "T" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 0 1 0 (-1) 3))

run_cmd do
  match laterScanReadRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- ACCEPT neighbours for a later scan's block: pinned in range reads `S`'s own slot (`S0 = 1`, so
-- the pad `0` and the slot value differ), and a shifted step read still zero-pads at `l = 0`.
run_cmd do
  let ax := Plan.ScanCompileTest.axL
  let run (inBase : Bool) (f : Factor) :=
    match refPlain (Plan.ScanCompileTest.laterScanReadsState inBase f) Plan.ScanCompileTest.rejInputs with
    | .error e => throwError s!"later scan read: {e.error}"
    | .ok rep => match rep.env["S"]?, rep.env["T"]? with
        | some S, some T => pure (S, T)
        | _, _ => throwError "later scan read: no S or T in the report"
  let (S, T) ← run true (.read "S" [.const 2])
  unless S.data[2]! != 0 && T.shape == [3] && T.data == #[S.data[2]!, S.data[2]!, S.data[2]!] do
    throwError s!"base S[2] must read S's last slot: S {repr S.data}, T {repr T.data}"
  let (S, T) ← run false (.read "S" [.const 2])
  unless S.data[2]! != 0 && T.data == #[1.0, S.data[2]!, S.data[2]! * S.data[2]!] do
    throwError s!"step S[2] must read S's last slot: S {repr S.data}, T {repr T.data}"
  let (_, T) ← run false (.read "S" [.shift ax (-1)])
  unless T.data == #[1.0, 0.0, 0.0] do
    throwError s!"step S[l-1] must zero-pad at l = 0: T {repr T.data}"
  let (S, T) ← run false (.read "S" [.axis ax])
  unless T.data == #[1.0, S.data[0]!, S.data[0]! * S.data[1]!] do
    throwError s!"step S[l] must read S slice by slice: S {repr S.data}, T {repr T.data}"

-- ACCEPT neighbours, one-axis state `S`. A pin at the last slot reads `S`'s own slice; a free read
-- is the whole state; `l - 1` at `l = 0` and `l + 1` at `l = 2` still zero-pad (the pad is `0`).
run_cmd do
  let run (lhs : List LHSSlot) (f : Factor) :=
    refPlain (Plan.ScanCompileTest.plainReadAfterScans lhs f) Plan.ScanCompileTest.rejInputs
  let ax := Plan.ScanCompileTest.axL
  let outs (what : String) (lhs : List LHSSlot) (f : Factor) : Except String (DenseTensor × DenseTensor) :=
    match run lhs f with
    | .error e => .error s!"{what}: {e.error}"
    | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
        | some S, some Y => .ok (S, Y)
        | _, _ => .error s!"{what}: no S or Y in the report"
  let fail (m : String) : Lean.Elab.Command.CommandElabM Unit := throwError m
  match outs "S[2]" [] (.read "S" [.const 2]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless S.shape == [3] && Y.data == #[S.data[2]!] do
        fail s!"S[2] must read S's own last slot: S {repr S.data}, Y {repr Y.data}"
  match outs "S[l]" [.free ax] (.read "S" [.axis ax]) with
  | .error m => fail m
  | .ok (S, Y) => unless Y.data == S.data do fail s!"S[l] must equal S: {repr S.data} vs {repr Y.data}"
  match outs "S[l-1]" [.free ax] (.read "S" [.shift ax (-1)]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless Y.data == #[(0 : Float), S.data[0]!, S.data[1]!] do
        fail s!"S[l-1] must zero-pad at l = 0: S {repr S.data}, Y {repr Y.data}"
  match outs "S[l+1]" [.free ax] (.read "S" [.shift ax 1]) with
  | .error m => fail m
  | .ok (S, Y) =>
      unless Y.data == #[S.data[1]!, S.data[2]!, (0 : Float)] do
        fail s!"S[l+1] must zero-pad at l = 2: S {repr S.data}, Y {repr Y.data}"

-- ACCEPT neighbour through a scatter: `Y[2l] += S[2] * X[l]` reads `S`'s own last slot, so
-- `Y[2l] = S[2] * X[l]` (X = [1, 2, 3]) and the odd destination slots stay zero (extent 6).
run_cmd do
  match refPlain (Plan.ScanCompileTest.scatterReadAfterScans 2) Plan.ScanCompileTest.rejInputs with
  | .error e => throwError s!"scatter S[2]: {e.error}"
  | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
      | some S, some Y =>
          unless Y.data == #[S.data[2]! * 1.0, 0.0, S.data[2]! * 2.0, 0.0, S.data[2]! * 3.0, 0.0] do
            throwError s!"scatter S[2] must read S's own last slot: S {repr S.data}, Y {repr Y.data}"
      | _, _ => throwError "scatter S[2]: no S or Y in the report"

-- ACCEPT neighbours, two-axis state `G`: in range on both advancing dims reads the state's slice;
-- an out-of-range pin on the NON-advancing dimension `j` (extent 2, pinned at 5) zero-pads.
run_cmd do
  let axR := Plan.ScanCompileTest.axR; let axC := Plan.ScanCompileTest.axC
  let axJ := Plan.ScanCompileTest.axJ
  let run (lhs : List LHSSlot) (f : Factor) :=
    refPlain (Plan.ScanCompileTest.plainReadAfterCoupled lhs f) Plan.ScanCompileTest.coupledInputs
  match run [.free axJ] (.read "G" [.const 2, .axis axJ, .const 2]) with
  | .error e => throwError s!"G[2,j,2]: {e.error}"
  | .ok rep => match rep.env["G"]?, rep.env["Y"]? with
      | some G, some Y =>
          unless G.shape == [3, 2, 3] && Y.data == #[G.data[14]!, G.data[17]!] do
            throwError s!"G[2,j,2] must read G's slice: G {repr G.data}, Y {repr Y.data}"
      | _, _ => throwError "G[2,j,2]: no G or Y in the report"
  match run [.free axR, .free axC] (.read "G" [.axis axR, .const 5, .axis axC]) with
  | .error e => throwError s!"G[r,5,c]: a non-advancing pin must keep the zero-pad, got {e.error}"
  | .ok rep => match rep.env["Y"]? with
      | some Y => unless Y.data == Array.replicate 9 (0 : Float) do
          throwError s!"G[r,5,c] must read zeros: {repr Y.data}"
      | none => throwError "G[r,5,c]: no Y in the report"

-- The offending read in a later TERM (`Y[l] := X[l] + S[k]`) is the same error on both backends,
-- and the checked plan reports term 1. Each REJECT row asserts both backends on the SAME schedule.
private def laterTermReadRejects : Except String Unit := do
  let one (k : Int) :=
    (refPlain (Plan.ScanCompileTest.twoTermReadAfterScans k) Plan.ScanCompileTest.rejInputs,
     Plan.ScanCompileTest.twoTermReadAfterScansCause k)
  let (r, c) := one 3
  rejectedOnBoth "X[l] + S[3]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 3 3))
  let (r, c) := one (-1)
  rejectedOnBoth "X[l] + S[-1]" r c
    (fun | .plainStatePinOutOfRange "S" "Y" 0 (-1) 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "S" 2 1 0 0 (-1) 3))

-- Two advancing dims of one state with DIFFERENT extents (`coupledSched4`: `G` is `[3, 2, 4]`):
-- each is checked against its own extent, on both backends.
private def mixedExtentRejects : Except String Unit := do
  let coupled (f : Factor) :=
    (refPlain (Plan.ScanCompileTest.plainReadAfterCoupled4 [.free Plan.ScanCompileTest.axJ] f)
       Plan.ScanCompileTest.coupledInputs,
     Plan.ScanCompileTest.plainReadAfterCoupled4Cause [.free Plan.ScanCompileTest.axJ] f)
  let (r, c) := coupled (.read "G" [.const 3, .axis Plan.ScanCompileTest.axJ, .const 0])
  rejectedOnBoth "G4[3,j,0]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 0 3 3 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 0 3 3))
  let (r, c) := coupled (.read "G" [.const 1, .axis Plan.ScanCompileTest.axJ, .const 4])
  rejectedOnBoth "G4[1,j,4]" r c
    (fun | .plainStatePinOutOfRange "G" "Y" 2 4 4 => true | _ => false)
    (.scan (.plainStatePinOutOfRange "G" 1 0 0 2 4 4))

run_cmd do
  match laterTermReadRejects with
  | .error m => throwError m
  | .ok () => pure ()
  match mixedExtentRejects with
  | .error m => throwError m
  | .ok () => pure ()

-- ACCEPT neighbours: the later-term read at the last slot is `X[l] + S[2]` slice-wise; `G[0,j,3]`
-- is out of range of dim 0 (extent 3) but in range of dim 2 (extent 4), so it reads G's slice
-- (flat index `r*8 + j*4 + c`: 3 and 7; both are 0 here, the observed diagonal state leaves column
-- `c = 3` of row `r = 0` unwritten, so acceptance, not the value, is the pin); an out-of-range pin on an INPUT (`X[9]`) or on an earlier
-- plain statement's destination (`Z[9]`) keeps the zero-pad, so `Y[l] = pad * X[l] = 0`.
run_cmd do
  match refPlain (Plan.ScanCompileTest.twoTermReadAfterScans 2) Plan.ScanCompileTest.rejInputs with
  | .error e => throwError s!"X[l] + S[2]: {e.error}"
  | .ok rep => match rep.env["S"]?, rep.env["Y"]? with
      | some S, some Y =>
          unless S.data[2]! != 0 && Y.data == #[1.0 + S.data[2]!, 2.0 + S.data[2]!, 3.0 + S.data[2]!] do
            throwError s!"X[l] + S[2] must be X + S's last slot: S {repr S.data}, Y {repr Y.data}"
      | _, _ => throwError "X[l] + S[2]: no S or Y in the report"
  match refPlain (Plan.ScanCompileTest.plainReadAfterCoupled4 [.free Plan.ScanCompileTest.axJ]
      (.read "G" [.const 0, .axis Plan.ScanCompileTest.axJ, .const 3])) Plan.ScanCompileTest.coupledInputs with
  | .error e => throwError s!"G4[0,j,3]: {e.error}"
  | .ok rep => match rep.env["G"]?, rep.env["Y"]? with
      | some G, some Y =>
          unless G.shape == [3, 2, 4] && Y.shape == [2] && Y.data == #[G.data[3]!, G.data[7]!] do
            throwError s!"G4[0,j,3] must read G's slice: G {repr G.data}, Y {repr Y.data}"
      | _, _ => throwError "G4[0,j,3]: no G or Y in the report"
  for viaPlainDest in [false, true] do
    match refPlain (Plan.ScanCompileTest.nonStateReadAfterScans viaPlainDest)
        Plan.ScanCompileTest.rejInputs with
    | .error e => throwError s!"non-state pinned read (plain dest {viaPlainDest}): {e.error}"
    | .ok rep => match rep.env["Y"]? with
        | some Y => unless Y.shape == [3] && Y.data == #[0.0, 0.0, 0.0] do
            throwError s!"non-state pinned read (plain dest {viaPlainDest}) must zero-pad: {repr Y.data}"
        | none => throwError s!"non-state pinned read (plain dest {viaPlainDest}): no Y"

-- A `.free`/`.freeNorm` slot on an axis the reference SEEDS for that statement (a base's own
-- `.iterAt` pins, any iteration axis of a step) is refused with `scanSeededAxisAsOutput`. Before the
-- guard the reference dropped the slot and wrote at the seed coordinate: it accepted these programs
-- (the checked plan refuses them in `compileScan` Phase 1) and returned silently wrong values for
-- some, e.g. an identity scratch `T[l, j] := S[l, j]` (P2) and the source-reachable
-- `S[j, 0, l] := X[j, l]; S[j., l+1, l] := softmax(where l ≤ 0)(S[j, l, l])` (SRC; the hand-built
-- mirror below writes `.axiswise .normalize` where the source program writes `softmax`; the
-- source-text `tlprog!` version of SRC is pinned through the reference in `Plan/ScanCompileTest.lean`,
-- `seededSrcCheck`). Axis uids:
-- `l` = 9 (size 3), `j` = 1 (size 2), `k` = 2 (size 2).
run_cmd do
  let j := ax "j" 1; let k := ax "k" 2; let l := ax "l" 9
  let envX : HashMap String DenseTensor := ({} : HashMap String DenseTensor).insert "X" (tensorOf [2] [1, 3])
  let envXL : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "X" (tensorOf [2, 3] [1, 3, 5, 2, 4, 6])
  let sizes := (((({} : HashMap UID Nat).insert 1 2).insert 2 2).insert 9 3)
  let rhs (nm : String) (idx : List IdxExpr) (nl : Nonlin) : RHSExpr :=
    { body := { terms := [{ factors := [.read nm idx] }] }, nonlin := nl }
  let maskL : BoolExpr := .rel .le (.embed (.axis l)) (.embed (.const 0))
  let baseS : Stmt := .assign "S" [.iterAt l 0, .free j] (rhs "X" [.axis j] .identity)
  let stepS : Stmt := .assign "S" [.iterNext l, .free j] (rhs "T" [.axis l, .axis j] .identity)
  -- P1: scratch `T[.free l, .freeNorm j] := normalize(where l ≤ 0)(S[l, j])` (recurrence stmt 0).
  let p1 : Stmt := .assign "T" [.free l, .freeNorm j]
    (rhs "S" [.axis l, .axis j] (.axiswise .normalize (some maskL)))
  match evalScanF64 [] envX sizes (.scan "scn" [l] [baseS] [p1, stepS] false) with
  | .error (.scanSeededAxisAsOutput "scn" "T" false 0 9) => pure ()
  | .error e => throwError s!"seeded free P1: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- P2: identity scratch `T[.free l, .free j] := S[l, j]` (the silently wrong copy).
  let p2 : Stmt := .assign "T" [.free l, .free j] (rhs "S" [.axis l, .axis j] .identity)
  match evalScanF64 [] envX sizes (.scan "scn" [l] [baseS] [p2, stepS] false) with
  | .error (.scanSeededAxisAsOutput "scn" "T" false 0 9) => pure ()
  | .error e => throwError s!"seeded free P2: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- P3: a state whose base AND result carry `.free l` next to the `.iter` slot: the BASE is the
  -- first offender (`.iterAt l 0` and `.free l` in one statement).
  let baseS3 : Stmt := .assign "S" [.iterAt l 0, .free j, .free l] (rhs "X" [.axis j] .identity)
  let stepS3 : Stmt := .assign "S" [.iterNext l, .freeNorm j, .free l]
    (rhs "S" [.axis l, .axis j, .axis l] (.axiswise .normalize (some maskL)))
  match evalScanF64 [] envX sizes (.scan "scn" [l] [baseS3] [stepS3] false) with
  | .error (.scanSeededAxisAsOutput "scn" "S" true 0 9) => pure ()
  | .error e => throwError s!"seeded free P3: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- P3b: the same result `.free l` with a base whose `.free k` is no seed of that base (the base
  -- is still not a valid scan base: `k` has extent 2 but `l` has 3, an extent mismatch); this pin
  -- tests only the STEP arm, which fires on the state result.
  let baseS3b : Stmt := .assign "S" [.iterAt l 0, .free j, .free k] (rhs "X" [.axis j] .identity)
  match evalScanF64 [] envX sizes (.scan "scn" [l] [baseS3b] [stepS3] false) with
  | .error (.scanSeededAxisAsOutput "scn" "S" false 0 9) => pure ()
  | .error e => throwError s!"seeded free P3b: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)
  -- SRC: `S[j, 0, l] := X[j, l]; S[j., l+1, l] := softmax(where l ≤ 0)(S[j, l, l])`, the shape a
  -- source program compiles to (the plan refuses it with `duplicateAxisInLhs`); `stepSrc` mirrors
  -- the source step with `.axiswise .normalize` in place of `softmax`. The reference used to
  -- return a `[2,3,3]` value that wrote only cell `(0,0)` of the base face.
  let baseSrc : Stmt := .assign "S" [.free j, .iterAt l 0, .free l] (rhs "X" [.axis j, .axis l] .identity)
  let stepSrc : Stmt := .assign "S" [.freeNorm j, .iterNext l, .free l]
    (rhs "S" [.axis j, .axis l, .axis l] (.axiswise .normalize (some maskL)))
  match evalScanF64 [] envXL sizes (.scan "scn" [l] [baseSrc] [stepSrc] false) with
  | .error (.scanSeededAxisAsOutput "scn" "S" true 0 9) => pure ()
  | .error e => throwError s!"seeded free SRC: wrong rejection: {e}"
  | .ok outs => throwError (raAccepted outs)

-- ACCEPT neighbour: a base `.free c` on a scan axis DIFFERENT from the statement's own pin
-- (`dp[.iterAt r 0, .free c]`, the 2-D donor of the multi-base fixture above) is no seeded slot and
-- stays accepted, as does the step's `.iterNext` on both axes.
run_cmd do
  let r := ax "r" 1; let c := ax "c" 2
  let env : HashMap String DenseTensor :=
    ((({} : HashMap String DenseTensor).insert "ROWFACE" (tensorOf [2] [0, 1])).insert "ONE"
      (tensorOf [] [1])).insert "T" (tensorOf [2, 2] [1, 1, 1, 1])
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 2 2
  let baseFace : Stmt := .assign "dp" [.iterAt r 0, .free c] (raRhs "ROWFACE" [.axis c])
  let basePoint : Stmt := .assign "dp" [.iterAt r 1, .iterAt c 0] (raRhs "ONE" [])
  let recur : Stmt := .assign "dp" [.iterNext r, .iterNext c]
    { body := { terms := [{ factors := [.read "dp" [.axis r, .axis c]] },
                          { factors := [.read "T" [.axis r, .axis c]] }] }, nonlin := .identity }
  match evalScanF64 [] env sizes (.scan "dp" [r, c] [baseFace, basePoint] [recur] false) with
  | .error e => throwError s!"base .free on the other scan axis must stay accepted: {e}"
  | .ok _ => pure ()

-- The F64 wrapper forwards `maskContext`. Step statement
-- `S[l+1, i~] := normalize(where l = 0)(S[l, i])` at seed `l = 1`, with `S` rows `[1,3], [2,2], [0,0]`
-- (read row `l = 1` = `[2,2]`). With `maskContext := seed` the mask reads the LIVE step `l = 1`:
-- `1 = 0` is false for every `i`, the row is all-masked, result `[0, 0]`. With the default (empty)
-- context `l` reads coordinate 0: `0 = 0` is true, result `normalize([2,2]) = [0.5, 0.5]`. A wrapper
-- that drops the forwarding gives `[0.5, 0.5]` in the first case and fails this pin.
run_cmd do
  let i := ax "i" 1; let l := ax "l" 9
  let env : HashMap String DenseTensor :=
    ({} : HashMap String DenseTensor).insert "S" (tensorOf [3, 2] [1, 3, 2, 2, 0, 0])
  let sizes := (({} : HashMap UID Nat).insert 1 2).insert 9 3
  let seed : HashMap UID Int := ({} : HashMap UID Int).insert 9 1
  let mask : BoolExpr := .rel .eq (.embed (.axis l)) (.embed (.const 0))
  let step : Stmt := .assign "S" [.iterNext l, .freeNorm i]
    { body := { terms := [{ factors := [.read "S" [.axis l, .axis i]] }] }
    , nonlin := .axiswise .normalize (some mask) }
  match evalStmtSliceSeededF64 [] env sizes seed step (maskContext := seed) with
  | .error e => throwError s!"F64 maskContext (live): {e}"
  | .ok (_, t) => unless t.shape == [2] && t.data == #[0.0, 0.0] do
      throwError s!"F64 maskContext (live step l = 1): expected [0, 0], got {repr t.data}"
  match evalStmtSliceSeededF64 [] env sizes seed step with
  | .error e => throwError s!"F64 maskContext (default): {e}"
  | .ok (_, t) => unless t.shape == [2] && t.data == #[0.5, 0.5] do
      throwError s!"F64 maskContext (default, coordinate 0): expected [0.5, 0.5], got {repr t.data}"

end LeanNCD.Eval

