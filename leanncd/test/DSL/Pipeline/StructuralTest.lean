-- test/DSL/Pipeline/StructuralTest.lean
import LeanNCD.DSL.Compile
namespace LeanNCD
-- matmul: Y[i,j] := W[i,k]·X[k,j].  After assignUIDs: no axis uid is 0, and the
-- two `k` occurrences share one uid while i,j,k are pairwise distinct.
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 0, kind := .real }
  let p : TLProgram := { decls := [], stmts := [
    .assign "Y" [ .free (ax "i"), .free (ax "j") ]
      { body := { terms := [ { factors := [
            .read "W" [ .axis (ax "i"), .axis (ax "k") ],
            .read "X" [ .axis (ax "k"), .axis (ax "j") ] ] } ] },
        nonlin := .identity } ] }
  match assignUIDs p |>.run 0 with
  | .ok lp _ =>
      let uids := lp.stmts.flatMap Stmt.uids
      unless uids.all (· ≠ 0) do throwError s!"found zero UID: {uids}"
      -- i,j,k → exactly 3 distinct uids
      unless uids.eraseDups.length == 3 do throwError s!"expected 3 distinct axis uids, got {uids.eraseDups}"
  | .error e _ => throwError s!"assignUIDs errored: {repr e}"

-- matmul Y[i,j] := W[i,k]·X[k,j]: W,X are external inputs; Y is produced (not external).
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 0, kind := .real }
  let p : TLProgram := { decls := [], stmts := [
    .assign "Y" [ .free (ax "i"), .free (ax "j") ]
      { body := { terms := [ { factors := [
            .read "W" [ .axis (ax "i"), .axis (ax "k") ],
            .read "X" [ .axis (ax "k"), .axis (ax "j") ] ] } ] },
        nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .ok rp _ =>
      unless decide ("W" ∈ rp.extNames) && decide ("X" ∈ rp.extNames) do
        throwError "W,X should be external"
      unless ¬ decide ("Y" ∈ rp.extNames) do throwError "Y must not be external (it is produced)"
  | .error e _ => throwError s!"resolveDecls errored (only unsupportedElementType or duplicateTensorDecl is possible): {repr e}"

-- a `tensor` decl lands in env.
run_cmd do
  let p : TLProgram := { decls := [ .tensor "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .ok rp _ => unless rp.env.contains "A" do throwError "env missing declared A"
  | .error e _ => throwError s!"errored: {repr e}"

/-! ### f32 Task 1, fixture 4: `.typedTensor .f32` is an ordinary tensor-bearing declaration

The clone of "a `tensor` decl lands in env" above, with the declaration's only change being the
constructor. Three claims, matching the donor family: it lands in the `DeclEnv`; its axis list is
its RANK for read-arity purposes; and a second tensor-bearing declaration of the same name is a
`duplicateTensorDecl` exactly as for `.tensor`. -/

private def axF32 : AxisSpec := { name := "i", uid := 0, kind := .real }

-- lands in env
run_cmd do
  let p : TLProgram := { decls := [ .typedTensor .f32 "A" [axF32] ], stmts := [
    .assign "A" [.free axF32]
      { body := { terms := [{ factors := [.read "X" [.axis axF32]] }] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .ok rp _ => unless rp.env.contains "A" do throwError "env missing declared f32 A"
  | .error e _ => throwError s!"errored: {repr e}"

-- rank: the declaration's one axis is what a read of `A` must match. A rank classifier that
-- forgot `.typedTensor` (returning 0) would reject the correct rank-1 read below instead.
run_cmd do
  let p : TLProgram := { decls := [ .typedTensor .f32 "A" [axF32] ], stmts := [
    .assign "A" [.free axF32]
      { body := { terms := [{ factors := [.read "X" [.axis axF32]] }] }, nonlin := .identity },
    .assign "Z" [.free axF32]
      { body := { terms := [{ factors := [.read "A" [.axis axF32]] }] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls >>= checkReadRanks) |>.run 0 with
  | .ok _ _ => pure ()
  | .error e _ => throwError s!"rank-1 read of a rank-1 f32 declaration was rejected: {repr e}"

run_cmd do
  let p : TLProgram := { decls := [ .typedTensor .f32 "A" [axF32] ], stmts := [
    .assign "A" [.free axF32]
      { body := { terms := [{ factors := [.read "X" [.axis axF32]] }] }, nonlin := .identity },
    .assign "Z" [.free axF32]
      { body := { terms := [{ factors := [.read "A" [.axis axF32, .axis axF32]] }] }
      , nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls >>= checkReadRanks) |>.run 0 with
  | .error (.rankMismatch "A" 1 2) _ => pure ()
  | .error e _ => throwError s!"wrong error for an over-indexed f32 declaration: {repr e}"
  | .ok _ _    => throwError "expected rankMismatch for A[i,i] against `tensor f32 A(i)`"

-- duplicate-name behaviour, both same-kind and mixed against the untyped spelling
run_cmd do
  let p : TLProgram := { decls := [ .typedTensor .f32 "A" [], .typedTensor .f32 "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error (f32-then-f32): {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for a doubly-declared f32 tensor"

run_cmd do
  let p : TLProgram := { decls := [ .tensor "A" [], .typedTensor .f32 "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error (tensor-then-f32): {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for tensor-then-f32"

-- Task 4.1 fixture 1: a name declared `tensor` TWICE ⇒ duplicateTensorDecl (not last-wins).
run_cmd do
  let p : TLProgram := { decls := [ .tensor "A" [], .tensor "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error: {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for a doubly-declared tensor"

-- Task 4.1 fixture 2: the same for two `predicate` decls of one name.
run_cmd do
  let p : TLProgram := { decls := [ .predicate "A" [], .predicate "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error: {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for a doubly-declared predicate"

-- Task 4.1 fixture 3: MIXED kinds, both orders — this is the disagreement Boolean admission cannot
-- tolerate (a `DeclEnv` lookup would see the last decl, a linear `decls` scan the first).
run_cmd do
  let p : TLProgram := { decls := [ .tensor "A" [], .predicate "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error (tensor-then-predicate): {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for tensor-then-predicate"

run_cmd do
  let p : TLProgram := { decls := [ .predicate "A" [], .tensor "A" [] ], stmts := [
    .assign "A" [] { body := { terms := [] }, nonlin := .identity } ] }
  match (assignUIDs p >>= resolveDecls) |>.run 0 with
  | .error (.duplicateTensorDecl "A") _ => pure ()
  | .error e _ => throwError s!"wrong error (predicate-then-tensor): {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for predicate-then-tensor"

/-! ### f32 Task 1, fixture 5: the schedule-wide storage-kind classifier

The same declaration-environment donor shape as the fixtures above, pushed one layer further:
its declarations are built into a `DeclEnv` through the shared `buildDeclEnv` and handed to
`scheduleStorageKind` together with the schedule's statements. -/

private def axS : AxisSpec := { name := "i", uid := 7, kind := .real }

private def readsOf (names : List String) : RHSExpr :=
  { body := { terms := [{ factors := names.map (fun nm => .read nm [.axis axS]) }] }
  , nonlin := .identity }

/-- Classify one hand-built (decls, single-statement) schedule. Reports `buildDeclEnv`'s own
    failure as a distinct outcome so a malformed fixture can never read as a storage verdict. -/
private def storageOf (decls : List Decl) (dest : String) (reads : List String) :
    Except String (Except String StorageKind) :=
  match buildDeclEnv decls with
  | .error e => .error s!"buildDeclEnv rejected the fixture's decls: {repr e}"
  | .ok env  => .ok (scheduleStorageKind env [.plain (.assign dest [.free axS] (readsOf reads))])

-- (a) an f32-plus-predicate used graph selects `.float32`: the predicate is precision-neutral and
--     inherits the f32 the real names establish, rather than contributing an f64 constraint.
run_cmd do
  match storageOf [.typedTensor .f32 "Y" [axS], .typedTensor .f32 "X" [axS], .predicate "P" [axS]]
      "Y" ["X", "P"] with
  | .error m => throwError m
  | .ok (.ok .float32) => pure ()
  | .ok r => throwError s!"f32-plus-predicate graph: expected .ok .float32, got {repr r}"

-- (b) the same graph in the untyped spelling selects `.float32`: plain `tensor` is the binary32
--     default (the f32 default flip), so it agrees with the f32 spelling in (a).
run_cmd do
  match storageOf [.tensor "Y" [axS], .tensor "X" [axS], .predicate "P" [axS]] "Y" ["X", "P"] with
  | .error m => throwError m
  | .ok (.ok .float32) => pure ()
  | .ok r => throwError s!"untyped-plus-predicate graph: expected .ok .float32, got {repr r}"

-- (b') the same graph with the EXPLICIT binary64 spelling selects `.float64`.
run_cmd do
  match storageOf [.typedTensor .f64 "Y" [axS], .typedTensor .f64 "X" [axS], .predicate "P" [axS]]
      "Y" ["X", "P"] with
  | .error m => throwError m
  | .ok (.ok .float64) => pure ()
  | .ok r => throwError s!"f64-plus-predicate graph: expected .ok .float64, got {repr r}"

-- (c) a bool-only graph constrains nothing and defaults to `.float64`.
run_cmd do
  match storageOf [.predicate "Y" [axS], .predicate "X" [axS]] "Y" ["X"] with
  | .error m => throwError m
  | .ok (.ok .float64) => pure ()
  | .ok r => throwError s!"bool-only graph: expected the .float64 default, got {repr r}"

-- (d) three real names whose USED-name order is `A` (f32), then `B` (f64), then `C` (f64), reading
--     into an unrelated f32 destination `D`. The rejection must name `B` — the FIRST name that
--     disagrees with the f32 `A` established — not `C` (a second, later conflict against the same
--     `A`) and not `A` (which a DECLARATION-order scan would name, since the declarations below are
--     deliberately ordered `C`, `B`, `A`).
run_cmd do
  match storageOf
      [ .typedTensor .f64 "C" [axS], .typedTensor .f64 "B" [axS], .typedTensor .f32 "A" [axS]
      , .typedTensor .f32 "D" [axS] ]
      "D" ["A", "B", "C"] with
  | .error m => throwError m
  | .ok (.error "B") => pure ()
  | .ok r => throwError s!"three-real-name graph: expected .error \"B\", got {repr r}"

-- lowerArith
-- Upsample: Out[2*i, 2*j] := X[i,j] — affine LHS ⇒ reclassified to Stmt.scatter, injective (no error).
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 1, kind := .real }
  let upsample : Stmt := .assign "Out"
    [ .affine (.scale 2 (ax "i")), .affine (.scale 2 (ax "j")) ]
    { body := { terms := [ { factors := [ .read "X" [ .axis (ax "i"), .axis (ax "j") ] ] } ] },
      nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [upsample], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ =>
      match lp.stmts with
      | [ .scatter "Out" _ _ ] => pure ()
      | _ => throwError s!"expected one Stmt.scatter for Out, got {repr lp.stmts}"
  | .error e _ => throwError s!"lowerArith errored: {repr e}"

-- Plain matmul assign is left as Stmt.assign. (Distinct uids per axis, as `assignUIDs` produces —
-- i/j must NOT share a uid, else the LHS `Y[i,j]` looks like a diagonal `Y[i,i]` write.)
run_cmd do
  let ax (nm : String) : AxisSpec :=
    { name := nm, uid := (if nm == "i" then 1 else if nm == "j" then 2 else 3), kind := .real }
  let mm : Stmt := .assign "Y" [ .free (ax "i"), .free (ax "j") ]
    { body := { terms := [ { factors := [ .read "W" [.axis (ax "i"), .axis (ax "k")],
                                            .read "X" [.axis (ax "k"), .axis (ax "j")] ] } ] },
      nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [mm], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ => match lp.stmts with
                | [ .assign "Y" _ _ ] => pure ()
                | _ => throwError "matmul assign should remain Stmt.assign"
  | .error e _ => throwError s!"errored: {repr e}"

-- A constant LHS coord is no longer refused (D5: the `overlappingScatter` guard is gone): it is
-- reclassified to a `Stmt.scatter` whose slot is the unit-axis placement `0 + 1·u`, and the synthetic
-- axis `u` (its name is display only, nothing reads it) is declared pinned to size 1. (Was: `.error (.overlappingScatter "Z")`.)
run_cmd do
  let collapse : Stmt := .assign "Z" [ .affine (.const 0) ]
    { body := { terms := [ { factors := [ .read "X" [ .const 0 ] ] } ] }, nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [collapse], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ =>
      match lp.stmts, lp.decls with
      | [ .scatter "Z" [ .affine (.affine 0 [(1, u)]) ] _ ], [ .axis u' (some 1) ] =>
          unless u == u' do
            throwError s!"slot axis {repr u} is not the declared synthetic axis {repr u'}"
      | s, d => throwError s!"expected one unit-axis scatter + one pinned decl, got {repr s} / {repr d}"
  | .error e _ => throwError s!"constant LHS must lower, got {repr e}"

-- A non-constant affine slot next to an `iterAt` is NOT rewritten (only a CONSTANT slot is lowered, see
-- the next two pins): it stays as written, with no synthetic decl. Donor: the `.assign` fixture above
-- plus an iteration slot.
run_cmd do
  let l : AxisSpec := { name := "l", uid := 4, kind := .nat }
  let j : AxisSpec := { name := "j", uid := 5, kind := .nat }
  let st : Stmt := .assign "S" [ .iterAt l 0, .affine (.scale 2 j) ]
    { body := { terms := [ { factors := [ .read "X" [ .const 0 ] ] } ] }, nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [st], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ =>
      match lp.stmts, lp.decls with
      | [ .scatter "S" [ .iterAt _ 0, .affine (.scale 2 _) ] _ ], [] => pure ()
      | s, d => throwError s!"scan-slot statement must keep its slots, got {repr s} / {repr d}"
  | .error e _ => throwError s!"errored: {repr e}"

-- F3-b stage 1: a scan statement that carries a RAW constant slot is lowered like a top-level one. Donor:
-- the top-level `collapse` pin above plus an iteration slot. The slot becomes the unit-axis placement
-- `3 + 1·u` (`.affine 3 [(1, u)]`) and exactly one `.axis u (some 1)` is declared, with `u` the same axis
-- in slot and decl. (Was `.error (.overlappingScatter "S")`.)
run_cmd do
  let l : AxisSpec := { name := "l", uid := 4, kind := .nat }
  let st : Stmt := .assign "S" [ .iterAt l 0, .affine (.const 3) ]
    { body := { terms := [ { factors := [ .read "X" [ .const 0 ] ] } ] }, nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [st], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ =>
      match lp.stmts, lp.decls with
      | [ .scatter "S" [ .iterAt _ 0, .affine (.affine 3 [(1, u)]) ] _ ], [ .axis u' (some 1) ] =>
          unless u == u' do
            throwError s!"slot axis {repr u} is not the declared synthetic axis {repr u'}"
      | s, d => throwError s!"expected a scan scatter with a unit-axis placement + one pinned decl, got {repr s} / {repr d}"
  | .error e _ => throwError s!"scan statement with a constant slot must lower, got {repr e}"

-- The same for a HAND-BUILT `.scatter` (the `.scatter` arm of `lowerArith` calls `lowerConstSlots` too).
run_cmd do
  let l : AxisSpec := { name := "l", uid := 4, kind := .nat }
  let st : Stmt := .scatter "S" [ .iterAt l 0, .affine (.const 3) ]
    { body := { terms := [ { factors := [ .read "X" [ .const 0 ] ] } ] }, nonlin := .identity }
  let rp : ResolvedProgram :=
    { decls := [], stmts := [st], env := {}, extNames := ∅ }
  match lowerArith rp |>.run 0 with
  | .ok lp _ =>
      match lp.stmts, lp.decls with
      | [ .scatter "S" [ .iterAt _ 0, .affine (.affine 3 [(1, u)]) ] _ ], [ .axis u' (some 1) ] =>
          unless u == u' do
            throwError s!"slot axis {repr u} is not the declared synthetic axis {repr u'}"
      | s, d => throwError s!"hand-built scan scatter must lower its constant, got {repr s} / {repr d}"
  | .error e _ => throwError s!"errored: {repr e}"

-- The same through the whole pipeline (`compileToScheduled`), built from a surface scan program whose
-- base case has its free slot replaced by a constant (surface syntax cannot spell a raw constant slot:
-- a numeral is always `.iterAt`). The accept-neighbour is the unmodified program; both now compile.
private def scanSurface : TLProgram := tlprog!{ iter l = 3
  S[i, 0] := X[i]
  S[i, l + 1] := S[i, l] }

private def scanSurfaceConst : TLProgram :=
  { scanSurface with stmts := scanSurface.stmts.map fun
      | .assign nm [.free _, .iterAt a n] rhs => .assign nm [.affine (.const 3), .iterAt a n] rhs
      | s => s }

#guard match scanSurfaceConst.compileToScheduled.run 0 with
  | .ok _ _ => true
  | _ => false
#guard match scanSurface.compileToScheduled.run 0 with
  | .ok _ _ => true
  | _ => false

-- Coupled scan: G and H both recur over `l` (uid 9) ⇒ ONE ScanStmt.scan whose recur list
-- has BOTH G and H steps; each has a base case (no missingBaseCase).
run_cmd do
  let l : AxisSpec := { name := "l", uid := 9, kind := .nat }
  let j : AxisSpec := { name := "j", uid := 1, kind := .real }
  let rhs (nm : String) : RHSExpr :=
    { body := { terms := [ { factors := [ .read nm [ .axis j, .axis l ] ] } ] }, nonlin := .pointwise .relu }
  let gBase : Stmt := .assign "G" [ .free j, .iterAt l 0 ] { body := { terms := [] }, nonlin := .identity }
  let gRec  : Stmt := .assign "G" [ .free j, .iterNext l ] (rhs "G")
  let hBase : Stmt := .assign "H" [ .free j, .iterAt l 0 ] { body := { terms := [] }, nonlin := .identity }
  let hRec  : Stmt := .assign "H" [ .free j, .iterNext l ] (rhs "H")
  let lp : LoweredProgram := { decls := [], stmts := [gBase, gRec, hBase, hRec], env := {}, extNames := ∅ }
  match finalizeScans lp |>.run 0 with
  | .ok sp _ =>
      let scans := sp.stmts.filterMap (fun | .scan _ _ b r _ => some (b, r) | .plain _ => none)
      match scans with
      | [(base, recur)] =>
          unless recur.length == 2 do throwError s!"coupled scan recur should have 2 steps, got {recur.length}"
          unless base.length == 2 do throwError s!"coupled scan should have 2 base steps, got {base.length}"
      | _ => throwError s!"expected exactly one coupled ScanStmt.scan, got {scans.length}"
  | .error e _ => throwError s!"finalizeScans errored: {repr e}"

-- A recurrence with no matching base case ⇒ missingBaseCase.
run_cmd do
  let l : AxisSpec := { name := "l", uid := 9, kind := .nat }
  let orphan : Stmt := .assign "S" [ .iterNext l ]
    { body := { terms := [ { factors := [ .read "S" [ .axis l ] ] } ] }, nonlin := .identity }
  let lp : LoweredProgram := { decls := [], stmts := [orphan], env := {}, extNames := ∅ }
  match finalizeScans lp |>.run 0 with
  | .error (.missingBaseCase "S") _ => pure ()
  | .error e _ => throwError s!"wrong error: {repr e}"
  | .ok _ _ => throwError "expected missingBaseCase for orphan recurrence"

/-! ### Post-scan consumers

Classification is by ROLE, not by how a statement reads. A name is FED when a state's base or step
reads it, when it is a scan state's own name, or when a fed non-iteration statement reads it (closure
by name). A scan-dependent non-iteration statement whose name is fed is a per-step intermediate and
stays in the recurrence body; one whose name is not fed is post-scan: `finalizeScans` emits it as a
`.plain` node AFTER the scan nodes, and it may read states free or pinned (the scan axis is an ordinary
axis there). A post statement reading a per-step intermediate is `readsPerStepIntermediate`. The pins
are `layoutOf` renderings observed from a run. -/

private def finalizedOf (p : TLProgram) : FreshM ScanProgram :=
  p.toFinalized  -- now also runs `desugarStateScatter` (the old local chain omitted it); a no-op here

/-- One token per outer node, in list order: `plain N`, or `scan base=[..] body=[..]` by LHS name. -/
private def renderLayout (sp : ScanProgram) : List String :=
  sp.stmts.map fun
    | .plain s => s!"plain {s.lhsName}"
    | .scan _ _ b r _ => s!"scan base={b.map Stmt.lhsName} body={r.map Stmt.lhsName}"

private def layoutOf (p : TLProgram) : Except CompileError (List String) :=
  match (finalizedOf p).run 0 with
  | .ok sp _ => .ok (renderLayout sp)
  | .error e _ => .error e

/-- The whole compile (through `schedule`): the error, if any. -/
private def compileErrOf (p : TLProgram) : Option CompileError :=
  match p.compileToScheduled.run 0 with
  | .error e _ => some e
  | .ok _ _ => none

private def postPin : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Zf[j]      := S[j, 2] }

private def postChain : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Inv[j]     := X[j]
  Zf[j]      := S[j, 2]
  Zf2[j]     := Zf[j] · Inv[j] }

private def postFreeRead : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Zr[j]      := S[j, l] }

private def postMixedFree : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Zm[j]      := S[j, 2] · S[j, l] }

private def postMixedInter : TLProgram := tlprog!{ iter l = 3
  H[j, 0]    := X[j]
  T[j]       := H[j, l]
  H[j, l +1] := T[j]
  M[j]       := H[j, 2] · T[j] }

private def postDemoted : TLProgram := tlprog!{ iter l = 3
  H[j, 0]    := X[j]
  Skip[j]    := H[j, 0]
  H[j, l +1] := Skip[j] }

private def postReadOut : TLProgram := tlprog!{ iter l = 3
  h[j, 0]    := h0[j]
  h[j, l +1] := A[j, k] · h[k, l]
  y[j, l]    := C[j, k] · h[k, l] }

-- The pinned read `Zf := S[j, 2]` is a post-scan consumer: a `.plain` node AFTER the scan, and the
-- scan body holds only the state recurrence.
#guard layoutOf postPin == .ok ["scan base=[S] body=[S]", "plain Zf"]
-- Chains of post statements stay post, in source order; a loop-invariant name (`Inv`, no scan
-- dependency) is read freely and stays a plain node BEFORE the scan.
#guard layoutOf postChain == .ok ["plain Inv", "scan base=[S] body=[S]", "plain Zf", "plain Zf2"]
-- Nothing feeds the recurrence from these, so they are post whatever the read pattern: a free read of
-- the state (`Zr`), a pinned and a free read mixed (`Zm`), and a read-out whose own LHS carries the scan
-- axis (`y`). A statement the recurrence itself reads (`Skip`) is fed and stays in the body.
#guard layoutOf postFreeRead == .ok ["scan base=[S] body=[S]", "plain Zr"]
#guard layoutOf postMixedFree == .ok ["scan base=[S] body=[S]", "plain Zm"]
#guard layoutOf postReadOut == .ok ["scan base=[h] body=[h]", "plain y"]
#guard layoutOf postDemoted == .ok ["scan base=[H] body=[Skip, H]"]
-- A post statement that reads a per-step intermediate (`T`, fed by the step, never published) is refused.
#guard layoutOf postMixedInter == .error (.readsPerStepIntermediate "M" "T")

-- Error precedence: the same program with no base case has two defects; the scan defect
-- (`missingBaseCase`) wins over `readsPerStepIntermediate`, which is checked after the component loop.
private def postMixedInterNoBase : TLProgram := tlprog!{ iter l = 3
  T[j]       := H[j, l]
  H[j, l +1] := T[j]
  M[j]       := T[j] }

#guard layoutOf postMixedInterNoBase == .error (.missingBaseCase "H")

-- Each conjunct of the `readsPerStepIntermediate` condition decided alone.
-- (b) `isScanDep r`: `W` is fed (the step reads it) but loop-invariant, so it stays a plain node and
-- the post statement `Z` reading it is accepted.
private def postReadsInvariantFed : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  W[j]       := X2[j]
  S[j, l +1] := S[j, l] · W[j]
  Z[j]       := S[j, 2] · W[j] }

#guard layoutOf postReadsInvariantFed == .ok ["plain W", "scan base=[S] body=[S]", "plain Z"]

-- (c) multi-hop closure: the chain is written in forward order, so backward discovery of `C`, `B`, `A`
-- as fed takes one pass per hop; all three land in the body.
private def postFedChain : TLProgram := tlprog!{ iter l = 3
  H[j, 0]    := X[j]
  C[j]       := H[j, l]
  B[j]       := C[j]
  A[j]       := B[j]
  H[j, l +1] := A[j] }

#guard layoutOf postFedChain == .ok ["scan base=[H] body=[C, B, A, H]"]

private def postIverScanAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Zi[j]      := S[j, 2] · [l ≤ 1] }

private def postIverOtherAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Zi[j]      := S[j, 2] · [j ≤ 1] }

private def postBaseRej : TLProgram := tlprog!{ iter l = 3
  G[j, 0]    := X[j]
  G[j, l +1] := G[j, l]
  Pc[j]      := G[j, 2]
  H[j, 0]    := Pc[j]
  H[j, l +1] := H[j, l] }

private def postBaseOk : TLProgram := tlprog!{ iter l = 3
  G[j, 0]    := X[j]
  G[j, l +1] := G[j, l]
  Pc[j]      := G[j, 2]
  H[j, 0]    := X[j]
  H[j, l +1] := H[j, l] }

private def postTwoCapture : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Pc[j]      := S[j, 2]
  H[j, 0]    := X[j]
  H[j, m +1] := Pc[j] }

private def postTwoOk : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Pc[j]      := S[j, 2]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] }

-- Per-component neighbours. The capture does not depend on where the statement is written.
private def postTwoCaptureLate : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, 0]    := X[j]
  H[j, m +1] := Pc[j]
  Pc[j]      := S[j, 2] }

-- A post statement reading a capture is post too (post reading post is fine).
private def postTwoCaptureChain : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Pc[j]      := S[j, 2]
  Pd[j]      := Pc[j]
  H[j, 0]    := X[j]
  H[j, m +1] := Pc[j] }

-- The `m`-scan's own per-step intermediate `T` (it depends on `m` only) is still per-step for that scan,
-- so a post statement reading it is `readsPerStepIntermediate`, exactly as with a single scan.
private def postTwoInterRej : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, 0]    := X[j]
  T[j]       := H[j, m]
  H[j, m +1] := T[j]
  Z[j]       := T[j] }

-- Same shape without the post reader: `T` folds into the `m`-scan body and the `l`-scan is untouched.
private def postTwoInterOk : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, 0]    := X[j]
  T[j]       := H[j, m]
  H[j, m +1] := T[j] }

-- A per-step intermediate of one scan is never published, so a LATER scan reading it is rejected, not
-- handed an unset slot. `finalizeScans` reports it as `readsPerStepIntermediate` (the reading statement, the
-- intermediate); before that check existed it ended as a generic `cyclicDataflow` from `schedule`'s readiness
-- rule, which stays as the backstop. Read from the later scan's step, from its base case, and the accept
-- neighbour where it reads its own scratch only.
private def postTwoReadsInterStep : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  Tm[j]      := S[j, l] · A[j]
  S[j, l +1] := Tm[j]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] · Tm[j] }

private def postTwoReadsInterBase : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  Tm[j]      := S[j, l] · A[j]
  S[j, l +1] := Tm[j]
  H[j, 0]    := Tm[j]
  H[j, m +1] := H[j, m] }

private def postTwoReadsInterOk : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  Tm[j]      := S[j, l] · A[j]
  S[j, l +1] := Tm[j]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] · A[j] }

-- An Iverson predicate over the scan axis (`l`) does not matter: `Zi` feeds nothing, so it is post, as
-- with the predicate over an ordinary axis (`j`).
#guard layoutOf postIverScanAxis == .ok ["scan base=[S] body=[S]", "plain Zi"]
#guard layoutOf postIverOtherAxis == .ok ["scan base=[S] body=[S]", "plain Zi"]
-- Feeding by a BASE case: `H`'s base reads `Pc` (which only reads `G` pinned), so `Pc` is fed and sits
-- in the body; without that base read, `Pc` is post.
#guard layoutOf postBaseRej == .ok ["scan base=[G, H] body=[G, Pc, H]"]
#guard layoutOf postBaseOk == .ok ["scan base=[G, H] body=[G, H]", "plain Pc"]
-- Feeding across TWO scans: the recurrence of the `m`-scan reads `Pc`, which depends on the `l`-scan only.
-- Fed-ness is per scan component, so `Pc` does NOT feed the `l`-scan: it is post (emitted after the scan
-- nodes; `schedule` moves it between the scans) and the `m`-scan captures it as an outer input. When the
-- `m`-scan does not read it, `Pc` is post as well.
#guard layoutOf postTwoCapture == .ok ["scan base=[S] body=[S]", "scan base=[H] body=[H]", "plain Pc"]
#guard layoutOf postTwoOk == .ok ["scan base=[S] body=[S]", "scan base=[H] body=[H]", "plain Pc"]
#guard layoutOf postTwoCaptureLate == .ok ["scan base=[S] body=[S]", "scan base=[H] body=[H]", "plain Pc"]
#guard layoutOf postTwoCaptureChain ==
  .ok ["scan base=[S] body=[S]", "scan base=[H] body=[H]", "plain Pc", "plain Pd"]
#guard layoutOf postTwoInterRej == .error (.readsPerStepIntermediate "Z" "T")
#guard layoutOf postTwoInterOk == .ok ["scan base=[S] body=[S]", "scan base=[H] body=[T, H]"]

-- Source-level pins for the rule above (hand-built twins live in `ScanCompileTest`).
#guard layoutOf postTwoReadsInterStep == .error (.readsPerStepIntermediate "H" "Tm")
#guard layoutOf postTwoReadsInterBase == .error (.readsPerStepIntermediate "H" "Tm")
#guard compileErrOf postTwoReadsInterStep == some (.readsPerStepIntermediate "H" "Tm")
#guard compileErrOf postTwoReadsInterBase == some (.readsPerStepIntermediate "H" "Tm")
#guard compileErrOf postTwoReadsInterOk == none

-- New fixtures. State-name rule decided ALONE: the step does not read its own state, yet a second
-- writer of `S` is per-step (so it is refused, not made post and failed later as `multiWriterScan`).
private def postStateNameNoSelfRead : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := X2[j]
  S[j, l]    := maxreduce(Y[j, l]) }

private def postStateNameSelfRead : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := maxreduce(S[j, l] · A[j, k])
  S[j, l]    := maxreduce(Y[j, l]) }

-- Several non-iteration writers of ONE name: fed-ness is by name, so every writer takes the same role.
-- Not read by the recurrence, both writers are post (the loop-invariant `W` writer included, because
-- the name `T` is scan-dependent through the other writer); read by the recurrence, both are per-step.
private def postMultiWriter : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  T[j]       := S[j, l]
  T[j]       := W[j] }

private def postMultiWriterFed : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  T[j]       := S[j, l]
  T[j]       := W[j]
  S[j, l +1] := T[j] }

-- Spanning applies to per-step statements only: a not-fed statement reading two scans' states is post.
private def postTwoStates : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m]
  Z[j]       := S[j, 2] · H[j, 1] }

private def postTwoStatesFed : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, 0]    := X[j]
  H[j, m +1] := Z[j]
  Z[j]       := S[j, 2] · H[j, 1] }

-- A free state read times an external `W[l]` is post when nothing feeds on it, per-step when the step does.
private def postFreeSumC : TLProgram := tlprog!{ iter l = 3
  H[j, 0]    := X[j]
  H[j, l +1] := H[j, l]
  Y[j]       := H[j, l] · W[l] }

private def postFreeSumCFed : TLProgram := tlprog!{ iter l = 3
  H[j, 0]    := X[j]
  Y[j]       := H[j, l] · W[l]
  H[j, l +1] := Y[j] }

#guard layoutOf postStateNameNoSelfRead == .error (.scanProjectionUnsupported "S")
#guard layoutOf postStateNameSelfRead == .error (.scanProjectionUnsupported "S")
-- Spanning is a per-step error only: the not-fed `Z` is post after both scans; once the `m`-step reads it,
-- it is per-step for the `m`-scan and spans two components, which stays an error.
#guard layoutOf postMultiWriter == .ok ["scan base=[S] body=[S]", "plain T", "plain T"]
#guard layoutOf postMultiWriterFed == .ok ["scan base=[S] body=[T, T, S]"]
#guard layoutOf postTwoStates == .ok ["scan base=[S] body=[S]", "scan base=[H] body=[H]", "plain Z"]
#guard layoutOf postTwoStatesFed ==
  .error (.shapeMismatch "Z: per-step intermediate spans multiple scan components" "a single scan component")
#guard layoutOf postFreeSumC == .ok ["scan base=[H] body=[H]", "plain Y"]
#guard layoutOf postFreeSumCFed == .ok ["scan base=[H] body=[Y, H]"]

private def lowered (nonIter : String) : LoweredProgram :=
  let l : AxisSpec := { name := "l", uid := 9, kind := .nat }
  let j : AxisSpec := { name := "j", uid := 1, kind := .real }
  let rd (nm : String) (ix : List IdxExpr) : RHSExpr :=
    { body := { terms := [ { factors := [ .read nm ix ] } ] }, nonlin := .identity }
  { decls := [], env := {}, extNames := ∅, stmts := [
      .assign "S" [ .free j, .iterAt l 0 ] (rd "X" [ .axis j ]),
      .assign "S" [ .free j, .iterNext l ] (rd "S" [ .axis j, .axis l ]),
      .assign nonIter [ .free j ] (rd "S" [ .axis j, .const 2 ]) ] }

private def layoutOfLowered (lp : LoweredProgram) : Except CompileError (List String) :=
  match (finalizeScans lp).run 0 with
  | .ok sp _ => .ok (renderLayout sp)
  | .error e _ => .error e

-- State-name rule: a non-iteration statement that WRITES a scan state's own name while reading it
-- pinned. This shape cannot come from `tlprog!` (`S[j] := S[j, 2]` is already a `rankMismatch` in an
-- earlier phase), so the pin is at the `finalizeScans` level on a hand-built `LoweredProgram`. The
-- statement stays in the body (second `S` below); under another name it is post.
#guard layoutOfLowered (lowered "S") == .ok ["scan base=[S] body=[S, S]"]
#guard layoutOfLowered (lowered "Zf") == .ok ["scan base=[S] body=[S]", "plain Zf"]
-- (a) `!stateNames.contains r`: a post statement `Z` reads `S`, which is both a scan state and has a
-- non-iteration writer. Reading a state is not reading a per-step intermediate, so it is accepted.
private def loweredStateReadByPost : LoweredProgram :=
  let j : AxisSpec := { name := "j", uid := 1, kind := .real }
  let lp := lowered "S"
  { lp with stmts := lp.stmts ++ [
      .assign "Z" [ .free j ]
        { body := { terms := [ { factors := [ .read "S" [ .axis j, .const 2 ] ] } ] }, nonlin := .identity } ] }

#guard layoutOfLowered loweredStateReadByPost == .ok ["scan base=[S] body=[S, S]", "plain Z"]
-- (b) The same exemption in the cross-component check: a SECOND scan's step reads `S` (a scan state that also
-- has a non-iteration writer, so it looks like a per-step intermediate of the first scan). Reading another
-- scan's state is not reading a per-step intermediate, so it is accepted.
private def loweredStateReadByOtherScan : LoweredProgram :=
  let m : AxisSpec := { name := "m", uid := 10, kind := .nat }
  let j : AxisSpec := { name := "j", uid := 1, kind := .real }
  let rd (nm : String) (ix : List IdxExpr) : RHSExpr :=
    { body := { terms := [ { factors := [ .read nm ix ] } ] }, nonlin := .identity }
  let lp := lowered "S"
  { lp with stmts := lp.stmts ++ [
      .assign "H" [ .free j, .iterAt m 0 ] (rd "X" [ .axis j ]),
      .assign "H" [ .free j, .iterNext m ] (rd "S" [ .axis j, .const 2 ]) ] }

#guard layoutOfLowered loweredStateReadByOtherScan ==
  .ok ["scan base=[S] body=[S, S]", "scan base=[H] body=[H]"]
-- checkReadRanks: declared tensor read with matching rank passes through.
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 0, kind := .real }
  let p : TLProgram := {
    decls := [.tensor "W" [ax "i", ax "k"]],
    stmts := [.assign "Y" [.free (ax "i")]
      { body := { terms := [{ factors := [
            .read "W" [.axis (ax "i"), .axis (ax "k")] ] }] },
        nonlin := .identity }] }
  match (assignUIDs p >>= resolveDecls >>= checkReadRanks) |>.run 0 with
  | .ok _ _    => pure ()
  | .error e _ => throwError s!"should not error on correct rank: {repr e}"

-- checkReadRanks: declared tensor read with wrong rank ⇒ rankMismatch.
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 0, kind := .real }
  let p : TLProgram := {
    decls := [.tensor "W" [ax "i", ax "k"]],   -- declared rank 2
    stmts := [.assign "Y" [.free (ax "i")]
      { body := { terms := [{ factors := [
            .read "W" [.axis (ax "i")] ] }] },  -- read rank 1
        nonlin := .identity }] }
  match (assignUIDs p >>= resolveDecls >>= checkReadRanks) |>.run 0 with
  | .error (.rankMismatch "W" 2 1) _ => pure ()
  | .error e _                       => throwError s!"wrong error: {repr e}"
  | .ok _ _                          => throwError "expected rankMismatch for wrong-rank read"

-- Declared destinations use their raw syntactic LHS rank, not the published rank of an
-- undeclared intermediate.
run_cmd do
  let i : AxisSpec := { name := "i", uid := 1, kind := .real }
  let j : AxisSpec := { name := "j", uid := 2, kind := .real }
  let rp : ResolvedProgram :=
    { decls := [.tensor "Y" [i, j]]
    , env := ({} : DeclEnv).insert "Y" (.tensor "Y" [i, j])
    , extNames := ∅
    , stmts := [.assign "Y" [.free i] { body := { terms := [] }, nonlin := .identity }] }
  match checkReadRanks rp |>.run 0 with
  | .error (.rankMismatch "Y" 2 1) _ => pure ()
  | .error e _ => throwError s!"wrong declared destination under-rank error: {repr e}"
  | .ok _ _ => throwError "expected declared destination under-rank rejection"

run_cmd do
  let i : AxisSpec := { name := "i", uid := 1, kind := .real }
  let j : AxisSpec := { name := "j", uid := 2, kind := .real }
  let rp : ResolvedProgram :=
    { decls := [.tensor "Y" [i]]
    , env := ({} : DeclEnv).insert "Y" (.tensor "Y" [i])
    , extNames := ∅
    , stmts := [.assign "Y" [.free i, .free j] { body := { terms := [] }, nonlin := .identity }] }
  match checkReadRanks rp |>.run 0 with
  | .error (.rankMismatch "Y" 1 2) _ => pure ()
  | .error e _ => throwError s!"wrong declared destination over-rank error: {repr e}"
  | .ok _ _ => throwError "expected declared destination over-rank rejection"

-- Task 4.1 fixture 4: the SAME wrong-rank read, plus duplicate `W` declarations. `resolveDecls`
-- runs before `checkReadRanks`, so the duplicate declaration is reported and the (still present,
-- still wrong) read rank is never reached — the distinguishing fixture for that order.
run_cmd do
  let ax (nm : String) : AxisSpec := { name := nm, uid := 0, kind := .real }
  let p : TLProgram := {
    decls := [.tensor "W" [ax "i", ax "k"], .tensor "W" [ax "i", ax "k"]],   -- declared TWICE
    stmts := [.assign "Y" [.free (ax "i")]
      { body := { terms := [{ factors := [
            .read "W" [.axis (ax "i")] ] }] },  -- read rank 1, still wrong
        nonlin := .identity }] }
  match (assignUIDs p >>= resolveDecls >>= checkReadRanks) |>.run 0 with
  | .error (.duplicateTensorDecl "W") _ => pure ()
  | .error e _ => throwError s!"expected duplicateTensorDecl before rankMismatch, got: {repr e}"
  | .ok _ _    => throwError "expected duplicateTensorDecl for doubly-declared W"

-- checkReadRanks: external tensor with consistent read arity passes through.
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let readX n : Factor := .read "X" (List.replicate n (.axis ax))
  let mkStmt (nm : String) (n : Nat) : Stmt :=
    .assign nm [] { body := { terms := [{ factors := [readX n] }] }, nonlin := .identity }
  let rp : ResolvedProgram := {
    decls := [], env := {}, extNames := insert "X" ∅,
    stmts := [mkStmt "A" 2, mkStmt "B" 2] }
  match checkReadRanks rp |>.run 0 with
  | .ok _ _    => pure ()
  | .error e _ => throwError s!"consistent external reads should not error: {repr e}"

-- checkReadRanks: external tensor with conflicting read arities ⇒ rankMismatch.
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let readX n : Factor := .read "X" (List.replicate n (.axis ax))
  let mkStmt (nm : String) (n : Nat) : Stmt :=
    .assign nm [] { body := { terms := [{ factors := [readX n] }] }, nonlin := .identity }
  let rp : ResolvedProgram := {
    decls := [], env := {}, extNames := insert "X" ∅,
    stmts := [mkStmt "A" 2, mkStmt "B" 1] }   -- first read rank 2, second rank 1
  match checkReadRanks rp |>.run 0 with
  | .error (.rankMismatch "X" 2 1) _ => pure ()
  | .error e _                       => throwError s!"wrong error: {repr e}"
  | .ok _ _                          => throwError "expected rankMismatch for inconsistent external reads"

-- checkReadRanks: over-indexed read of a produced-but-undeclared intermediate ⇒ rankMismatch
-- (Track A #1 guard: T produced rank 1, read at arity 2, no declaration to justify the higher rank).
run_cmd do
  let i : AxisSpec := { name := "i", uid := 0, kind := .real }
  let k : AxisSpec := { name := "k", uid := 1, kind := .real }
  let rp : ResolvedProgram := {
    decls := [], env := {}, extNames := insert "A" ∅,
    stmts := [
      .assign "T" [.free i]
        { body := { terms := [{ factors := [.read "A" [.axis i]] }] }, nonlin := .identity },
      .assign "Y" [.free i, .free k]
        { body := { terms := [{ factors := [.read "T" [.axis i, .axis k]] }] }, nonlin := .identity } ] }
  match checkReadRanks rp |>.run 0 with
  | .error (.rankMismatch "T" 1 2) _ => pure ()
  | .error e _                       => throwError s!"wrong error: {repr e}"
  | .ok _ _                          => throwError "expected rankMismatch for over-indexed intermediate read"

-- checkReadRanks: reading the produced intermediate at its produced rank passes.
run_cmd do
  let i : AxisSpec := { name := "i", uid := 0, kind := .real }
  let rp : ResolvedProgram := {
    decls := [], env := {}, extNames := insert "A" ∅,
    stmts := [
      .assign "T" [.free i]
        { body := { terms := [{ factors := [.read "A" [.axis i]] }] }, nonlin := .identity },
      .assign "Y" [.free i]
        { body := { terms := [{ factors := [.read "T" [.axis i]] }] }, nonlin := .identity } ] }
  match checkReadRanks rp |>.run 0 with
  | .ok _ _    => pure ()
  | .error e _ => throwError s!"correct-arity intermediate read should pass: {repr e}"

-- checkReadRanks: reading an affine-LHS (→ scatter) producer at its SLOT rank passes the guard —
-- the produced rank of an affine LHS is its slot count (e.g. Out[2*i,2*i] ⇒ 2), not its free-axis
-- count (0). Regression for the guard's scatter-rank handling.
run_cmd do
  let i : AxisSpec := { name := "i", uid := 0, kind := .real }
  let a : AxisSpec := { name := "a", uid := 2, kind := .real }
  let b : AxisSpec := { name := "b", uid := 3, kind := .real }
  let rp : ResolvedProgram := {
    decls := [], env := {}, extNames := insert "X" ∅,
    stmts := [
      .assign "Out" [.affine (.scale 2 i), .affine (.scale 2 i)]
        { body := { terms := [{ factors := [.read "X" [.axis i]] }] }, nonlin := .identity },
      .assign "Z" [.free a, .free b]
        { body := { terms := [{ factors := [.read "Out" [.axis a, .axis b]] }] }, nonlin := .identity } ] }
  match checkReadRanks rp |>.run 0 with
  | .ok _ _    => pure ()
  | .error e _ => throwError s!"reading affine-scatter output at slot rank should pass: {repr e}"

-- checkDtypes: predicate tensor with non-identity nonlin ⇒ predicateNonlin.
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let s : Stmt := .assign "P" [.free ax]
    { body := { terms := [] }, nonlin := .pointwise .relu }  -- ← relu on a predicate
  let env : DeclEnv := ({} : Std.HashMap String Decl).insert "P" (.predicate "P" [ax])
  let rp : ResolvedProgram := { decls := [], env, extNames := ∅, stmts := [s] }
  match checkDtypes rp |>.run 0 with
  | .error (.predicateNonlin "P") _ => pure ()
  | .error e _                      => throwError s!"wrong error: {repr e}"
  | .ok _ _                         => throwError "expected predicateNonlin for relu on predicate output"

-- checkDtypes: predicate tensor with identity nonlin passes through.
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let s : Stmt := .assign "P" [.free ax]
    { body := { terms := [] }, nonlin := .identity }
  let env : DeclEnv := ({} : Std.HashMap String Decl).insert "P" (.predicate "P" [ax])
  let rp : ResolvedProgram := { decls := [], env, extNames := ∅, stmts := [s] }
  match checkDtypes rp |>.run 0 with
  | .ok _ _    => pure ()
  | .error e _ => throwError s!"predicate with identity should not error: {repr e}"

-- Task 4.1 fixture 6: MaxReduceTest's predicate max-aggregation rejection, made pointwise as well.
-- Both invariants are violated; nonlinearity is checked FIRST, so `predicateNonlin` is the reported
-- diagnostic — the distinguishing fixture for that order (shared by `checkDtypes` and
-- `prepareEvalPlan`'s direct-schedule check through `checkPredicateOutput`).
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let s : Stmt := .assign "P" [.free ax]
    { body := { terms := [] }, nonlin := .pointwise .relu, agg := .max }
  let env : DeclEnv := ({} : Std.HashMap String Decl).insert "P" (.predicate "P" [ax])
  let rp : ResolvedProgram := { decls := [], env, extNames := ∅, stmts := [s] }
  match checkDtypes rp |>.run 0 with
  | .error (.predicateNonlin "P") _ => pure ()
  | .error e _ => throwError s!"expected predicateNonlin before predicateAgg, got: {repr e}"
  | .ok _ _    => throwError "expected predicateNonlin for a pointwise max-agg predicate output"

-- S3b T4: `checkDtypes` (the SOURCE pipeline) carries the same per-statement tropical rule as
-- `checkScheduledDtypes`. Donor: fixture 6 above (programmatic statement, hand-built `DeclEnv`).
-- A max/min-annotated statement with a non-identity nonlinearity is `tropicalNonlin`.
private def tropicalStmtResult (nm : String) (nl : Nonlin) (ag : AggOp) (pred : Bool := false) :
    Except CompileError Unit :=
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let s : Stmt := .assign nm [.free ax]
    { body := { terms := [{ factors := [.read "X" [.axis ax]] }] }, nonlin := nl, agg := ag }
  let env : DeclEnv :=
    if pred then ({} : Std.HashMap String Decl).insert nm (.predicate nm [ax]) else {}
  let rp : ResolvedProgram := { decls := [], env, extNames := ∅, stmts := [s] }
  match checkDtypes rp |>.run 0 with
  | .ok _ _    => .ok ()
  | .error e _ => .error e

#guard tropicalStmtResult "M" (.pointwise .relu) .max == .error (.tropicalNonlin "M")
#guard tropicalStmtResult "M" (.pointwise .relu) .min == .error (.tropicalNonlin "M")
#guard tropicalStmtResult "M" (.axiswise .softmax none) .max == .error (.tropicalNonlin "M")
-- neighbours: the same nonlinearity on a `sum`, and `max`/`min` with identity, are accepted
#guard tropicalStmtResult "M" (.pointwise .relu) .sum == .ok ()
#guard tropicalStmtResult "M" .identity .max == .ok ()
#guard tropicalStmtResult "M" .identity .min == .ok ()
-- a predicate destination is `bool`, not tropical: relu + max reports the predicate rule, which runs
-- first (`predicateNonlin`, then `predicateAgg`), never `tropicalNonlin`
#guard tropicalStmtResult "P" (.pointwise .relu) .max (pred := true) == .error (.predicateNonlin "P")
#guard tropicalStmtResult "P" .identity .max (pred := true) == .error (.predicateAgg "P")

-- The `TLProgram.compile` path reaches the same rule (a programmatic statement: `relu(maxreduce ..)`
-- has no surface form).
run_cmd do
  let ax : AxisSpec := { name := "i", uid := 1, kind := .real }
  let p : TLProgram :=
    { decls := [.tensor "M" [ax]]
    , stmts := [.assign "M" [.free ax]
        { body := { terms := [{ factors := [.read "X" [.axis ax]] }] }
        , nonlin := .pointwise .relu, agg := .max }] }
  match p.compile |>.run 0 with
  | .error (.tropicalNonlin "M") _ => pure ()
  | .error e _ => throwError s!"compile: wrong error: {repr e}"
  | .ok _ _    => throwError "compile: expected tropicalNonlin, compile succeeded"

private def baseScatterScan : TLProgram := tlprog!{
  iter l = 3
  S[2 * i, 0] := X[i]
  S[i, l + 1] := S[i, l]
}

private def recurScatterScan : TLProgram := tlprog!{
  iter l = 3
  S[i, 0] := X[i]
  S[2 * i, l + 1] := S[i, l]
}

-- The source-shaped affine assignment reaches `lowerArith`, becomes `.scatter`, and survives
-- `finalizeScans` in the base list.
#guard match baseScatterScan.compileToScheduled.run 0 with
  | .ok { stmts := [.scan _ _ [.scatter ..] [.assign ..] _], .. } _ => true
  | _ => false

-- The same reachability is pinned independently for the recurrence list.
#guard match recurScatterScan.compileToScheduled.run 0 with
  | .ok { stmts := [.scan _ _ [.assign ..] [.scatter ..] _], .. } _ => true
  | _ => false

/-! ### A `(where …)` mask over a scan axis inside a recurrence body

A softmax/normalize mask is evaluated over the statement's own `.free`/`.freeNorm` output axes PLUS,
inside a recurrence body (a state's step statement, or a per-step intermediate), the LIVE coordinates
of the statement's own scan component: `softmax(where s ≤ t)` inside the `t` scan means `s ≤ t` at the
CURRENT step, on the reference evaluator and the checked plan alike (step-aware masks; plan side:
`RawAxiswisePlan.maskContextRank`). A mask over the scan axis in a POST-SCAN statement sees it as an
ordinary axis. Still refused (`maskAxisNotOutput`: the statement, the axis): a BASE statement's mask over
its pinned scan axis, a contracted axis, an unbound axis. -/

private def maskInterScanAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  Pa[j.]     := softmax(where j ≤ l)(S[j, l])
  S[j, l +1] := Pa[j] }

private def maskStepScanAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where l ≤ 1)(S[j, l]) }

private def maskInterOtherAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  Pa[j.]     := softmax(where j ≤ 1)(S[j, l])
  S[j, l +1] := Pa[j] }

private def maskStepOtherAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where j ≤ 1)(S[j, l]) }

-- A STEP statement whose mask mentions the scan axis AND an output axis in one predicate.
private def maskStepScanAndOutput : TLProgram := tlprog!{ iter l = 3
  S[j, 0]      := X[j]
  S[j., l +1]  := softmax(where j ≤ l)(S[j, l]) }

private def maskPostScanAxis : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  Sm[j, l.]  := softmax(where l ≤ 1)(S[j, l]) }

-- Two scans. In the layer scan `l` the time axis `t` of the EARLIER scan is an ordinary (free) axis of the
-- state, so a mask over `t` sees its real coordinate and is legal; a mask over the scan's own `l` sees the
-- live `l` step coordinate and is legal too.
-- (Here `t` is a `.free` slot of `Zz`, so this program is accepted under either visibility rule; it does NOT
-- decide that only the statement's own scan axes count. `maskStepEarlierScanAxis` below decides that.)
private def maskOtherScanAxisFree : TLProgram := tlprog!{ iter t = 3
  iter l = 2
  H[d, 0]        := H0[d]
  H[d, t +1]     := H[d, t] · A[d]
  Zz[t, d, 0]    := H[d, t]
  Zz[t, d., l +1] := softmax(where t ≤ 1)(Zz[t, d, l]) }

-- The negative half of the same rule: `Z` does not carry `t` (it reads the `t` scan only through the pinned
-- read `H[d, 2]`), so `t` is neither an output axis of the `l`-scan step statement nor that scan's own axis.
-- The mask over `t` is refused; the neighbour masking the statement's own `l` is accepted.
private def maskStepEarlierScanAxis : TLProgram := tlprog!{ iter t = 3
  iter l = 2
  H[d, 0]      := H0[d]
  H[d, t +1]   := H[d, t] · A[d]
  Zp[d]        := H[d, 2]
  Z[d, 0]      := Zp[d]
  Z[d., l +1]  := softmax(where t ≤ 1)(Z[d, l]) }

private def maskStepOwnAxisSameShape : TLProgram := tlprog!{ iter t = 3
  iter l = 2
  H[d, 0]      := H0[d]
  H[d, t +1]   := H[d, t] · A[d]
  Zp[d]        := H[d, 2]
  Z[d, 0]      := Zp[d]
  Z[d., l +1]  := softmax(where l ≤ 1)(Z[d, l]) }

private def maskOwnAxisAfterScan : TLProgram := tlprog!{ iter t = 3
  iter l = 2
  H[d, 0]        := H0[d]
  H[d, t +1]     := H[d, t] · A[d]
  Zz[t, d, 0]    := H[d, t]
  Zz[t, d., l +1] := softmax(where l ≤ 1)(Zz[t, d, l]) }

-- A BASE statement: the scan axis is pinned to the base's literal, but the mask basis does not carry that
-- pin (no live step coordinate exists in a base), so the mask would read coordinate 0. That is right for
-- a base at 0 and wrong for a base at 1, so both are refused.
private def maskBaseAtZero : TLProgram := tlprog!{ iter l = 3
  S[j., 0]     := softmax(where l ≤ 0)(X[j])
  S[j, l +1]   := S[j, l] }

private def maskBaseAtOne : TLProgram := tlprog!{ iter l = 3
  S[j., 1]     := softmax(where l ≤ 0)(X[j])
  S[j, l +1]   := S[j, l] }

-- A mask over a pinned base coordinate is refused at 0 too: the axis is not an output axis, so the mask
-- has no column for it. (It happened to read the right value, 0, before; the rule is now uniform.)
#guard compileErrOf maskBaseAtZero == some (.maskAxisNotOutput "S" "l")
#guard compileErrOf maskBaseAtOne == some (.maskAxisNotOutput "S" "l")
#guard compileErrOf maskOtherScanAxisFree == none
#guard compileErrOf maskStepEarlierScanAxis == some (.maskAxisNotOutput "Z" "t")
#guard compileErrOf maskStepOwnAxisSameShape == none
-- Step-aware masks over the statement's own scan axis: ACCEPTED (they see the live step coordinate).
#guard compileErrOf maskOwnAxisAfterScan == none
#guard layoutOf maskInterScanAxis == .ok ["scan base=[S] body=[Pa, S]"]
#guard layoutOf maskStepScanAxis == .ok ["scan base=[S] body=[S]"]
#guard compileErrOf maskInterScanAxis == none
#guard compileErrOf maskStepScanAxis == none
#guard layoutOf maskStepScanAndOutput == .ok ["scan base=[S] body=[S]"]
#guard compileErrOf maskStepScanAndOutput == none
-- Neighbours over ordinary axes: the nearest legal programs (unchanged).
#guard layoutOf maskInterOtherAxis == .ok ["scan base=[S] body=[Pa, S]"]
#guard layoutOf maskStepOtherAxis == .ok ["scan base=[S] body=[S]"]
#guard layoutOf maskPostScanAxis == .ok ["scan base=[S] body=[S]", "plain Sm"]
#guard compileErrOf maskPostScanAxis == none

-- Not scan-specific: a mask is evaluated over the statement's own `.free`/`.freeNorm` output axes, so a
-- mask over ANY other axis (a contracted axis, an axis the statement does not carry) FORMERLY read
-- coordinate 0 on both backends (`where k ≥ 1` masked everything, `where k ≤ 5` masked nothing); that was the
-- former behaviour. Refused at the source.
private def maskContractedAxis : TLProgram := tlprog!{
  Y[s.] := softmax(where k ≥ 1)(W[s, k] · x[k]) }

private def maskUnboundAxis : TLProgram := tlprog!{
  Y[s.] := softmax(where z ≥ 1)(W[s]) }

-- Accept neighbours: the same statements masked over their own output axis.
private def maskOutputAxisContracted : TLProgram := tlprog!{
  Y[s.] := softmax(where s ≥ 1)(W[s, k] · x[k]) }

private def maskOutputAxisPlain : TLProgram := tlprog!{
  Y[q, s.] := normalize(where s ≠ 0)(A[q, s]) }

#guard compileErrOf maskContractedAxis == some (.maskAxisNotOutput "Y" "k")
#guard compileErrOf maskUnboundAxis == some (.maskAxisNotOutput "Y" "z")
#guard compileErrOf maskOutputAxisContracted == none
#guard compileErrOf maskOutputAxisPlain == none

/-! ### `finalizeScans` check precedence

`finalizeScans` raises the FIRST of these, in this order, when a program has several defects: (1) a per-step
intermediate spanning several components (`shapeMismatch`); then, COMPONENT BY COMPONENT in order of first appearance,
(2) `inconsistentScanAxes`, (3) per state recurrence in source order, `missingBaseCase` and then `causalityViolation`
(so an earlier state's causality defect beats a later state's missing base), (4) causality of a per-step intermediate,
(5) `scanProjectionUnsupported`; then (6) a post statement reading an intermediate (`readsPerStepIntermediate`), (7) a
statement reading ANOTHER component's intermediate (`readsPerStepIntermediate`), (8) `maskAxisNotOutput`. Each fixture
has two defects, the earlier one listed LAST in the source where the layout allows, so source order cannot decide. -/

private def isInconsistentAxes (p : TLProgram) : Bool :=
  match layoutOf p with
  | .error (.inconsistentScanAxes _) => true
  | _ => false

private def precSpanNoBase : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l]
  H[j, m +1] := Z[j]
  Z[j]       := S[j, 2] · H[j, 1] }

private def precAxesNoBase : TLProgram := tlprog!{ iter r = 2, c = 2
  H[j, 0]       := X[j]
  H[j, c +1]    := H[j, c]
  G[r +1, c +1] := G[r, c] + A[r, c] }

private def precCausalThenMissing : TLProgram := tlprog!{ iter l = 3
  G[j, 0]    := X[j]
  G[j, l +1] := G[j, l] + Y[j, l + 1]
  H[j, l +1] := H[j, l] }

private def precMissingThenCausal : TLProgram := tlprog!{ iter l = 3
  G[j, 0]    := X[j]
  H[j, l +1] := H[j, l]
  G[j, l +1] := G[j, l] + Y[j, l + 1] }

private def precStateThenInterCausal : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  T[j]       := S[j, l] · Y[j, l + 1]
  S[j, l +1] := S[j, l] · T[j] · Y2[j, l + 1] }

private def precInterCausalThenProjection : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l]    := maxreduce(Y[j, l])
  T[j]       := S[j, l] · Y2[j, l + 1]
  S[j, l +1] := S[j, l] · T[j] }

private def precProjectionThenPostRead : TLProgram := tlprog!{ iter l = 3
  S[j, 0]    := X[j]
  S[j, l]    := maxreduce(Y[j, l])
  T[j]       := S[j, l]
  S[j, l +1] := S[j, l] · T[j]
  M[j]       := T[j] }

private def precPostReadThenCrossRead : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  Tm[j]      := S[j, l] · A[j]
  S[j, l +1] := Tm[j]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] · Tm[j]
  Z[j]       := Tm[j] }

private def precCrossReadThenMask : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  Tm[j]      := S[j, l] · A[j]
  S[j, l +1] := Tm[j]
  H[j, 0]    := X[j]
  H[j, m +1] := H[j, m] · Tm[j]
  Y[s.]      := softmax(where z ≥ 1)(W[s]) }

-- Component order: the first scan's causality defect beats the second scan's missing base, and the other way
-- round when the defective scans swap places (a check-by-check order would say `missingBaseCase` both times).
private def precCompOne : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] + Y[j, l + 1]
  H[j, m +1] := H[j, m] }

private def precCompTwo : TLProgram := tlprog!{ iter l = 3
  iter m = 2
  H[j, m +1] := H[j, m]
  S[j, 0]    := X[j]
  S[j, l +1] := S[j, l] + Y[j, l + 1] }

#guard layoutOf precSpanNoBase ==
  .error (.shapeMismatch "Z: per-step intermediate spans multiple scan components" "a single scan component")
#guard isInconsistentAxes precAxesNoBase
#guard layoutOf precCausalThenMissing == .error (.causalityViolation "G")
#guard layoutOf precMissingThenCausal == .error (.missingBaseCase "H")
#guard layoutOf precStateThenInterCausal == .error (.causalityViolation "S")
#guard layoutOf precInterCausalThenProjection == .error (.causalityViolation "T")
#guard layoutOf precProjectionThenPostRead == .error (.scanProjectionUnsupported "S")
#guard layoutOf precPostReadThenCrossRead == .error (.readsPerStepIntermediate "Z" "Tm")
#guard layoutOf precCrossReadThenMask == .error (.readsPerStepIntermediate "H" "Tm")
#guard layoutOf precCompOne == .error (.causalityViolation "S")
#guard layoutOf precCompTwo == .error (.missingBaseCase "H")

private def orphanScanBase : TLProgram := tlprog!{ iter l = 3
  tensor f64 X(j)
  tensor f64 S(j, l)
  S[j, 0] := X[j] }

private def orphanScanInter : TLProgram := tlprog!{
  tensor f64 S(j, l)
  tensor f64 T(j)
  S[j, 0] := T[j]
  T[j] := S[j, 0] }

private def orphanScanNeighbour : TLProgram :=
  { orphanScanBase with stmts := orphanScanBase.stmts ++
      (tlprog!{ S[j, l + 1] := S[j, l] }).stmts }

private def orphanBeforeMissingBase : TLProgram := tlprog!{ iter m = 2
  S[j, 0] := X[j]
  H[j, m + 1] := H[j, m] }

private def orphanBeforeMask : TLProgram := tlprog!{
  S[j, 0] := X[j]
  Y[s.] := softmax(where z ≥ 1)(W[s]) }

-- A recurrence-free component must not fabricate empty axes; scratch does not supply a state.
#guard compileErrOf orphanScanBase == some (.emptyScanOutputs "S")
#guard compileErrOf orphanScanInter == some (.emptyScanOutputs "S")
#guard layoutOf orphanBeforeMissingBase == .error (.missingBaseCase "H")
#guard layoutOf orphanBeforeMask == .error (.maskAxisNotOutput "Y" "z")

-- Adding only the recurrence preserves the complete node, including adopted base axes and affinity.
run_cmd do
  match (orphanScanNeighbour.toChecked >>= lowerArith).run 0,
      orphanScanNeighbour.compileToScheduled.run 0 with
  | .ok lp _, .ok sched _ =>
    match lp.stmts, sched.stmts with
    | [base, step], [.node node] =>
      let axes := step.iterInfo.map (·.axis)
      unless node.name == "S" && node.axes == axes &&
          node.base == [base.adoptBaseIterAxes step] && node.recur == [step] && node.isAffine do
        throwError "recurrence-bearing scan node changed"
    | _, _ => throwError "expected one complete recurrence-bearing scan node"
  | _, _ => throwError "nearest recurrence-bearing neighbour must compile"

private def uidGuardScan : TLProgram :=
  let j : AxisSpec := { name := "j", uid := 0, kind := .real }
  let l : AxisSpec := { name := "l", uid := 0, kind := .nat }
  let declaredOnly : AxisSpec := { name := "declOnly", uid := 0, kind := .real }
  let iterOnly : AxisSpec := { name := "iterOnly", uid := 0, kind := .nat }
  let read (nm : String) (indices : List IdxExpr) : RHSExpr :=
    { body := { terms := [{ factors := [.read nm indices] }] }, nonlin := .identity }
  { decls := [.axis j (some 2), .iter l 3, .axis declaredOnly (some 4), .iter iterOnly 2,
      .tensor "X" [j], .tensor "S" [j, l]]
  , stmts := [
      .assign "S" [.free j, .iterAt l 0] (read "X" [.axis j]),
      .assign "S" [.free j, .iterNext l] (read "S" [.axis j, .axis l]),
      .assign "K" [.affine (.const 3)] (read "X" [.axis j])] }

private def uidGuardDeclAxes (decls : List Decl) : List AxisSpec :=
  decls.flatMap fun d =>
    (Decl.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) d).run

run_cmd do
  for start in [0, 7] do
    match (assignUIDs uidGuardScan).run start with
    | .error e _ => throwError s!"scan UID assignment failed: {repr e}"
    | .ok lp _ =>
      let declared := uidGuardDeclAxes lp.decls
      let uids := lp.stmts.flatMap Stmt.uids ++ declared.map (·.uid)
      unless uids.all (· != 0) do
        throwError s!"assigned scan or declaration contains zero UID: {uids}"
      unless (declared.map (·.name)).eraseDups.length == 4 && uids.eraseDups.length == 4 do
        throwError "expected four distinct assigned axes, including declaration-only axes"
      let axes := declared ++ lp.stmts.flatMap (fun s =>
        (Stmt.traverseAxes (f := ConstL (List AxisSpec)) (fun a => ⟨[a]⟩) s).run)
      for a in axes do
        for b in axes do
          unless (a.name == b.name) == (a.uid == b.uid) do
            throwError s!"assigned axis identity mismatch: {repr a} / {repr b}"

run_cmd do
  for start in [0, 7] do
    match (lowerConstSlots [.affine (.const 3)]).run start with
    | .error e _ => throwError s!"constant lowering failed: {repr e}"
    | .ok ([.affine (.affine 3 [(1, synthetic)])], [.axis declared (some 1)]) _ =>
      unless synthetic.uid != 0 do throwError "constant lowering minted UID 0"
      unless synthetic == declared && synthetic.kind == .nat do
        throwError "synthetic slot and sized declaration must share the same natural axis"
    | .ok result _ => throwError s!"unexpected constant lowering result: {repr result}"
  let lowerAssigned : FreshM (List UID × List Decl) := do
    let rp ← uidGuardScan.toChecked
    let assigned := rp.stmts.flatMap Stmt.uids ++ (uidGuardDeclAxes rp.decls).map (·.uid)
    let lp ← lowerArith rp
    return (assigned, lp.decls.drop rp.decls.length)
  match lowerAssigned.run 0 with
  | .error e _ => throwError s!"assigned constant lowering failed: {repr e}"
  | .ok (assigned, extraDecls) _ =>
    match uidGuardDeclAxes extraDecls with
    | [synthetic] =>
      unless synthetic.uid != 0 && !assigned.contains synthetic.uid do
        throwError "synthetic axis must be non-zero and fresh relative to every assigned axis"
    | _ => throwError "expected one synthetic constant axis"

run_cmd do
  match uidGuardScan.toFinalized.run 0 with
  | .error e _ => throwError s!"finalized UID fixture must be admitted: {repr e}"
  | .ok sp _ =>
    let scanAxes := sp.stmts.flatMap (fun | .node n => n.axes | .plain _ => [])
    let declared := uidGuardDeclAxes sp.decls
    let statementUIDs := (sp.stmts.flatMap ScanStmt.sourceStmts).flatMap Stmt.uids
    let uids := scanAxes.map (·.uid) ++ declared.map (·.uid) ++ statementUIDs
    unless scanAxes.length == 1 && (declared.map (·.uid)).eraseDups.length == 5 do
      throwError "expected one scan axis and all four source axes plus the synthetic axis"
    unless uids.all (· != 0) do
      throwError s!"finalized scan axes, statements or declarations contain zero UID: {uids}"

-- Concrete UID 0 is valid downstream; only front-end assignment and minting outputs are guarded.
run_cmd do
  let concreteAxis : AxisSpec := { name := "j", uid := 0, kind := .real }
  let stmt : Stmt := .assign "Y" [.free concreteAxis]
    { body := { terms := [{ factors := [.read "X" [.axis concreteAxis]] }] }, nonlin := .identity }
  let sched : ScheduledProgram :=
    { decls := [], stmts := [.plain stmt], env := {}, extNames := insert "X" ∅, explicitSizes := {} }
  match validateScheduled sched with
  | .error e => throwError s!"concrete downstream UID 0 must remain legal: {repr e}"
  | .ok checked =>
    unless ((checked.program.stmts.flatMap ScanStmt.sourceStmts).flatMap Stmt.uids).contains 0 do
      throwError "downstream control must retain its concrete UID 0"

end LeanNCD
