import LeanNCD.DSL.Ast
import LeanNCD.DSL.Target
import Std.Data.HashMap
import Mathlib.Data.Finset.Basic

namespace LeanNCD
open Std

-- `DeclEnv` and its duplicate-rejecting builder `buildDeclEnv` now live in `DSL/Ast.lean` (the
-- AST leaf), the lowest module every caller reaches (the move originally avoided a
-- `ScheduledValidation → Structural → Eval.Contract` cycle, since removed). They are re-exported here by
-- this module's `import LeanNCD.DSL.Ast`; every caller's spelling is unchanged.

/-- A statement after finalizeScans grouped iterAt/iterNext pairs into Scan nodes.
    `scanPre` carries a pre-built step morphism (the `Stmt.recurMorphism` escape hatch, E2c);
    the trailing `Bool` on `scan` is the ScanAffine flag. -/
inductive ScanStmt
  | plain   : Stmt → ScanStmt
  | scan    : String → List AxisSpec → List Stmt → List Stmt → Bool → ScanStmt  -- axis list, final Bool = isAffine
  | scanPre : String → AxisSpec → ThreadedComposed → ScanStmt              -- recurMorphism case
  deriving Inhabited

/-! ### `ScanStmt` accessors

Declared once, here, beside the type: `RouteFragments`, `Collect`, `Lowering`, `ScheduledValidation`,
`MaskPropagation` all read them. -/

/-- Tensor names a `ScanStmt` writes (its LHS name(s)). -/
def ScanStmt.writes : ScanStmt → List String
  | .plain s        => [s.lhsName]
  | .scan _ _ b r _ => (b.map Stmt.lhsName ++ r.map Stmt.lhsName).eraseDups
  | .scanPre nm _ _ => [nm]

/-- Tensor names a `ScanStmt` publishes after execution. Recurrence-only destinations are
    block-local scratch, not scan outputs. -/
def ScanStmt.outputs : ScanStmt → List String
  | .plain s        => [s.lhsName]
  | .scan _ _ b r _ => (b.map Stmt.lhsName).filter (fun n => (r.map Stmt.lhsName).contains n)
  | .scanPre nm _ _ => [nm]

/-- Tensor names a `ScanStmt` reads. -/
def ScanStmt.reads : ScanStmt → List String
  | .plain s        => s.readNames
  | .scan _ _ b r _ => (b.flatMap Stmt.readNames ++ r.flatMap Stmt.readNames).eraseDups
  | .scanPre _ _ _  => []

/-- Source statements carried by a scheduled node, in source order. `.scanPre` has no `Stmt`
    payload. Shared by every scheduled lifting of a source statement invariant so their coverage
    and scan `base ++ recur` order cannot drift. -/
def ScanStmt.sourceStmts : ScanStmt → List Stmt
  | .plain s => [s]
  | .scan _ _ base recur _ => base ++ recur
  | .scanPre .. => []

/-- The read factors that become this step's input wires. For `.scan`, ALL base+recur reads with
    **self-reads excluded** (a read whose name the step itself writes is the recurrence, internal to
    the scan generator — not a routing wire); the surviving reads are the initial states (`base`) and
    per-step inputs (`recur`). For `.plain`, the stmt's reads verbatim (a self-read there is a genuine
    cycle, left in so the acyclicity guard rejects it). `.scanPre` has none. -/
def ScanStmt.inputReadFactors (sc : ScanStmt) : List (String × List IdxExpr) :=
  match sc with
  | .plain s        => s.readFactors
  | .scan _ _ b r _ =>
      let ws := sc.writes
      (b.flatMap Stmt.readFactors ++ r.flatMap Stmt.readFactors).filter (fun rf => !ws.contains rf.1)
  | .scanPre _ _ _  => []

structure LabeledProgram where
  decls : List Decl
  stmts : List Stmt           -- every AxisSpec.uid is fresh & non-zero

structure ResolvedProgram where
  decls      : List Decl
  stmts      : List Stmt
  env        : DeclEnv
  extNames   : Finset String  -- externally declared (input) tensor names
  /-- Scan-dependence MARKERS (`desugarStateScatter`): a generated scratch name with the iteration axes it must be
  treated as depending on, though its right-hand side reads no scan-dependent name (an externally driven state scatter). -/
  scanSeeds  : List (String × List UID) := []

structure LoweredProgram where
  decls    : List Decl
  stmts    : List Stmt         -- no const/affine IdxExprs in reads
  env      : DeclEnv
  extNames : Finset String
  scanSeeds : List (String × List UID) := []  -- carried from `ResolvedProgram` unchanged

structure ScanProgram where
  decls    : List Decl
  stmts    : List ScanStmt     -- iterAt/iterNext grouped
  env      : DeclEnv
  extNames : Finset String

structure ScheduledProgram where
  decls    : List Decl
  stmts    : List ScanStmt     -- live stmts, topological order: producers precede consumers
  env      : DeclEnv
  extNames : Finset String
  explicitSizes : HashMap UID Nat  -- axis sizes pinned by `axis … = n` or `iter … = n` decls (seed for inferAxisSizes)

example : ScanStmt := .plain (.assign "x" [] { body := { terms := [] }, nonlin := .identity })

end LeanNCD
