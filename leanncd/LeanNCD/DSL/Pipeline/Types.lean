import LeanNCD.DSL.Ast
import LeanNCD.DSL.Target
import Std.Data.HashMap

namespace LeanNCD
open Std

-- `DeclEnv` and its duplicate-rejecting builder `buildDeclEnv` now live in `DSL/Ast.lean` (the
-- AST leaf), so the direct evaluator entries can reach them without closing a
-- `ScheduledValidation → Structural → Eval.Contract` import cycle. They are re-exported here by
-- this module's `import LeanNCD.DSL.Ast`; every caller's spelling is unchanged.

/-- A statement after finalizeScans grouped iterAt/iterNext pairs into Scan nodes.
    `scanPre` carries a pre-built step morphism (the `Stmt.recurMorphism` escape hatch, E2c);
    the trailing `Bool` on `scan` is the ScanAffine flag. -/
inductive ScanStmt
  | plain   : Stmt → ScanStmt
  | scan    : String → List AxisSpec → List Stmt → List Stmt → Bool → ScanStmt  -- axis list, final Bool = isAffine
  | scanPre : String → AxisSpec → ThreadedComposed → ScanStmt              -- recurMorphism case
  deriving Inhabited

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

/-- **Deprecated compatibility alias** for `ScanProgram` (§2.1).

    This used to be a distinct structure whose only difference from `ScanProgram` was an
    unenforced prose invariant ("no nonlinearity in `RHSExpr.nonlin`") established by
    `splitNonlins`. Nonlinearities are no longer split before scheduling — the schedule is
    LOGICAL and a nonlinear plain assignment is expanded into a private route fragment at the
    `route` boundary (`Pipeline/RouteFragments.lean`) — so the invariant is neither established
    nor relied on. `schedule` accepts the post-`finalizeScans` logical `ScanProgram` directly.

    Retained only so the regression-only `splitNonlins` callers keep reading naturally. New code
    should say `ScanProgram`. -/
abbrev LinearProgram := ScanProgram

structure ScheduledProgram where
  decls    : List Decl
  stmts    : List ScanStmt     -- live stmts, topological order: producers precede consumers
  env      : DeclEnv
  extNames : Finset String
  explicitSizes : HashMap UID Nat  -- axis sizes pinned by `axis … = n` or `iter … = n` decls (seed for inferAxisSizes)

example : ScanStmt := .plain (.assign "x" [] { body := { terms := [] }, nonlin := .identity })

end LeanNCD
