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

/-- One scan node: the base statements (the `iterAt` cases) and the recurrence body (state recurrences and the per-step
    intermediates they read, in source order) over the axes `axes` (step slot order). `name` is the first body (else
    base) statement's tensor, `isAffine` the ScanAffine flag (Prop 8.7). A step's role is not stored: it is its own
    shape (a state recurrence has an `iterNext` slot, an intermediate has no iteration slot), and the state NAMES are
    `ScanNode.stateNames`, the one definition both backends read. -/
structure ScanNode where
  name     : String
  axes     : List AxisSpec
  base     : List Stmt
  recur    : List Stmt
  isAffine : Bool
  deriving Inhabited

/-- A statement after finalizeScans grouped iterAt/iterNext pairs into Scan nodes. Written `.scan name axes base recur
    isAffine` (`ScanStmt.scan`, a pattern-capable spelling of `.node ⟨…⟩`). -/
inductive ScanStmt
  | plain   : Stmt → ScanStmt
  | node    : ScanNode → ScanStmt
  deriving Inhabited

/-- The positional spelling of a scan node, usable as a term and in patterns. -/
@[match_pattern] def ScanStmt.scan (name : String) (axes : List AxisSpec) (base recur : List Stmt) (isAffine : Bool) :
    ScanStmt :=
  .node ⟨name, axes, base, recur, isAffine⟩

/-- The scan states: the tensors the base statements initialise. The single definition both backends use (the reference
    evaluator's `evalScan` and the plan compiler's `compileScan` read the state names off the node, nowhere else). -/
def ScanNode.stateNames (n : ScanNode) : List String := (n.base.map Stmt.lhsName).eraseDups

/-! ### `ScanStmt` accessors

Declared once, here, beside the type: `RouteFragments`, `Collect`, `Lowering`, `ScheduledValidation`,
`MaskPropagation` all read them. -/

/-- Tensor names a `ScanStmt` writes (its LHS name(s)). -/
def ScanStmt.writes : ScanStmt → List String
  | .plain s        => [s.lhsName]
  | .scan _ _ b r _ => (b.map Stmt.lhsName ++ r.map Stmt.lhsName).eraseDups

/-- Tensor names a `ScanStmt` publishes after execution. Recurrence-only destinations are
    block-local scratch, not scan outputs. -/
def ScanStmt.outputs : ScanStmt → List String
  | .plain s        => [s.lhsName]
  | .scan _ _ b r _ => (b.map Stmt.lhsName).filter (fun n => (r.map Stmt.lhsName).contains n)

/-- Tensor names a `ScanStmt` reads. -/
def ScanStmt.reads : ScanStmt → List String
  | .plain s        => s.readNames
  | .scan _ _ b r _ => (b.flatMap Stmt.readNames ++ r.flatMap Stmt.readNames).eraseDups

/-- Source statements carried by a scheduled node, in source order. Shared by every scheduled
    lifting of a source statement invariant so their coverage and scan `base ++ recur` order
    cannot drift. -/
def ScanStmt.sourceStmts : ScanStmt → List Stmt
  | .plain s => [s]
  | .scan _ _ base recur _ => base ++ recur

/-- The read factors that become this step's input wires. For `.scan`, ALL base+recur reads with
    **self-reads excluded** (a read whose name the step itself writes is the recurrence, internal to
    the scan generator — not a routing wire); the surviving reads are the initial states (`base`) and
    per-step inputs (`recur`). For `.plain`, the stmt's reads verbatim (a self-read there is a genuine
    cycle, left in so the acyclicity guard rejects it). -/
def ScanStmt.inputReadFactors (sc : ScanStmt) : List (String × List IdxExpr) :=
  match sc with
  | .plain s        => s.readFactors
  | .scan _ _ b r _ =>
      let ws := sc.writes
      (b.flatMap Stmt.readFactors ++ r.flatMap Stmt.readFactors).filter (fun rf => !ws.contains rf.1)

structure LabeledProgram where
  decls : List Decl
  stmts : List Stmt           -- every AxisSpec.uid is fresh & non-zero

/-- The name a diagnostic should show for `nm`: the user's state when `nm` is a scratch `desugarStateScatter` generated for
it (`owners` pairs each scratch with its state), else `nm` itself. A name-pattern rule cannot do this: `Z__scatter` is a
legal user name (a user tensor called that makes the generated scratch `Z__scatter_`). -/
def scratchOwnerName (owners : List (String × String)) (nm : String) : String :=
  (owners.lookup nm).getD nm

structure ResolvedProgram where
  decls      : List Decl
  stmts      : List Stmt
  env        : DeclEnv
  extNames   : Finset String  -- externally declared (input) tensor names
  /-- Scan-dependence MARKERS (`desugarStateScatter`): a generated scratch name with the iteration axes it must be
  treated as depending on, though its right-hand side reads no scan-dependent name (an externally driven state scatter). -/
  scanSeeds  : List (String × List UID) := []
  /-- Each scratch `desugarStateScatter` generated, with the user's state it stands for (see `scratchOwnerName`). -/
  scratchOwners : List (String × String) := []

structure LoweredProgram where
  decls    : List Decl
  stmts    : List Stmt         -- no const/affine IdxExprs in reads
  env      : DeclEnv
  extNames : Finset String
  scanSeeds : List (String × List UID) := []  -- carried from `ResolvedProgram` unchanged
  scratchOwners : List (String × String) := []  -- carried from `ResolvedProgram` unchanged

structure ScanProgram where
  decls    : List Decl
  stmts    : List ScanStmt     -- iterAt/iterNext grouped
  env      : DeclEnv
  extNames : Finset String
  scratchOwners : List (String × String) := []  -- carried unchanged

structure ScheduledProgram where
  decls    : List Decl
  stmts    : List ScanStmt     -- live stmts, topological order: producers precede consumers
  env      : DeclEnv
  extNames : Finset String
  explicitSizes : HashMap UID Nat  -- axis sizes pinned by `axis … = n` or `iter … = n` decls (seed for inferAxisSizes)
  /-- Generated state-scatter scratch -> the user's state, so a diagnostic names the tensor the user wrote
  (`scratchOwnerName`). Display only: nothing but error rendering reads it. Defaults to none for a hand-built schedule. -/
  scratchOwners : List (String × String) := []

example : ScanStmt := .plain (.assign "x" [] { body := { terms := [] }, nonlin := .identity })

end LeanNCD
