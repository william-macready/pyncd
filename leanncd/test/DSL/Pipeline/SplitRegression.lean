-- test/DSL/Pipeline/SplitRegression.lean
-- The pre-flip nonlinearity split (`splitNonlins`), kept ONLY as the OLD leg of the route-equality
-- and diagnostic tests. Moved out of `LeanNCD/DSL/Pipeline/Lowering.lean` (B1): nothing in
-- `LeanNCD/` calls it.
import LeanNCD.DSL.Pipeline.Lowering

namespace LeanNCD

/-- Alias for `ScanProgram`: the input type `splitNonlins` takes, kept so the old leg reads as it did. -/
abbrev LinearProgram := ScanProgram

/-! ## Former Phase 6 — `splitNonlins` (REGRESSION-ONLY, off the production chain)

`splitNonlins` used to run between `finalizeScans` and `schedule`, splitting every nonlinear
`Stmt` into a linear producer plus a nonlinear consumer BEFORE scheduling. That corrupted scan
semantics (`splitScan` splits nonlinearities *inside* scan base/recur bodies) and leaked
generated `%nl{uid}` names into the scheduled program that Eval consumes. Per
`papers/nonlinearity_split_pair_direct_lowering.md` §2.1, the schedule is now LOGICAL — one
statement per source statement, zero generated names — and the split happens privately at the
`route` boundary instead (`Pipeline/RouteFragments.lean`'s `physicalizeForRoute`).

These three declarations survive **only** as regression helpers: `test/DSL/Pipeline/*` uses them
as the OLD leg of the route-equality comparison against the new physicalization. Nothing in
`DSL/Compile.lean` or `Eval/` calls them. Do not put them back on the production chain.

For each `Stmt` whose `RHSExpr.nonlin ≠ .identity`, split it into TWO stmts:
1. a LINEAR step computing the pre-activation into a fresh intermediate tensor
   (`nonlin := .identity`, original body, same LHS slots); and
2. a NONLIN step that READS that intermediate at the output's own coordinates and carries
   the original nonlinearity (and its mask).
A stmt already at `.identity` is emitted unchanged. -/

/-- Split one stmt's nonlinearity into (≤2) stmts. Identity stmts and scatters pass through
    unchanged. Scatters are a `.identity`-only shape by this point: `checkScatterNonlin`
    (Structural.lean, a Spike-3 Stage-0 SHORT-TERM policy — not permanent) rejects any
    `.scatter`/affine-LHS `.assign` with a non-identity nonlinearity upstream, in validation,
    before `lowerArith` reclassifies an affine-LHS `.assign` into `Stmt.scatter` — so nothing
    reaches this arm needing a split. (Supporting a real nonlinear scatter later needs a semantic
    decision — activation before collision-reduction, or after fill/reduce? — deferred.) -/
def splitStmt (s : Stmt) : FreshM (List Stmt) := do
  match s with
  | .assign nm slots rhs =>
      if rhs.nonlin == Nonlin.identity then return [s]
      else
        let d ← freshUData
        let interName := s!"%nl{d.uid}"
        -- `agg` MUST be threaded onto the linear step: it is the step that actually contracts, so
        -- omitting it silently takes `RHSExpr`'s `.sum` default and drops a `max`/`min` aggregation.
        -- Unreachable from surface syntax (`tl_nonlin (…)` and `tl_agg (…)` are mutually exclusive
        -- `tl_rhs` alternatives, so `relu(maxreduce(…))` cannot parse) but reachable for a
        -- programmatically built AST — and it is an EVAL bug, not just a routing-label one, since
        -- `splitNonlins` used to run inside `compileToScheduled`, whose result the evaluator reads
        -- `rhs.agg` off. See `papers/semantic_payload_audit.md` finding C; regression:
        -- `LoweringTest` AGG1/AGG2.
        --
        -- Thread 4 (nonlinearity) fix, discovered while implementing Task 3: the LINEAR step's own
        -- LHS slots must NOT carry a `.freeNorm` marker, even when the original (unsplit) statement
        -- had one — `producerSlots` (`DSL/Ast.lean`) degrades it to a plain `.free`. That is the
        -- SHARED definition `RouteFragments.physicalizeOne` also uses for its private producer;
        -- see its docstring for why the two call sites cannot be told apart by route equality and
        -- what guards them (LoweringTest's PRODUCERSLOTS fixture). The `nlStep` below is untouched:
        -- IT keeps the original marker, since IT is the statement `resolveNonlinAxis`
        -- (`Eval/Plan/Compile.lean`) needs to see it on.
        let linStep : Stmt := .assign interName (producerSlots slots)
          { body := rhs.body, nonlin := .identity, agg := rhs.agg }
        let readIdxs := slots.filterMap LHSSlot.toReadIdx
        -- `.sum` is stated explicitly (not defaulted): `nlStep`'s body is a single read, so there is
        -- nothing to contract and inheriting `rhs.agg` here would be wrong, not merely redundant.
        let nlStep : Stmt := .assign nm slots
          { body := { terms := [ { factors := [ .read interName readIdxs ] } ] },
            nonlin := rhs.nonlin, agg := .sum }
        return [linStep, nlStep]
  | .scatter .. => return [s]   -- always identity-nonlin here (rejected upstream otherwise)
  | .recurMorphism .. => return [s]   -- pre-built morphism: nothing to split

/-- Split nonlinearities within a `ScanStmt`. For `.scan`, split each stmt in `base`/`recur`
    and flatten back into the base/recur lists, keeping the node coupled. -/
def splitScan (sc : ScanStmt) : FreshM (List ScanStmt) := do
  match sc with
  | .plain s => (← splitStmt s).mapM (fun s' => pure (ScanStmt.plain s'))
  | .scan nm ax base recur isAff =>
      let base'  ← base.flatMapM splitStmt
      let recur' ← recur.flatMapM splitStmt
      return [ ScanStmt.scan nm ax base' recur' isAff ]
  | .scanPre nm ax tc => return [ ScanStmt.scanPre nm ax tc ]

/-- Isolate every relu/softmax/normalize into its own step across the whole program.
    **Regression-only** — not on the production chain (see the section header). Returns the same
    schedulable `ScanProgram` type `schedule` accepts, so the old leg still composes. -/
def splitNonlins (sp : ScanProgram) : FreshM ScanProgram := do
  let stmts' ← sp.stmts.flatMapM splitScan
  return { decls := sp.decls, stmts := stmts', env := sp.env,
           extNames := sp.extNames }

end LeanNCD
