import LeanNCD.DSL.Pipeline.Structural
import LeanNCD.DSL.Pipeline.Lowering
import LeanNCD.DSL.Pipeline.MaskPropagation
import LeanNCD.DSL.Pipeline.StateScatter
import LeanNCD.DSL.Elab     -- elabTLProgram, tl_program syntax

/-!
# `TLProgram.compile` + the `tl!{ … }` term macro (Milestone E2a, Task 12)

`TLProgram.compile` chains the §12.4 pipeline phases in `FreshM` (the named prefixes `toChecked`,
`toResolved`, `toFinalized`, `toScan`, then `schedule`, then `route`), each phase
narrowing the structural invariant. The `tl!{ … }` macro runs Stage 1 (parse, via
`elabTLProgram`) and Stage 2 (compile) at elaboration time and embeds the resulting
computable `ThreadedComposed` via its derived `ToExpr`.
-/

namespace LeanNCD
open Lean

/-- Phases 1-5 up to and including `checkScatterNonlin`: assign UIDs, resolve declarations,
    reclassify iteration slots, and run the three source validators. The chain is spelled out ONCE,
    here; tests that need a prefix of it use one of these named prefixes instead of copying it. -/
def TLProgram.toChecked : TLProgram → FreshM ResolvedProgram :=
  assignUIDs >=> resolveDecls >=> reclassifyIterSlots >=> checkReadRanks >=> checkDtypes >=>
    checkScatterNonlin

/-- `toChecked` then `desugarStateScatter`: the resolved program the arithmetic lowering receives. -/
def TLProgram.toResolved : TLProgram → FreshM ResolvedProgram :=
  toChecked >=> desugarStateScatter

/-- `toResolved` then `lowerArith` and `finalizeScans`: the scan program BEFORE step-mask
    propagation, which is what `propagateStepMasks` itself receives. -/
def TLProgram.toFinalized : TLProgram → FreshM ScanProgram :=
  toResolved >=> lowerArith >=> finalizeScans

/-- `toFinalized` then `propagateStepMasks`: the scan program `schedule` receives. -/
def TLProgram.toScan : TLProgram → FreshM ScanProgram :=
  toFinalized >=> (fun sp => pure (propagateStepMasks sp))

/-- The compile pipeline WITHOUT the final `route` — yields the LOGICAL `ScheduledProgram` that
    retains scan bodies + lowered ops + decls (dtype). The evaluator consumes this (the routed
    ThreadedComposed collapses scan bodies and can't be evaluated).

    §2.1: its statement count now equals the source statement count and it contains **no**
    generated `%nl…` name — nonlinearities reach Eval on the statement that owns them.

    **No `splitNonlins`** (`papers/nonlinearity_split_pair_direct_lowering.md` §2.1): the schedule
    is LOGICAL — one statement per source statement, zero generated names — and the nonlinear
    producer/consumer pair is built privately inside `route` (`physicalizeForRoute`), only at the
    categorical-routing boundary. -/
def TLProgram.compileToScheduled : TLProgram → FreshM ScheduledProgram :=
  toScan >=> schedule

/-- The §12.4 pipeline: `compileToScheduled`, then `route`. `compile = compileToScheduled >>= route`
    holds by definition (`Bridge/Agreement.lean` relies on it). -/
def TLProgram.compile (p : TLProgram) : FreshM ThreadedComposed :=
  TLProgram.compileToScheduled p >>= route

/-- Stage 1 (parse) + Stage 2 (compile) at elaboration time; embed the computable
    `ThreadedComposed` presentation via `ToExpr`. -/
elab "tl!{" p:tl_program "}" : term => do
  let prog ← elabTLProgram p.raw
  match TLProgram.compile prog |>.run 0 with
  | .ok tc _    => return Lean.toExpr tc
  | .error e _  => throwError s!"tl! compile error: {repr e}"

end LeanNCD
