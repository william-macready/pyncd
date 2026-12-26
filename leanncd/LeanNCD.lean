/-
# LeanNCD — a Lean 4 encoding of the D-graded colored PROP framework

> **Build note (refactor program B6).** This root no longer imports Track 1 (`Base/{ColoredPROP,St,Br,BrWiring}`,
> `Seam`, `Core`, `Mixins`, `Grothendieck`, `Algebra`, `Props`, `Instances`) nor the bridge and `Acset/*` below:
> they are historical (decision D1), carry the library's `sorry`s, and are built by the nondefault
> `CategoricalSpec` library (tests: `CategoricalSpecTests`) in `lakefile.toml`, which the full gate builds.
> The sections below still describe them; only `Base/Numeric` and `Base/SizeExpr` stay in this library.

The library has **two tracks** that meet at a **bridge**. Internalising that split first makes
every individual module easier to read; the import list below is grouped to match it.

## Track 1 — the categorical "math tower"  (NONCOMPUTABLE; the proof world)

The categorical structure and its coherence theorems. Types here carry symbolic, noncomputable
ring values (`Numeric = MvPolynomial String ℕ` for sizes, `Coeff = MvPolynomial String ℤ` for
reindex coefficients), `Fin n →` function fields, and dependent typing — so they are
`noncomputable` and exist only to be reasoned about.

  Base/ColoredPROP                 the `ColoredPROP` class (a colored PROP) + `Elemental`
  Base/Numeric                     `Coeff` (signed reindex coefficients)
  Base/SizeExpr                    `SizeExpr`, a standalone computable axis-size type
                                   (moved from DSL/ so `Base/St` can depend on it)
  Base/St                          `St`, the INDEX prop: objects = axis lists; morphisms =
                                   `StMat`, integer-affine coordinate maps (coeffs + bias)
  Base/Br                          `Br`, the OPERATION prop: `BrMorph` = the free strict
                                   symmetric monoidal category on `BrBase` generators (raw
                                   `Hom` syntax quotiented by `Rel`). St lives INSIDE Br via
                                   each `BrBase`'s dependent `reindexings` field
  Seam/Adapter                     strictifies `ColoredPROP` onto Mathlib's
                                   `MonoidalCategory` / `SymmetricCategory`
  Core/Graded, Core/Weave          `DGradedColoredPROP` (the D-graded class: `sh`, `act`, δ, …)
                                   and Prop 8.2 weave-uniqueness
  Mixins/*, Grothendieck/Split,    the §7–§9 structure: temporal/route/symmetry mixins, the
  Algebra/*, Props/Generic         Grothendieck split, the target actegory + algebra, and the
                                   generic propositions
  Instances/StBr                   the flagship instance `D = St`, `C = Br` — every generic
                                   proposition specializes to `Br` through it

## Track 2 — the executable pipeline  (COMPUTABLE; runs real programs, fully `sorry`-free)

The tensor-logic DSL (§12) and everything that executes. Types here are first-order, `List`-based,
`SizeExpr`/`Int`-valued, and `deriving DecidableEq Repr ToExpr`, so the elaborator can build,
compare, and embed them at elaboration time.

  Exec/*                           UID minting, term traversal
  DSL/Ast,                         the front end: computable sizes, the typed AST, the surface
  DSL/Syntax, DSL/Elab             grammar, and value-returning elaborators (`tlprog!{…}`)
  DSL/Target                       the `*P` PRESENTATION types (`AxisP`/`StMatP`/`BrBaseP`/
                                   `ThreadedComposed`) — computable mirrors of the math tower
  DSL/Pipeline/*, DSL/Compile      `TLProgram.compile`: the phases named in `DSL/Compile.lean`
                                   (`toChecked`, `toFinalized`, `toScan`, `schedule`, `route`)
                                   threaded in `FreshM`, taking source → `ThreadedComposed`
  Eval/*                           a `Float` reference interpreter (`TLProgram.eval` →
                                    `Except EvalFailure EvalReport`); `Eval/Plan/*` adds a checked,
                                    positional plan IR with its own source compiler and Dense
                                    interpreter (Wave C)
  Acset/*                          the §8 CSV text path: the `SBrInstance` schema (mirrors Python
                                   `acset/instances.py`) and CSV read/write (`Csv`, `Io`). The
                                   `ThreadedComposed` ↔ `SBrInstance` codec is `Bridge/AcsetCodec`

## The bridge — where the two tracks meet

  Bridge/Realize                   `realize : ThreadedComposed → BrMorph` (presentation →
                                   math tower) plus the sorry-free per-piece realizers
  Bridge/SBr, Bridge/Agreement     `realizeSBr`, `fromThreadedComposed`, and the in-memory agreement
                                   `realize tc = realizeSBr (fromThreadedComposed tc)` (needs
                                   `WellFormed` and `WellShaped`; it replays the same realization
                                   after an encode/decode, so it says nothing about CSV text,
                                   Python, or execution)

## Three parallel type families — why they are NOT redundant

The same conceptual object has three representations, one per concern. They share only
`SizeExpr`/`Int` primitives and CANNOT be merged:

  concept           math tower (Base/)          presentation (DSL/Target)   acset (Acset/)
  ───────────────   ─────────────────────────   ─────────────────────────   ──────────────────
  axis              `Axis`   (SizeExpr size)     `AxisP`  (SizeExpr)         `AxisUID`+`axisSizes`
  reindex map       `StMat`  (Coeff, dependent)  `StMatP` (Int lists)        `SampleRow`s
  one Br morphism   `BrMorph` (Hom/Rel quotient) `ThreadedComposed` (DAG)    `SBrInstance` (tables)

  * Math-tower types are noncomputable (symbolic ring, function fields, dependent indices).
  * Presentation types drop the dependent typing for computability + `ToExpr` embedding.
  * Acset types follow Python's flat RELATIONAL schema (foreign-keyed rows), not the categorical
    shape, for byte-faithful interop.
  The conversions between them (`realize*`, `fromThreadedComposed`, the CSV codec) are genuine
  boundary crossings, not boilerplate to be deduplicated.

## End-to-end data flow

  tlprog!{ … }                              -- surface syntax (§12.1)
    ── parse (DSL/Elab) ──▶  TLProgram      -- typed AST
    ── compile (Compile.lean) ▶  ThreadedComposed   -- the routed presentation DAG (the artifact)
         ├─ realize ─────────────▶ BrMorph        -- math tower; total under `WellFormed`, no `sorry`
         ├─ fromThreadedComposed ─▶ SBrInstance   -- in-memory synthetic encoding (not Python's `OpTag`)
         │                            └─ writeSBr ─▶ CSV text   -- Acset/Io; no Python fidelity theorem
         └─ TLProgram.eval ──────▶ EvalReport / EvalFailure  -- Float outcome + warnings
  NB: the evaluator consumes the PRE-route `ScheduledProgram` (`compileToScheduled`), which keeps
  full scan bodies; the routed `ThreadedComposed` collapses scans and is lossy to evaluate.

## What is proved vs. deferred

Track 2 (DSL / Pipeline / Eval) and the Bridge and Acset modules are `sorry`-free: you can compile
and run real programs, and the checked compiler re-verifies its own output. That is not a claim
that the compiler's plans are tied to the semantics specification, nor that CSV written by Lean
and read by Python (or the reverse) round-trips: the Bridge agreement is an in-memory codec
round trip, and the CSV text round trip is spot-checked by `#guard`s, not proved.
Track 1 carries DELIBERATE, staged `sorry`s — the §2–§10 coherences, the `brCancelPoint`
free-strict-SMC normal-form milestone, and the `Instances/StBr` §10.1 fields. The categorical
meaning of a runnable artifact is therefore the principal open seam. `scripts/sorry.ledger`
(checked by `check-sorry-ledger.py`) and `SORRY_INVENTORY.md` are the authoritative record of
exactly what is proved; prefer them to any narrative in this file.
-/
import LeanNCD.Base.Numeric
import LeanNCD.Exec.Uid
import LeanNCD.Base.SizeExpr
import LeanNCD.DSL.Ast
import LeanNCD.DSL.Syntax
import LeanNCD.DSL.Elab
import LeanNCD.DSL.Target
import LeanNCD.DSL.Traverse
import LeanNCD.DSL.Pipeline.Types
import LeanNCD.DSL.Pipeline.Structural
import LeanNCD.DSL.Pipeline.ScheduledValidation
import LeanNCD.DSL.Pipeline.RouteFragments
import LeanNCD.DSL.Pipeline.Collect
import LeanNCD.DSL.Pipeline.MaskPropagation
import LeanNCD.DSL.Pipeline.StateScatter
import LeanNCD.DSL.Pipeline.Lowering
import LeanNCD.DSL.Pipeline.RouteSpec
import LeanNCD.DSL.Compile
import LeanNCD.Eval.Error
import LeanNCD.Eval.Tensor
import LeanNCD.Eval.Slots
import LeanNCD.Eval.SizeSolve
import LeanNCD.Eval.SizeInfer
import LeanNCD.Eval.Shape
import LeanNCD.Eval.Gather
import LeanNCD.Eval.Contract
import LeanNCD.Eval.Nonlin
import LeanNCD.Eval.Scatter
import LeanNCD.Eval.Scan
import LeanNCD.Eval.Eval
import LeanNCD.Eval.Entry
import LeanNCD.Eval.Plan.Adapter
import LeanNCD.Eval.Plan.Adapter32
import LeanNCD.Eval.Plan.RawNonlin
import LeanNCD.Eval.Plan.Nonlin
import LeanNCD.Eval.Plan.RawStep
import LeanNCD.Eval.Plan.Block
import LeanNCD.Eval.Plan.Scan
import LeanNCD.Eval.Plan.EvalPlan
