# P1 notes (not committed)

## A. Setup and baseline
- Venv: `leanncd/experiments/jax_bridge/setup-python.sh` (no args) -> `.cache/python`, uses python3.13 at
  ~/.local/bin, `pip install -r requirements-cpu.txt` (jax 0.10.0 etc.). Pip downloaded packages (network needed;
  6 Collecting/Downloading lines). Result: "Installed JAX 0.10.0; devices: [CpuDevice(id=0)]". The primary
  checkout had no venv either; each worktree needs its own.
- Baseline run (at base cf2fc7d5, Executable.lean reverted to base for the run): `bash leanncd/experiments/jax_bridge/run-evalplan-scatter.sh`,
  exit 0, wall 377 s (most of it `lake build LeanNCD` replaying/building 8.6k jobs in the fresh worktree).
  Summary lines: "wrote 10 binary64 fixtures ... and 5 binary32"; "10 float64 scatter fixtures bit-identical to Lean (eager + jit)";
  "5 float32 scatter fixtures bit-identical to Lean (eager + jit)"; fast mode 8 collision-free bit-identical + 2 colliding rtol 1e-12 (f64),
  3 + 2 rtol 1e-5 (f32). Outputs: `leanncd/experiments/jax_bridge/.cache/generated_evalplan_scatter_smoke64.py` (9.2K) and `...32.py` (4.6K).
  Base copies: scratchpad `p1_base_fixtures/`. Log: scratchpad `p1_baseline.log`.
- Base blob hashes: Executable.lean 245cec8157ba8c3cd433a9023afc3ca616e5ca6b; EvalPlanCodegen.lean cf2b9622db11714b1c52d8ffd79289b11a1643a0;
  ExecutableTest.lean 13662a1fa91a2ca9bd3fd8139d1c274845818d2e.

## B. Verdict table (checkJaxScatterSupport, observed)
| case | .realOnly | .maxPlus | .booleanReach |
| real scatter (compiled) | ok | ok | ok |
| max-plus, Boolean src (BoolCast d1, compiled) | unsupportedAlgebra | ok | ok |
| min-plus twin (d2) | unsupportedAlgebra | ok | ok |
| real dest, Boolean src (compiled) | sourceDType 0 0 0 bool | sourceDType 0 0 0 bool | ok |
| real src maxreduce (compiled) | unsupportedAlgebra | ok | ok |
| real dest + unary read | unaryFactor 0 0 0 | same | same |
| max-plus + bool src + unary | checkScatter refuses first (castNotAdmitted 0 0) in the compiled clone; on the raw ExecutableTest plan unaryFactor 0 0 0 | | |
| contextful (hand clone) | checkScatter refuses first: contextProjectionMismatch 0 #[] #[2] (gate's contextualAssignment is behind the checker) | | |
| Boolean DEST scatter via TL | prepareEvalPlan refuses: CapabilityError.predicateScatterDest "Out: predicate scatter destination" (CompileTest.lean ~355-371) | | |
| hand-built Boolean dest, ALL-Boolean srcs, algebra bool (BEFORE closing check) | destinationDType 0 2 bool | destinationDType 0 2 bool | ACCEPT  <- hole |
| hand-built real src into Boolean dest | destinationDType | destinationDType | sourceDType 0 0 0 f64 |
Decision: `.booleanReach` (only profile admitting real-dest-Boolean-src). It also admitted a hand-built Boolean-destination scatter, so a
closing destination-dtype check was added to checkJaxScatterSupport (every profile now refuses non-real destination as destinationDType).

## Parked
- Contextful scatter gate arm unreachable through checkScatter (no pin possible at gate level).
- Audit gaps: inline pins in EvalPlanCodegen.lean (~2582-2620: b5 max/min unsupportedAlgebra guards and the end-to-end renderAffinePlanPositional guard) also asserted the blanket refusal and had to change; docstring ~1077 "real-only scatters".
