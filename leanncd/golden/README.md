# golden/: byte-identity gate for behaviour-preserving refactors

`golden.sh check` must report an **empty diff** after every pure refactor (refactor program, Stages B-D). A
changed line is a behaviour change; it is never "fixed" by re-capturing. `golden.sh capture` is for a
deliberate, marked (⚑) change and goes in the same commit as that change.

```
bash leanncd/golden/golden.sh check              # ~4 min warm: Lean capture + the 8 JAX drivers
bash leanncd/golden/golden.sh check --no-drivers # Lean capture only (~1 min warm)
bash leanncd/golden/golden.sh capture            # rewrite baseline/ (deliberate behaviour change only)
```

## What is captured

`GoldenCapture.lean` (run with `lake env lean --run`, outside every lib) prints one `### name` entry per program:

| Line | Content |
|---|---|
| `compile` | `compileToScheduled` outcome: `OK` or the `repr` of the `CompileError` |
| `plan64`, `plan32` | `prepareEvalPlan` for a binary64 / binary32 signature: the `repr` of the whole `RawEvalPlan` (embeds every `RawScanPlan`) plus warnings, or the rendered refusal cause |
| `plan32-default` | same for the program compiled WITHOUT `explicitF64` (the production default) |
| `ref`, `run64` | reference evaluator and Dense plan runner outputs, bit-exact (`Float.toBits` hex) or the rendered error |

Corpus (3,897 entries): the 16 hand-built scan fixtures of `DifferentialTest`; the 7 CTC/reachability surface programs;
17 `enumScanCases`; 7 `scanScatterPrograms`; 18 **pins** (the A0 probe programs: non-causal scans, look-ahead escapes,
orphan bases, `Z__scatter` diagnostics, so the *known holes* are frozen too); and 3,832 `enumPrograms` (non-scan
pointwise/contraction programs, for front-end refactors). Plus the sha256 of the 10 files the 8 JAX drivers emit.

`baseline/hashes.tsv` holds a sha256 per entry and per driver output; `baseline/entries.txt` holds the full text of every
entry except the `enumProgram/*` bulk (a failing check prints the changed names and a diff of the first three).

## Limits (read before trusting an empty diff)

- Byte-identity is only as strong as the corpus. Error coverage is the refusals in the corpus (21 binary64 and 16
  binary32 plan refusals, 12 reference errors, 3 compile errors); the exact error constructors of malformed hand-built `RawScanPlan`s
  stay pinned by the `#guard`s in `test/Eval/Plan/ScanTest.lean`, which `lake build` runs. The golden gate complements
  those, it does not replace them.
- `Tests` and `lake build` still gate everything else; this gate adds plan/value/JAX-text identity.
- `plan32` pins the binary32 plan's structure; `ref` and `run64` execute through the binary64 path. A hash here
  is therefore not evidence that binary32 execution is unchanged: that is pinned by the Float32 tests
  (`*Dense32Test`, `ScanDense32Test`) and the binary32 JAX runner (`jax_emit/run-evalplan-affine32.sh`).
- The 10 driver hashes cover emitted text, not what the target computes from it. After a change to the emitter or
  the Python runtime, run the JAX runners for the affected operation family in both precisions (`jax_emit/README.md`).
- The capture rebuilds its imports first, so a stale `.olean` cannot give a false empty diff. If that build fails (a test `#guard` caught the change first), `golden.sh` stops there with the build error: fix or revert before expecting a diff report. Verified 2026-12-15: changing `(· - 1)` to `(· - 2)` at `Compile.lean:941` makes `check` exit 1 (here via the test guards); the diff reporter was verified separately on a corrupted baseline entry.
- Adding a program to the corpus is a baseline change: re-capture in a commit of its own (no refactor in it).
