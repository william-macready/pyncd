# a3a findings

(in progress)

## a3a results
- ScanEmptyBaseTest.lean (experiments/jax_bridge, registered via JaxExperiment globs in lakefile.toml; no other registration): 13 rows / 40ish #guard, green in 20 s (lean-file.sh), +ScanEmptyBaseTest build 12 s module.
- Mutants EB1..EB6 all killed, files restored byte-identical (manifest papers/explicit_empty_base_mutations_post.json, 6 entries). Table: a3a_mut_table.md, raw a3a_mut_run1.txt/run2.txt.
- M4 (init test in termCausalityGuards) = existing GC14 in papers/guarded_causality_mutations_post.json (same `old` string); skipped.
- Branch proto-empty-base-tasks: 3c291e8a (task 1), 8b20c710 (task 2) on main 5f1d1e25. Patches untracked: papers/explicit_empty_base_files/task{1,2}.patch.
- apply check: throwaway worktree not usable (harness refuses git on a foreign path); instead used detached main in the same worktree: `git apply --check` task1 OK, applied, `--check` task2 OK, applied, tracked tree == 8b20c710 and new files byte-identical; reverse-applied and switched back (tree clean).
- Task 2 targeted build (+DSL.EmptyMarkerTest +DSL.AstTest +DSL.ParseProgramTest +Eval.PropertyOracle.ScanOracle +ScanEmptyBaseTest): green, ~361 s (Ast docstring edit rebuilds the chain).
- Observed: EB1 also kills the realOverMax refusal row (compile error != refusal cause); EB5 (marker steals max) kills the realOverReal row: all-neutral state votes by non-sum annotation.
