# D8: Collect builds the writer index once; `WriterGroup` carries its decisions

Path: FULL by label (Stage D), executed inline: one production commit (the change is one module plus three call sites),
whole-branch review, merge gate. No new law test or mutant: measured guards below.

## Premise corrections
- The review's `writerIndex : HashMap String (List Nat)` is an ASSOCIATION LIST. The frozen certificates in
  `experiments/indexed_execution` evaluate `collectorShapeObligations` by `cbv` (`unfold collectorShapeObligations; cbv`),
  and `cbv` cannot reduce `String` hashing (memory: cbv-cannot-evaluate-diagnostic-text; the 14 frozen `cbv` sorries).
- `collectorShapeObligations sched pinned` keeps its signature (those certificates state it), so `validateScheduled` cannot
  pass its groups in; both entries build their index from `sched.stmts` with the one `writerIndex`. The review's
  "validateScheduled discovers the groups twice" stays true at the entry level, with one owner of the index.

## Change
- `writerIndex stmts : List (String × List Nat)` (first-writer order, one pass) and `writersOf`; read by `scanWriterConflict?`,
  `writerGroups`, `boxedSingleGroups` (Collect) and `scheduleAlgebras` (ScheduledValidation, two per-name scans). Per-name
  scans of the schedule: 5 sites -> 1.
- `WriterGroup.needsB5` is a field decided at discovery (was `needsB5 stmts`, recomputed at 6 sites).
- `CheckedWriterGroup {group, sort, basis}` is `checkWriterGroup`'s result; replaces the `agreed`/`bases` parallel lists and
  `groups.zip (agreed.zip bases)`; `writerGroupBasis` runs once per group in the desugar (was twice).
- `plainAt?` becomes public (`scheduleAlgebras` reads it).

## Guards (measured)
`CollectTest`, `CollectPlanTest`, `B5cSingleBoxTest` (boxed-single groups, their names), `ScatterSurfaceTest`; golden (3907)
covers every collected program's plan; live manifests anchored in `Collect.lean` (found by `check-live-manifests.py` after
the edit and re-run). Error priority unchanged by construction: the index and group discovery are pure; checks run in the
same per-group order.

## Acceptance
`rg "WriterGroup.needsB5|needsB5 stmts|needsB5 sched|needsB5 logical" LeanNCD` empty; `rg "writes.contains nm" LeanNCD/DSL/Pipeline`
only inside `writerIndex`; golden empty; full-build ALL GREEN (the frozen certificates included).
