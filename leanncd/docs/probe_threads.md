# Probe: does `LEAN_NUM_THREADS` (Lake jobs x per-process threads) speed up test rebuilds? (2026-12-15)

Setup: fresh worktree on `main` (65fd7bff), oleans synced and verified current (no-op build 22 s). Fixed set of the 24
slowest test modules (from the earlier contended build; contended sum 6,249 s). Trigger: append a unique comment line
to each file, rebuild exactly those 24 targets, strip the comment. Quiet machine (only editor language servers). 12 cores.
Lake 5.0.0 has no `-j`; `LEAN_NUM_THREADS` is the knob (bounds Lake's task pool and each child `lean`).

| Run | threads | wall | summed module time | max load | swap MB | pageouts |
|---|---|---|---|---|---|---|
| d1 (FIRST run) | default | 141 s | 1,190 s | 12.97 | 4,155 | +58 |
| t4 | 4 | 49 s | 155 s | 8.41 | 4,155 | 0 |
| t2 | 2 | 77 s | 138 s | 7.92 | 4,155 | 0 |
| t6 | 6 | 41 s | 183 s | 8.09 | 4,155 | 0 |
| d2 | default | 42 s | 321 s | 13.08 | 4,155 | +32 |
| t1 | 1 | 145 s | 133 s | 12.15 | 4,155 | 0 |
| t3 | 3 | 56 s | 152 s | 6.37 | 4,155 | 0 |
| d3 | default | 41 s | 312 s | 12.93 | 4,155 | +43 |

## Findings
1. **Reducing threads does not help.** Warm default (41-42 s) equals 6 threads (41 s); wall time rises monotonically as
   threads fall (t4 49, t3 56, t2 77, t1 145). No oversubscription penalty at the default.
2. **The first run was 3.4x slower than the same run warm** (141 s vs 41 s; summed module time 1,190 s vs ~315 s). Swap
   was flat and pageouts tiny, so this is not paging; consistent with a cold page cache for the freshly rsynced oleans
   (Mathlib mmap first touch; the earlier whole-suite build also had `sys` time above `user` time). Hypothesis, not proven.
3. Warm, the 24 slowest test modules rebuild in ~41 s wall (summed ~315 s), versus 6,249 s summed in the earlier
   31-minute build and 6-23 s each in isolation. Warm per-module time is ~13 s; the 31-minute figure is NOT the steady
   state. Cold start explains about 3.8x of the ~20x; the rest is unattributed (machine load from other work at the time is
   the leading suspect; not measured).

## Recommendation
- Do not change thread settings. No lakefile or script change.
- Cheap follow-up, unproven: a page-cache warm-up read of `.lake/build` at the end of `prepare-worktree.sh`; test it by
  timing the first build in two fresh worktrees, with and without. Each slice starts in a fresh worktree, so a 3x
  first-build penalty recurs.
- The earlier "tests are 90% of rebuild cost" statistic came from a cold, possibly loaded build and should not drive priorities.
