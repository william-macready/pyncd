# LN-7 follow-up whole-branch review (20373f1cb..HEAD)

Critical: 0. Important: 0. Minor: 4.

## Over-rejection (check 1): none found

- `run_named` call sites: 65 in `evalplan_nonlin_smoke.py`, 20 `evalplan_affine_smoke.py`, 13 scatter, 3 affine32, 2 corpus, 2 max-plus, 4 `papers/ln7_files/probe.py` (the extra-name probe is deliberate). No other .py in the tree.
- Generated fixtures, `set(inputs) <= required names` and `sorted(slots of required_inputs) == sorted(input_slots)` with unique slots (worktree cache; the nonlin modules are only in the PRIMARY cache `/Users/williammacready/code/python/pyncd/leanncd/jax_emit/.cache`, the worktree's were absent during the run):
  affine_smoke 9/9, affine_smoke32 46/46, affine_smoke64 9/9, scatter_smoke32 18/18, scatter_smoke64 23/23, logic_smoke `jax64`/`jax32` 14/14 each, nonlin_smoke32 82/82, nonlin_smoke64 91/91. 0 extra-name and 0 coverage violations everywhere. (`logic_smoke`: 14 fixtures, no `plan` key; `jax*` keys checked.) max-plus modules are path stubs into a scratch dir: not checkable; its two sites pass exactly Init/Trans/Emit/Allow (line 128, 142).
- Nonlin sites: 598 passes `dict(fin)` (MQA) with `W_K`/`W_V` replaced to `std["plan"]` (`transformer_scan`): MQA inputs <= std required (no extra), both names in std. 717/725: `dict(mh, W_K=..., W_V=...)` with `mh = fins["mha"]` = the mha fixture's own inputs; `W_K`, `W_V` are in mha required; gqa/gqa_split inputs also <= mha required. Both precisions.
- Every `dict(base, Name=...)` perturbation in the file (X, W_K, W_V, Mem, W_Kc, W_Vc, Wr, B1, B2, Img, Kz, Vz, Up, Sh, Wk, A, H0, B, Wd, Src, Dst, Edge, W1, OnN): each name is a required input of at least one fixture (checked by name, not per fixture). `Pr` (lines 4825-4826) is the one name in no plan, but it feeds the numpy `model(...)`, not `run_named`. Not traced per site: the other ~55 nonlin sites (all build inputs from `fx["inputs"]` or overrides of its names).

## Order and messages (check 2): fine

`run_named`: `_require_scatter_mode` -> `_require_dtype` -> `_require_named_inputs` -> `_require_signature` (runtime.py:820-826). No earlier check can emit the new texts (distinct fragments `unexpected input names`, `required_inputs bind slots`, `repeat a slot`, `predates input signatures`). `expect_refusal` is a substring match, but each pin's text is unique to its guard, and the swapped-name pin (`{"A","C"}`) would otherwise die in a bare `KeyError: 'B'` (M15 shows it). Extra name carrying a wrong-dtype tensor raises the dtype `TypeError` first; harmless.

## Over-acceptance left (check 3)

- Minor 1: one-to-one cover is only pinned by length-different cases. A same-count wrong-slot record (`input_slots [0]`, `required_inputs [("X", 1)]`, `num_slots 2`) is not pinned: I ran a `len(bound) != len(slots)` mutant in a scratch copy and the whole smoke passes (it would fail only as an unhandled `KeyError` from `shapes[slot]`). Fix: one pin for it, plus one manifest entry (`len`-only cover).
- Minor 2: `run_plan_positional` has no repeated-`input_slots` check; `input_slots [0,0]` with two inputs silently overwrites the first (hand-edited records only). The named entry refuses it. Either accept in writing or move the repeat check beside the arity check so both entries share it.
- Minor 3: `required_inputs` repeating a NAME for two slots (`[("X",0),("X",1)]`) is accepted (one tensor bound twice). Probably legitimate; say so or refuse.
- Minor 4: README/docstring say "a missing name stays a `KeyError`"; no pin asserts it. A mutant raising `ValueError` for a missing name survives.

## Manifest (check 4): clean

I replayed M12-M20 on scratch copies (runtime + smoke, float64, worktree `generated_evalplan_affine_smoke.py`): all 9 killed, each with the recorded `expect` tail (`KeyError: 'storage'`, `'input_shapes'`, `... accepted`, `KeyError: 'B'` for M15). No-op mutant: green. Extra weaker guards: `set(bound) != set(slots)` killed (M18 pin); extra check only when `len(extra) > 1` killed; cover computed only when no extra name killed; `len`-only cover SURVIVES (Minor 1). Registration: `check-live-manifests.py` run on the worktree: `31 listed, 31 green, 0 failing`. `live-manifests.txt` lists `ln7_mutations_post.json | jax` and `ln7_mutations_python.json | jax` adjacent, matching the header rules (python beside its Lean twin, family jax). `live-expects.json` adds 16 pins (the "18" is 16 plus the key and closing-brace lines): L1 x9, L2 x4, L3, L4, L5; python expects are not examined by the gate. Not run: the Lean `--check` of the post manifest (that is a build).

## Stale sibling-table cells in `papers/ln7_record.md` (check 3)

- Line 43 (`pre-LN-7 undefined`).
- Line 105 `run_named` count cell (`extra name S (parked)` -> R).
- Line 107 whole row (pre-LN-7 U -> R, `ValueError` naming the key; positional and named).
- Lines 117-118 (silently ignored: extra `run_named` name now closed; "Undefined: pre-LN-7 records" now closed; "All four are parked" -> two).
- Lines 121-124 already say closed by the follow-up for cover and duplicate slots, but name only `run_named`; positional duplicate slots remain (Minor 2).

## Hygiene (check 5): clean

`rg "LN-7|\bM1[0-9]\b|\bM20\b"` over runtime, smoke, README: no hits. Comments are present tense. One owner each: pre-LN-7 refusal lives once in `_require_signature` (both entries), the named hygiene once in `_require_named_inputs` (called once). README paragraph claims are true (verified by the pins above, except the unpinned `KeyError` half, Minor 4). Cosmetic: the README sentence at line 234 runs past the surrounding wrap width.

Ran: `rg` call-site sweeps; scratch Python importing 8 generated modules; 9 manifest mutants + 5 extra mutants on scratch copies; `check-live-manifests.py`. Did not run: any runner, lake, golden, Lean manifest. Within budget (about 27 tool calls, a few over the 25-turn budget; context well under 120k).
