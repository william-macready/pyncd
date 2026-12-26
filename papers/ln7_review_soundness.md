# LN-7 plan review 2: soundness / design (read-only; experiments only under the scratchpad)

Counts: Critical 0, Important 3, Minor 7. Verdict on the two headline questions: no legal caller I could construct is
wrongly rejected (see "Checked, no finding"); the remaining risk is under-pinned order/slot handling, so the mutation
evidence the plan cites does not prove what it claims for multi-input records.

Scratch: `/private/tmp/claude-501/s/747416330667/scratchpad/ln7-review/` (`mk.py` builds the T2 runtime + mutants from a copy
of the base runtime; `pins.py` = the T3 zero-node/positional pins re-written verbatim + proposed extras; run with the primary venv).

## Important

### I1. Slot-vs-position and input-order bugs in `lowerInputShapes` survive every shipped pin (Lean + runners)
Claim in plan: "`input_shapes` ... in `input_slots` order, read from `raw.tensorSigs[slot]`" is pinned by L1-L3 + T3.
Failure scenario: mutant `c.raw.tensorSigs[i]?` (loop position) instead of `[slot]`, or a reversed/sorted slot order.
Evidence: every Lean `#guard` has exactly one input at slot 0 (`ntRender` x3, `f32NonemptyPrepared?`, `PlanRec.encode` literal
which bypasses the lowerer), so position == slot. In the real runners the only multi-input records are `termScope`/
`zeroCoeffRow`/`zeroReduction` (slots `[0,1]`: position == slot) and `positionalGraph` (slots `[0,4]`, both shape `(2,)`; the
tensor at table index 1 is node 0's dest, also `[2]`), so the wrong table index yields the same text. T3's "one pin per input
of the real positional graph" cannot tell input 0's shape from input 1's: both are `(2,)`. (A pure *order* swap IS caught by the
accepted-neighbour runs of `termScope`: A `(1,)`, P `(1,2)`, and `zeroReduction`: A `(2,)`, B `(0,)`; the slot/position mutant is not.)
Fix (fits budget, 1 Lean `#guard`, +0 mutation cycles but add as L4): a 2-input raw plan with `inputSlots := #[2, 0]`
(non-sorted, non-contiguous) and distinct shapes e.g. `[3]` and `[2,3]`, asserting the exact positional text
`"input_slots": [2, 0], ... "input_shapes": [[3], [2, 3]]`; mutant L4 = `tensorSigs[i]?`. Not run (read-only; Lean build forbidden here).

### I2. The named entry's shape/slot logic is pinned only with a single input, so four plausible mutants survive T3 (observed)
Claim: "`run_named` does not depend on `required_inputs` order" (FINDINGS Design Q1) and M1-M4 give "one pin per entry point".
Evidence (ran `pins.py`; T3's zero-node + positional-loop pins reproduced verbatim, all PASS on the good runtime):
- Mutant `shapes` zipped against `required_inputs` slot order instead of `input_slots` order: T3 pins PASS (survives).
  A named record with `required_inputs [("B",1),("A",0)]`, `input_shapes [[2],[3]]` makes it falsely reject valid inputs.
  Real bindings are a `List.Perm` of the input slots (`Prepared.lean` `checkBindings`), NOT necessarily in slot order, so this is a live case.
- Mutant "check only the first bound input" at the `run_named` call site (`[...][:1]`): T3 pins PASS (survives).
- Mutant `run_named` passes `_STORAGE_DTYPES[plan["storage"]]` as the dtype (named storage check vacuous): T3 pins PASS (survives);
  the only storage pin (`binary32 call on a binary64 record`) is on the positional entry. Smoke32's negative controls hit `_require_dtype` first.
- Mutant "compare sorted dims + equal rank" (`sorted(shape) != sorted(want)`): T3 pins PASS (survives). No pin has a record of rank >= 2 or any wrong
  shape other than a prepended 1 or an empty buffer; `(3,2)` vs `(2,3)` and a trailing unit axis `(2,1)` are unpinned.
Minimum extra pins in `check_input_signatures` (4 assertions + 4 neighbours, 1 function, ~12 lines, no new fixture file):
(a) named zero-node record, `input_slots [0,1]`, `input_shapes [[2],[3]]`, `required_inputs [("B",1),("A",0)]`: accept `{A:(2,),B:(3,)}`, refuse `{A:(2,),B:(2,)}`
(`input B expected shape (3,), got (2,)`) and `{A:(2,1),B:(3,)}` (`input A expected ...`: kills first-only);
(b) positional record `input_shapes [[2,3]]`: accept `(2,3)`, refuse `(3,2)`;
(c) named record `storage float64` called `dtype=jnp.float32` with f32 tensors: `TypeError ... plan storage is float64`.
All four extras PASS on the good runtime and kill the three mutants above (verified in scratch: `named_by_required_order`, `named_first_call`, `sorted_dims`;
`named_storage_const` needs (c), not run because `pins.py` does not include it). Each needs one manifest row (M5-M8) or a note that the manifest keeps M1-M4 only.

### I3. The named lowerer's shape CONTENT is not pinned in Lean (only the prefix `[[`)
The f32 storage guard splits on `"storage": "float32", "input_shapes": [[` and checks length == 2, so mutants `inputShapes := #[#[]]`, a reversed
or wrong shape, or a hard-coded shape in `lowerAffinePlanNamed` pass it (L3 only kills `#[]`). `f64OneNodeRaw`'s guard compares p32 with p64 renders against each
other (both wrong the same way). Only runtime smokes would notice, and they are not mutation-checked for the Lean side.
Fix: make that guard compare the full `"input_shapes": [[<shape>]]` substring for the fixture's real shape (1 line).

## Minor

- **M-a. Bool-only plans can no longer run at float32.** `deriveStorageKind` defaults an empty/bool-only table to `.float64` (`Check.lean`), so the record says
  `float64` and an `f32` Boolean-only call is now `TypeError`. Consistent with the Lean owner (`storageKindMismatch`) and with `_require_dtype` forcing storage-dtype tensors,
  and the logic runner at `checked32` passed on the prototype (its fixtures evidently carry a real f32 signature), but the plan's "bool-signature inputs are storage-dtype 0/1
  tensors" paragraph should state this behaviour change in the README paragraph.
- **M-b. `zip(input_slots, input_shapes)` truncates.** A record whose `input_shapes` is shorter gives a bare `KeyError: <slot>` from `shapes[slot]`; longer is silently ignored
  (a fourth silently-ignored cell, record corruption only, producer is the single Lean encoder). Either add one `len` equality in `_require_signature` or add the cell to the sibling table as "accepted: machine-generated".
- **M-c. Pre-LN-7 record raises bare `KeyError: 'storage'`** (and `'input_shapes'`). Loud but cryptic; the plan calls it a contract ("a record from before this contract raises `KeyError`") yet no pin asserts it.
  If it is a contract, one pin; otherwise do not document it as one.
- **M-d. `run_named` still dtype-checks EXTRA names** (`_require_dtype(dtype, inputs_by_name.values())`) while ignoring their content: an irrelevant extra with another dtype is refused,
  one with the right dtype is ignored. Pre-existing and parked (Parked 2); note it in the sibling table next to "extra name S".
- **M-e. Golden coverage blind spot behind "maxplus UNCHANGED".** The max-plus driver's hashed output is a 3-line stub (paths to `checked.py`/`logic.py`); the records are not hashed. So
  "8 hashes, maxplus unchanged" is plausible and consistent with a correct capture, but it also means golden says nothing about the max-plus/CTC/logic-through-maxplus records.
  Plausibility otherwise holds: Lean-capture entries are plan/value captures, not `PlanRec` text; the 8 drivers hash generated Python containing records. Controller should run full
  `golden.sh check` (not `--no-drivers`) after T1 and confirm exactly those 8 lines differ, and rely on `run-evalplan-maxplus.py` (T3 step 3) for max-plus.
- **M-f. T1 "red before" is a compile error, not a behavioural red** (the `PlanRec` literal lacks the new fields) plus text mismatches; acceptable, already flagged "expected, not observed" in the plan.
- **M-g. Unobserved claims:** "free at runtime / no jaxpr change" (FINDINGS Q3) was not measured (no jaxpr diff); it is true by construction (Python-level checks on static `.shape`/`.dtype`), only the trace-time refusal under `jit` was observed (pin `named under jit`, and I reproduced it). The nonlin result is "exit 0 on prototype" from one run; T3 step 3 reruns it.

## Checked, no finding (evidence)

1. **Over-rejection.** `_STORAGE_DTYPES[storage] != dtype` was run with `jnp.float64`, `np.float64`, `np.dtype`, `jnp.dtype` operands: agrees with the existing `dtype in _DTYPES`/`t.dtype != dtype` checks in every case
   (no spurious TypeError for alternative dtype spellings; `"float64"` string is already refused by `_require_dtype`). numpy-array inputs have `.shape`/`.dtype` and pass; Python lists/scalars already failed `_require_dtype`.
   0-d `()` equals record `[]`; zero extents match only equal zero extents (`zeroOutput` A `(0,)` fixture is accepted); a leading batch dim was never legal (flat precomputed gather indices); under `jax.vmap` tracers carry the per-example shape.
   Mixed f32/f64 tables are refused by the checker (`mixedStorageKinds`), so one `storage` covers every sort. Every `run_named`/`run_plan_positional` call site was listed (smoke, smoke32, scatter, corpus, maxplus, nonlin): none reshapes or broadcasts; the maxplus positional call builds its args from `required_inputs` order, which equals `input_slots` order by the Lean comment and ran green.
2. **Named binding completeness.** `checkBindings` requires `bindings.map slot` to be a Perm of `inputSlots`, so every plan input is signature-checked on the named path; keying by slot makes binding order irrelevant (confirmed on the good runtime with a permuted record).
3. **`jit` (Q6).** Only `tuple(tensor.shape)`, `jnp.dtype(dtype)` (message only) and class-object `!=` on the static `dtype` argument are used: no `np.shape`, `float()`, `bool()` or string compare on traced values; no concretization. Shape polymorphism (symbolic dims) is out of scope by D4 (record = specialization).
4. **Hand-built records.** `rg` over `*.py`: only `empty` in `check_positional_arity` is plan-level hand-built; the nonlin smoke's `input_slots`/`num_slots` uses are scan blocks. No persisted plan record outside the generated cache.
5. **Block encoding.** `Block.encode` emits `inputSlots` as given (no sort), and `lowerInputShapes` maps over `c.raw.inputSlots`, so `input_shapes` and `input_slots` share one order and positional/named agree.

## What the controller should run (not run here)
- Full `golden.sh check` after T1 (with drivers); then the I1/I3 Lean guards need a normal red-before build.
- After adding the I2 pins: re-run `mutation_python_manifest.py` with rows for `named_by_required_order`, `named_first_call`, `named_storage_const`, `sorted_dims` (strings in `mk.py`/`mk2.py` are the exact edits).
