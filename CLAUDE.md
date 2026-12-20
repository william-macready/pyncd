# CLAUDE.md

Behavioral guidelines to reduce common LLM coding mistakes. Merge with project-specific instructions as needed.

**Tradeoff:** These guidelines bias toward caution over speed. For trivial tasks, use judgment.

## 1. Think Before Coding

**Don't assume. Don't hide confusion. Surface tradeoffs.**

Before implementing:
- State your assumptions explicitly. If uncertain, ask.
- If multiple interpretations exist, present them - don't pick silently.
- If a simpler approach exists, say so. Push back when warranted.
- If something is unclear, stop. Name what's confusing. Ask.

## 2. Simplicity First

**Minimum code that solves the problem. Nothing speculative.**

- No features beyond what was asked.
- No abstractions for single-use code.
- No "flexibility" or "configurability" that wasn't requested.
- No error handling for impossible scenarios.
- If you write 200 lines and it could be 50, rewrite it.

Ask yourself: "Would a senior engineer say this is overcomplicated?" If yes, simplify.

## 3. Surgical Changes

**Touch only what you must. Clean up only your own mess.**

When editing existing code:
- Don't "improve" adjacent code, comments, or formatting.
- Don't refactor things that aren't broken.
- Match existing style, even if you'd do it differently.
- If you notice unrelated dead code, mention it - don't delete it.

When your changes create orphans:
- Remove imports/variables/functions that YOUR changes made unused.
- Don't remove pre-existing dead code unless asked.

The test: Every changed line should trace directly to the user's request.

## 4. Goal-Driven Execution

**Define success criteria. Loop until verified.**

Transform tasks into verifiable goals:
- "Add validation" → "Write tests for invalid inputs, then make them pass"
- "Fix the bug" → "Write a test that reproduces it, then make it pass"
- "Refactor X" → "Ensure tests pass before and after"

For multi-step tasks, state a brief plan:
```
1. [Step] → verify: [check]
2. [Step] → verify: [check]
3. [Step] → verify: [check]
```

Strong success criteria let you loop independently. Weak criteria ("make it work") require constant clarification.

## Rule 5 — Use the model only for judgment calls
Use me for: classification, drafting, summarization, extraction.
Do NOT use me for: routing, retries, deterministic transforms.
If code can answer, code answers.

## Rule 6 — Token budgets are not advisory
Budgets are cumulative input tokens (each turn's full context, summed over turns), measured with
`python3 .claude/skills/slice-plan/token-report.py <session-id>`. Numbers are from F32-B (2026-09-25).
- Any dispatch (implementer, drafter, reviewer, fixer): context peak ≤ ~250k and ≤ ~60 turns. A task expected to exceed either is
  split in its plan (`slice-plan` §5; authoring: §6); one that exceeds it unexpectedly says so in its report.
- Slice execution: ≤ ~175M total. The close-out records the measured total and explains an overrun.
- Slice authoring (draft + reviews + fixes): target ≤ ~50M — a target, not yet measured; F32-D spent
  ~73M before `slice-plan` §6 existed.
Surface the breach. Do not silently overrun.

## Rule 7 — Surface conflicts, don't average them
If two patterns contradict, pick one (more recent / more tested).
Explain why. Flag the other for cleanup.
Don't blend conflicting patterns.

## Rule 8 — Read before you write
Before adding code, read exports, immediate callers, shared utilities.
"Looks orthogonal" is dangerous. If unsure why code is structured a way, ask.

## Rule 9 — Tests verify intent, not just behavior
Tests must encode WHY behavior matters, not just WHAT it does.
A test that can't fail when business logic changes is wrong.

## Rule 10 — Checkpoint after every significant step
Summarize what was done, what's verified, what's left.
Don't continue from a state you can't describe back.
If you lose track, stop and restate.

## Rule 11 — Match the codebase's conventions, even if you disagree
Conformance > taste inside the codebase.
If you genuinely think a convention is harmful, surface it. Don't fork silently.

## Rule 12 — Fail loud
"Completed" is wrong if anything was skipped silently.
"Tests pass" is wrong if any were skipped.
Default to surfacing uncertainty, not hiding it.

---

**These guidelines are working if:** fewer unnecessary changes in diffs, fewer rewrites due to overcomplication, and clarifying questions come before implementation rather than after mistakes.

## Rule 13 — Standing decisions: do these without asking

This is a solo repo where every merge is gated by a green build and a whole-branch review, and git
is the undo button. The following are **durably authorized** — carry them out and report, do not
open a menu or ask for confirmation:

- **Worktrees.** Plan/slice work always happens in an isolated worktree. Create it (`EnterWorktree`
  then `.claude/skills/new-slice/prepare-worktree.sh`) without asking for consent.
- **Integration.** When a branch's work is complete — full `lake build` green AND the final
  whole-branch review clean or its findings adjudicated — **merge to local `main`**, delete the
  branch, and remove the worktree. Do not present the merge/PR/keep menu; merging locally is the
  established choice.
- **Plan scope.** One implementation plan per slice, not one spanning several. Write the next
  slice's plan only when the previous one has landed. A change that qualifies for the Direct path
  (`.claude/skills/slice-plan/` section 0) gets no plan document at all.
- **Executing a plan.** Run every task to completion without pausing between them. No "shall I
  continue?" checkpoints — the per-task review is the checkpoint.
- **Committing.** Commit freely as work lands, following the repo's message conventions.

Still ask, or still stop, for these:

- **Pushing to a remote.** Outward-facing and effectively irreversible once others fetch. Default to
  **not** pushing; do not ask each time either — just leave `main` ahead of `origin/main` and say so.
  Push only on an explicit request.
- **A genuinely blocked task** — a subagent reporting BLOCKED that more context cannot fix, a plan
  defect that invalidates later tasks, or a review finding that is real, load-bearing, and unfixable
  within the plan. Stop and report; do not improvise around it.
- **Anything destructive beyond the current branch's own work** — force-push, history rewrite,
  deleting others' branches or worktrees, `git clean -fdx` over a shared checkout.

Rule 12 still governs: report faithfully what happened, including anything skipped or parked.

## Rule 14 — Scope gate: side issues are not part of the task until the user says so
When exploration turns up something the stated goal does not need (a cleanup, an oracle tightening,
a pre-existing divergence), do not start it. State in a line: what it is, whether the goal requires
it, and a rough cost in dispatches. Park it, or ask. Rule 13's durable authorizations cover
executing an agreed task, not widening it. Pick the process weight for any change before dispatching
(`.claude/skills/slice-plan/` section 0): small guard additions take the Direct path, not the full
slice pipeline.

## Rule 15 — leanncd design rules: consult before any change under `leanncd/LeanNCD/`
The owner adopted `leanncd/docs/design_rules.md` (22 rules, each from a measured defect). Before editing
library code, ask these of your own diff; the rule IDs are in that file, which you open when one fires:
1. Which decision does this touch, and who owns it? `rg` its other sites; call the owner, never add a copy (A1, A2).
2. Does it re-derive a classification or compare against a constant instead of asking the owner? (A3)
3. Does it add a `| _ =>` on a closed family, a `getD` default that invents a value, or a placeholder (`uid := 0`, `""`)? (B3, B4, B6)
4. Does every new constructor have a producer, and does every new enumeration fail to compile where incomplete? (B5, B6)
5. Does it add an upward import or a file nothing reaches? Does a new representation state its role and its tie to its neighbours? (C1-C3)
6. Do comments state the present contract, with no slice/finding IDs or history? (D1)
7. Pinning fixture + nearest legal neighbour + a mutant that fails it; golden EMPTY or a marked recapture. (E1, E2)
8. Was the premise measured before building on it, and the AGENTS node and moved numbers updated? (E4, D4)
Gates that enforce the rest: `check-hygiene.py`, `check-build-coverage.py`, `golden.sh`, `check-live-manifests.py`,
`laws-mutants.py`, `full-build.sh`. A rule that is `convention` and violated twice becomes a gate or is accepted in writing (E5).

## Intent Layer

> TL;DR: pyncd formally expresses deep learning models as morphisms in a category (`data_structure/`), built via operator overloading (`construction_helpers/`), compiled to PyTorch (`torch_compile/`), rendered as text (`display/`) or serialized to ACSet/CSV (`acset/`). Start at Entry Points, check Subsystems for deep dives.

### Subsystems

| Area | Location | Description |
|------|----------|-------------|
| Core data structure | `data_structure/AGENTS.md` | `Term`/`UID` identity, `BroadcastedCategory`, `StrideCategory`, operators, `TensorLogic`/`TensorDSL` |
| Operator overloading | `construction_helpers/AGENTS.md` | `@`/`*`/`>>` — composition, product, batch lifting |
| PyTorch codegen | `torch_compile/AGENTS.md` | compiles morphism trees to `nn.Module` trees |
| Textual rendering | `display/AGENTS.md` | box-layout engine + Category-variant renderer |
| ACSet/CSV serialization | `acset/AGENTS.md` | flattens morphisms to tables, round-trips via CSV |
| Test conventions | `tests/AGENTS.md` | pipeline-layered test organization, golden-file regeneration |
| Lean formalization | `leanncd/AGENTS.md` | separate Lean 4 subproject; **has its own build pitfalls (Mathlib cold-build) — read before touching `leanncd/`** |

Small utility dirs (no dedicated node — see README for their one-line purpose): `data_transfer/` + `websocket_transfer/` (JSON encoding + WebSocket transport to the [`tsncd`](https://github.com/mit-zardini-lab/tsncd) TypeScript diagram viewer), `graphs/` (morphism→hypergraph conversion, prototype-stage), `term_utilities/`, `data_structure_kernels/` (kernelized/tiled axis variants), `utilities/` (generic helpers, no pyncd-specific logic).

### Downlinks

| Area | Node | What's There |
|------|------|--------------|
| Core | `data_structure/AGENTS.md` | Category theory core — read this first if unfamiliar with the codebase |
| Construction | `construction_helpers/AGENTS.md` | Operator overloading semantics + axis-alignment contracts |
| Codegen | `torch_compile/AGENTS.md` | Morphism → `nn.Module` compilation, `.normalize()` semantics trap |
| Rendering | `display/AGENTS.md` | Box-layout text renderer |
| Serialization | `acset/AGENTS.md` | ACSet/CSV round-trip contracts |
| Tests | `tests/AGENTS.md` | Golden-fixture regeneration workflow |

### Entry Points

| Task | Start Here |
|------|------------|
| Author a model with the TL DSL | `data_structure/TensorDSL.py` (`TL`, `axes`, `relu`, `softmax`), example in `minimum_working_example_tl.py` (`README.md`'s example uses the older `construction_helpers`/`Operators` API directly, not the TL DSL) |
| Compose models with `@`/`*`/`>>` | `construction_helpers/AGENTS.md` — import the relevant submodule to activate operators |
| Compile a model to PyTorch | `torch_compile/torch_compile.py::ConstructedModule.construct` |
| Visualize a model (browser diagram) | `make diagram-server` + `make diagram-frontend` (clones/runs the companion `tsncd` repo), or `make diagram-example` for CLI; see `README_DIAGRAMS.md` |
| Export a standalone HTML diagram | `make diagram-html` |
| Run the test suite | `uv run pytest` from repo root (regenerate golden fixtures first — see `tests/AGENTS.md`) |

### Global Invariants

- **Axis identity is by `UID`, never by name.** Two axes are "the same axis" iff they share a UID; string-based axis matching is a bug wherever it appears (see `data_structure/AGENTS.md` Contracts).
- **`data_structure/` is a one-way dependency root, with one known exception.** `construction_helpers/`, `torch_compile/`, `display/`, `acset/`, `graphs/`, `term_utilities/` all import from it. But `data_structure/Operators.py` imports `construction_helpers.product` directly (`object_product`, `morphism_product`, `datatype_converter`, `axis_converter`) to build operator templates — this is a deliberate, narrow reverse dependency, not a violation to "fix." See `construction_helpers/AGENTS.md` Key Relationships for the exact scope.

### Global Pitfalls

- **`.normalize()` is sum-normalization, not `LayerNorm`** — a documented, easy-to-assume-wrong trap in `torch_compile/`.
- **No `causal_softmax` operator exists** — attempted and reverted (one episode, touching both `data_structure/` and `torch_compile/`). Causal masking goes through `softmax(..., where=predicate)`. Check git history (`e29fdac`) before re-adding dedicated causal-attention support.
- **Golden-file test fixtures under `tests/cset_serialization/` are gitignored, generated artifacts** — a fresh clone fails `test_cset_roundtrip.py` until `python tests/generate_cset_serialization.py` is run once.

### Boundaries

#### Never
- Hash a `FreeNumeric`/`Numeric` value by anything other than `uid._id` — breaks round-trip equality after acset serialization (fix `d146fb6`). Plain `UID` equality (`ax.uid == other.uid`) for axis identity is unaffected and is the normal, correct pattern throughout `data_structure/`.
- Hand-edit a CSV fixture under `tests/cset_serialization/` — regenerate via `tests/generate_cset_serialization.py` instead.

#### Ask First
- Reintroducing a dedicated causal-softmax-style operator — this was tried and reverted; understand why (see `torch_compile/AGENTS.md` Pitfalls) before proposing it again.
