# Method: shared brief given to every section reviewer

All paths are relative to the `leanncd/` directory of the repository. Code state = git `097db840` (14 Dec 2026).

## What the project is
`leanncd` is a Lean 4 implementation of "tensor logic" (tensor equations/einsum-like statements with
joins, projections, nonlinearities, scatter, and scans/recurrences), on a category-theory-flavoured base.
Pipeline (roughly): surface DSL (`LeanNCD/DSL/*`) -> named AST -> structural checks/UID binding ->
collection/scheduling/routing (`LeanNCD/DSL/Pipeline/*`) -> specialization + shape inference -> numerical
IR "EvalPlan" (`LeanNCD/Eval/Plan/*`, compiled by `Compile.lean`, validated by `Check.lean`) ->
interpreters (Lean `Dense`, Float/f32 variants) and Lean-written JAX emission
(`experiments/jax_bridge/EvalPlanCodegen.lean`, which produces Python text). In parallel there is a formal
semantics tower (`LeanNCD/Semantics/{Source,Plan}`), a categorical base (`LeanNCD/Base`, `Core`, `Algebra`,
`Bridge`, `Grothendieck`, `Seam`, ...), and big nondefault experiments (`experiments/indexed_execution`).
Scans (recurrences over a time axis) and "scatter into scan state" have accreted many fixes and guards.

## Why this review
The owner suspects that as bug fixes and features accumulated (many "slices": scan alignment, guarded
causality, mask propagation, state scatter, tropical/Boolean sorts, CTC example, ...) the code became
cluttered and tangled, scans especially. Only the LEAN code is in scope (not Python/JAX runtime code,
not Python model-building). The goal: find opportunities to simplify, increase reuse, keep flexibility
for future additions. The owner specifically wants a category-theoretic perspective on organization at
both large and small scales. This document will be the basis for future refactoring framing, so it must
be accurate, specific and prioritised, not generic.

## What you must produce (for YOUR assigned section)
A Markdown report at the output path you are given, with exactly these parts:
1. **Map**: what the section contains (modules, sizes, the data types and functions that matter, who calls whom). Short.
2. **What is wrong (or costly) in the existing code**: concrete, evidence-backed findings. For each:
   file:line(s), what you observed (quote small snippets or give counts), why it hurts (duplication,
   parallel arrays, implicit invariants, boundary leakage, hidden coupling, proof/test burden, naming drift...),
   and a confidence tag: [verified] (you read the code and checked) or [suspected] (inference).
3. **Category-theoretic / functional restructuring**: what the structure "really is" (functors, monads,
   indexed families, fibrations, free constructions, initial algebras / catamorphisms, profunctors/optics,
   traced/Elgot structure, Kleisli, writer/state, refinement/parse-don't-validate...). Be SKEPTICAL: only
   propose an abstraction if you can say what concrete code it deletes, what invariant it moves from
   convention to type/law, or what test it turns into a law check. Say explicitly when a categorical
   framing would NOT pay for itself. Sketch types as design sketches (not compiled Lean).
4. **Concrete improvements**: a prioritised list (P1/P2/P3), each with size (S/M/L), risk, how to do it
   behaviour-preservingly, and an acceptance criterion measurable in the repo (e.g. "N parallel arrays -> 1
   record", "one emitter instead of three"). Include a "leave alone / do not change" list with reasons
   (things that look ugly but are load-bearing, e.g. proof-oriented or mutation-test-oriented structure).
5. **Docs drift**: statements in AGENTS.md / papers / comments in your area that are stale, wrong, or
   purely historical narrative that no longer helps a newcomer (file + what to do: update / delete / archive).
   Existing md files are useful background but SOME ARE OUT OF DATE: trust the code over the docs and say
   where they disagree.
6. **Open questions** for the owner, and **claims you could not verify**.

## Method and rules
- Read the code, not just the docs. Use grep/wc/rg to MEASURE (duplicate pattern counts, function lengths,
  number of positional-tuple/parallel-array uses, how many call sites a helper has, how many `match` arms
  re-enumerate the same constructors, etc.). Numbers beat adjectives.
- Existing background docs: `AGENTS.md` (root and per-directory), `../papers/jax_evalplan_architecture.md`,
  `../papers/eval_ir.md`, `../papers/codebase.md`, `../papers/semantics/*`. Use them for intent; verify against code.
- Do NOT read or look for any other architecture review document (e.g. anything named
  `lean_architecture_review*`): this review must be independent.
- READ-ONLY: do not edit any file in the repo, do not run `lake build` / `lake env lean` (a build sync is
  in progress and builds are expensive). You may run grep/rg/wc/sed/awk/git log/git blame.
- Use `git log --oneline -- <file>` / `git log -S` sparingly to learn WHY something grew (slice history).
- Read large files in windows (offset/limit). Do not slurp a 3000-line file whole.
- Budget (Rule 6): context peak <= ~250k tokens and <= ~60 turns. If you cannot cover your section within
  that, cover the highest-leverage part and say precisely what you did NOT read.
- Write the report with the Write tool to the output path, then reply with ONLY: the path, and a summary of at
  most 15 lines (top 5 findings, top 3 recommendations, anything you could not cover). Do not paste the report.
- Length target for the report: 2,500-5,000 words. Dense, specific, no filler, no restating the brief.
- Pronouns: use "they/them" for people; refer to the owner as "the owner".
