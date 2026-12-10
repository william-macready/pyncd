# Design: a course chapter on scans as recursion schemes

Date: 2026-12-10. Status: draft for approval. Scope: `papers/course/` only.

## Intent and why

The course (`papers/course/`) gives Tensor Logic a categorical semantics: an
equalizer selects models, a well-founded coalgebra computes them, a span
composes them. Scans (recurrences over a finite time axis, such as the
finite-history example of Chapter 1 and RNN, KV-cache and attention
recurrences) are barely present: Example 1.5, the rank certificate of Chapter 5
Section 9.4, and pointers in Chapter 7.

The reader and the coding agent need a categorical answer to: *what does a
recurrence mean, and why is computing it in time order correct?* The owner's
proposal is recursion schemes. The course already holds the ingredients:
F-algebras and the initial algebra $(\mathbb{N},[0,\mathrm{succ}])$ (Chapter 0
Definition 0.20, Proposition 0.21), well-founded coalgebras and measures
(Definition 0.25, Proposition 0.26), the dependency coalgebra and rank
certificate (Chapter 5 Section 8), and the unique-model / equalizer semantics
(Chapter 4). The chapter joins these into one account.

## Decisions taken by the owner

1. The new chapter is about the **meaning** of scans. Compilation is not
   developed in it. This matches the course, where compilation is outlook only.
2. Compilation of scans goes into **a section of the outlook chapter** (currently Chapter 7).
3. Backbone: **recursion schemes** (approach A), with **equation-operator
   iteration** (approach B) as the engine of the proofs.
4. The chapter must use **notation consistent with every other chapter**
   (`CONVENTIONS.md` Section 2 exactly) and **refer back to Chapter 0 where
   appropriate**, with hyperlinks to the statement anchors.

## Goals, non-goals, anti-goals

Goals. After the chapter a reader can (1) state what a finite-history
recurrence program means and why its model is unique when it has a rank
certificate; (2) classify a recurrence as a fold (reads only the previous
slice), a bounded-window recurrence, or a course-of-values recurrence (reads an
unbounded earlier history, as a KV cache does), and say which recursion scheme
computes it; (3) explain when "iterate the equation operator" is safe (a ranked program, from a starting
environment in $\mathrm{AdmEnv}(P)$ that extends the input, whose iterates stay admissible),
and why Chapter 0 Section 7 ("no iteration from a starting point") is still right in general; (4)
compute the worked recurrence of Example 1.5 by each route and see that they
agree.

Non-goals. No compilation, `lax.scan`, step masks, buffer reuse or JAX (those
go to the outlook-chapter section). No new Lean development in this chapter (it may
cite existing names in `leanncd/LeanNCD/Semantics/`, verified by grep, and must
say plainly that the recursion-scheme statements are not proved in Lean). No
general theory of recursive coalgebras for arbitrary functors; only what is
needed for finite $\mathcal{P}_{\mathrm{fin}}$-coalgebras on a finite set of
addresses. Not a re-proof of Chapter 5 Theorem 5.28.

Anti-goals. Overclaiming. The chapter must not say that a ranked program always
has a model (a ranked program can still fail; Chapter 5 Theorem 5.28), that
iteration from any start works for unranked or cyclic programs (Chapter 5
Example 5.36 gives none, one and many models), or that $\bot$ behaves as a
number. It must not duplicate Chapter 5's correspondence theorem; it supplies
the *denotational* route to uniqueness that does not run the machine.

## Constraints

- **Notation.** Use exactly the symbols of `CONVENTIONS.md` Section 2
  ($[n]$, $\mathbf{Set}$, $\mathbf{Pfn}$, $\mathrm{Addr}_\Sigma$, $\mathrm{Env}_\Sigma$,
  $\Phi_P$, $\mathrm{Models}(P,\eta)$, $\mathrm{Dep}$, $r$, $\mu$,
  $\mathrm{Result}(\tau)$, $\downarrow v$, $\bot$; plain letters for sets,
  calligraphic for general categories; $\coprod$ for coproducts, never $+$).
  Introduce new symbols (for example for the recursion scheme maps) only once
  and add them to `CONVENTIONS.md`. Use the running example numbers of
  `CONVENTIONS.md` Section 3 and the Example 1.5 numbers
  ($d=1$, $N=2$, $X[0]=2$, $Z[0]=3$, $F(h)[0]=2h[0]$, $H=(5,12,26)$).
- **Back-references to Chapter 0.** Every categorical notion is introduced by a
  link to its Chapter 0 statement, not redefined: $F$-algebra and initial
  algebra (Definition 0.20, Proposition 0.21), $F$-coalgebra and
  $\mathcal{P}_{\mathrm{fin}}$ transition systems (Definition 0.22, Example 0.23),
  invariants (Definition 0.24), well-foundedness and measures (Definition 0.25,
  Proposition 0.26), equalizers and fixed points (Chapter 0 Section 7),
  Kleisli/`sequence` where the partial case enters. Use the existing anchors
  (`#def-0-20`, `#prop-0-21`, ...) as inline hyperlinks in the same form the
  other chapters use.
- **House style.** Match the existing chapters: numbered Definitions,
  Propositions, Theorems and Examples with `<a id=...>` anchors and hyperlinked
  references; "Why this matters for an agentic coder" and "Where this is used"
  paragraphs; an exercises section; GitHub-style section anchors.
- **Spec authority.** Nothing may contradict `papers/semantics/tensor_logic_semantics*.md`.
  The finite-history example is spec Section 27.4; the rank remark is Section 23.4.
- **Totality caveat.** All statements are for programs with a rank certificate and
  must carry the definedness side condition (the equation operator is defined
  only on $\mathrm{AdmEnv}(P)$).

## Approaches considered

- **A. Recursion schemes as the frame (chosen, with B as proof engine).** A
  one-step recurrence is a fold out of $(\mathbb{N},[0,\mathrm{succ}])$; a
  history-dependent one is course-of-values recursion; the rank certificate
  witnesses that the dependency coalgebra is well-founded, so the recursion has
  a unique solution. Most categorical; needs the notion of a recursive
  coalgebra, kept to the finite case.
- **B. Equation-operator iteration (chosen as the proof engine).** For a ranked
  program the equation operator reaches its unique fixed point after
  finitely many applications from any start. Elementary and close to Chapter 4.
- **C. Moore/Mealy machines over input streams (rejected).** Fits RNNs but
  fits histories badly (state grows) and adds a second coalgebra story next to
  Chapter 5's.

Why A with B: B proves the unique-model result using only definitions the
course already has, A gives it a name and extends it to histories and windows,
and together they answer when iteration is safe, which Chapter 0 Section 7
explicitly leaves open.

## Proposed content (the builder may reorder)

1. **A recurrence program** (recap, anchored on Example 1.5): initial slice,
   step statement, persistent input; slices $H_l$; collected equations.
2. **Why the dependency coalgebra is the recursion (the headline theorem).**
   The dependency coalgebra $(\mathrm{Addr}_\Sigma,\mathrm{Dep})$ of Chapter 5; a
   rank certificate makes it well-founded (Chapter 5 Proposition 5.26). The
   recursion theorem: for a finite well-founded $\mathcal{P}_{\mathrm{fin}}$-coalgebra
   and any rule that computes the value at $a$ from the values at $\mathrm{Dep}(a)$
   (here, collection of the bodies), there is exactly one assignment satisfying the rule.
   Prove it for the finite case only, by induction on the rank. This theorem
   is the headline; folds and histomorphisms are its special cases.
3. **Folds.** The dependency coalgebra maps by a lax morphism (Chapter 5
   Definition 5.25) to $(\mathbb{N},\mathrm{pred})$ via the time coordinate $l$. When
   $\mathrm{Dep}$ at slice $l+1$ lies in slice $l$ only, the relevant coalgebra on
   the time axis is the single-predecessor one, the inverse of the initial
   algebra $[0,\mathrm{succ}]$ (Chapter 0 Proposition 0.21, by Lambek's lemma),
   and the recursion theorem reduces to the unique algebra morphism out of the
   initial algebra. The builder must check and state the Lambek step explicitly.
4. **Windows and course-of-values (histomorphisms).** When slice $l+1$ reads
   an unbounded set of earlier slices (a KV cache, causal attention), the
   relevant coalgebra on the time axis is $(\mathbb{N},\mathrm{pred})$ itself, which
   is course-of-values recursion; a bounded read window gives a bounded-history
   fold. The classification is by the shape of $\mathrm{Dep}$ along **one
   distinguished time axis** (a "scan program": one history axis, unit stride;
   multi-axis and strided scans are non-goals, stated as such) and is a
   *definition* on that class, with RNN and KV-cache examples chosen to fit.
5. **Iteration as the engine.** Let $P$ have a rank certificate, and let $L$
   be the number of defined addresses in the longest chain of $\mathrm{Dep}$
   among defined addresses ($L\le\max r$). Let $\rho_0\in\mathrm{AdmEnv}(P)$
   extend $\eta$. If every iterate $\Phi_P^k(\rho_0)$, $k\le L$, lies in
   $\mathrm{AdmEnv}(P)$, then $\Phi_P^{L}(\rho_0)$ is the unique model, and it
   is independent of $\rho_0$; proof by induction on the chain length. (For
   Example 1.5 with $d=1$, $N=2$: $L=3$, and from the zero start two
   applications give $H=(5,12,6)$, so $L-1$ is not enough.) **No claim is made
   when an iterate leaves $\mathrm{AdmEnv}(P)$:** a bad start can make a body
   undefined although a model exists, so leaving it says nothing about models.
   Contrast with Chapter 0 Section 7 (no iteration in general) and Chapter 5
   Example 5.36 (unranked programs with none, one or many models); the rank
   certificate is exactly what makes iteration safe.
6. **Agreement.** The recursion theorem, the iteration result, the unique
   model of Chapter 4 and the machine's run (Chapter 5 Theorem 5.28) coincide on
   Example 1.5. Show $5, 12, 26$ for the first three; for the machine, point to
   Chapter 5 Example 5.35, which already gives the schedule and the measure
   $\mu:9\to0$. No new machine trace is written.
7. **Partiality.** A short proposition with proof: if a step body is undefined
   at some slice the whole collected result is undefined (strict pairing,
   Chapter 3), not skipped. The recursion theorem is about total rules on
   $\mathrm{AdmEnv}(P)$; this proposition says what happens off it.
8. **Limits.** What the chapter does not cover (compiled scans, in the outlook chapter;
   unranked recurrences; nonterminating or multi-model programs).
9. **Exercises.** Including an unranked recurrence with no, one and many
   models, and a window recurrence.

## Housekeeping this change makes

- **Placement (confirmed by the owner, 2026-12-10).** Insert as **Chapter 6**, after the
  operational chapter (it needs the rank certificate); the Lean chapter
  becomes 7 and the outlook 8. This renumbers files, statement numbers, anchors
  and every cross-reference in Chapters 0-8, README, CONVENTIONS and DESIGN. There is
  **no renumbering script in the repo**: the anchor and link pass was done with a
  one-off script outside the repository. The builder must write a one-off renumber
  script (file rename, `def-6-*`/`prop-6-*` to `*-7-*` and so on, statement numbers in
  text, `Chapter 6/7` prose) and a link-resolution check, and run both.
  `assessment/` is frozen as historical record (it cites the old numbering) with
  one note saying so. (Rejected: appending as Chapter 8 after the outlook.)
- **Outlook-chapter section** (the current Chapter 7, whatever its final number). A short subsection "Compiled scans" under
  batching and scans: what the scan plan refines, state carry versus buffers,
  step masks and windows, pointers to `papers/semantics/jax_scan_record.md`,
  the step-mask and guarded-causality records, and Part V Section 33. A summary
  with pointers only, in the style of the existing outlook; no categorical
  development.
- `README.md` (reading order table), `CONVENTIONS.md` (file table, new symbols)
  and `DESIGN.md` (decision, authoring note) are updated. The `assessment/`
  material is not changed in this slice; adding scan questions is left open.

## What is left to the builder

Exact theorem statements and proofs (within the stated caveats), section order,
how much of the recursive-coalgebra vocabulary to name (the proofs must not
depend on more than the finite case), the examples beyond Example 1.5, and the
exercise set. Whether to name "hylomorphism" and "histomorphism" explicitly is
the builder's call, provided each is tied to a Chapter 0 definition.

## Verification

- Every link and anchor resolves (script) after renumbering.
- Every Lean name cited exists in `leanncd` (grep).
- The numbers $5, 12, 26$ and any new worked example are computed, not typed.
- No statement contradicts Chapter 4 Proposition 4.12 or Chapter 5
  Theorem 5.28; each overclaim in the anti-goals list is checked absent.
- Notation check against `CONVENTIONS.md` Section 2 (no new symbol clashes).
