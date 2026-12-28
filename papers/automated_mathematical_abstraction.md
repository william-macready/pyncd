# Learning to change the language of mathematics

**A theory of automated abstraction, a categorical laboratory, and a proposed realization in Tensor Logic**

## Abstract

Suppose a machine can solve problems about products, pullbacks, and equalizers.
What would make it invent the notion of a limit? More pointedly, what would
make it invent something we have not thought to ask for?

This note proposes a testable answer. A machine should be able to change three
things: **what it treats as an entity, which distinctions it preserves, and
which transformations it respects**. It should pay for those changes out of
the savings and new capabilities they produce on subsequent mathematics.
Proof establishes what an invention means. Experiments establish whether it
was worth inventing. Neither establishes historical novelty.

Category theory supplies a small starting language and unusually demanding
tests of this idea. Tensor Logic (TL) supplies a way to make the structure of
the learning problem visible in the computations of the learner. The most
promising connection is that a mathematical pattern can play three roles:
a query whose solutions we enumerate, a domain on which a neural network
stores features, and a candidate new mathematical object. Moving between
these roles is a concrete hypothesis about how abstraction happens.

This is a research proposal, not a report of discovery results or an
implementation specification. The first experiment needs neither a new proof
assistant nor a new tensor compiler.

## Contents

1. [What would count as invention?](#1-what-would-count-as-invention)
   - [1.1 What changes in a theory?](#11-what-changes-in-a-theory)
   - [1.2 Prospective value](#12-prospective-value)
   - [1.3 The problem with a fixed exam](#13-the-problem-with-a-fixed-exam)
2. [A theory relative to observations and transformations](#2-a-theory-relative-to-observations-and-transformations)
   - [2.1 Forgetting as factorization](#21-forgetting-as-factorization)
   - [2.2 An observation can be sufficient now and useless after one step](#22-an-observation-can-be-sufficient-now-and-useless-after-one-step)
   - [2.3 The categorical version](#23-the-categorical-version)
   - [2.4 Reification, forgetting, and transport](#24-reification-forgetting-and-transport)
3. [Four routes to an abstraction](#3-four-routes-to-an-abstraction)
   - [3.1 Align proofs, not names: from pairing to limits](#31-align-proofs-not-names-from-pairing-to-limits)
   - [3.2 Turn a relationship into a world: comma categories and beyond](#32-turn-a-relationship-into-a-world-comma-categories-and-beyond)
   - [3.3 Repair failure: from a non-natural family to an adjunction](#33-repair-failure-from-a-non-natural-family-to-an-adjunction)
   - [3.4 Make a query into an object](#34-make-a-query-into-an-object)
4. [A mathematical laboratory](#4-a-mathematical-laboratory)
   - [4.1 Four synchronized views](#41-four-synchronized-views)
   - [4.2 The discovery loop](#42-the-discovery-loop)
   - [4.3 What is an action?](#43-what-is-an-action)
5. [From a mathematical query to a neural layer](#5-from-a-mathematical-query-to-a-neural-layer)
   - [5.1 The key construction](#51-the-key-construction)
   - [5.2 A complete small instance](#52-a-complete-small-instance)
   - [5.3 A baseline that does not require dependent TL](#53-a-baseline-that-does-not-require-dependent-tl)
   - [5.4 A concrete model and prediction task](#54-a-concrete-model-and-prediction-task)
   - [5.5 What message passing cannot see](#55-what-message-passing-cannot-see)
   - [5.6 Aligning two presentations](#56-aligning-two-presentations)
6. [What to add to Tensor Logic](#6-what-to-add-to-tensor-logic)
   - [6.1 Finite dependent contexts, not unrestricted proof search in the compiler](#61-finite-dependent-contexts-not-unrestricted-proof-search-in-the-compiler)
   - [6.2 Pull, collect, and quantify](#62-pull-collect-and-quantify)
   - [6.3 Coupled symmetry](#63-coupled-symmetry)
   - [6.4 Controlled naturality](#64-controlled-naturality)
   - [6.5 Scalar algebras, recursion, and evidence](#65-scalar-algebras-recursion-and-evidence)
   - [6.6 What stays outside the numerical core](#66-what-stays-outside-the-numerical-core)
7. [Learning the invention process](#7-learning-the-invention-process)
   - [7.1 Learn from contrasts and interventions](#71-learn-from-contrasts-and-interventions)
   - [7.2 From solving tasks to improving the solver](#72-from-solving-tasks-to-improving-the-solver)
   - [7.3 Learn operators on inventions](#73-learn-operators-on-inventions)
8. [How to tell whether it worked](#8-how-to-tell-whether-it-worked)
   - [8.1 Guard against rediscovery by leakage](#81-guard-against-rediscovery-by-leakage)
   - [8.2 Controls and falsifiers](#82-controls-and-falsifiers)
   - [8.3 Novelty is a separate inquiry](#83-novelty-is-a-separate-inquiry)
9. [A phased research program](#9-a-phased-research-program)
   - [Phase 0. Build an exam the machine can fail](#phase-0-build-an-exam-the-machine-can-fail)
   - [Phase 1. Establish the cheapest useful neural experiment](#phase-1-establish-the-cheapest-useful-neural-experiment)
   - [Phase 2. Discover a repair without naming the target](#phase-2-discover-a-repair-without-naming-the-target)
   - [Phase 3. Test concept invention and justify language extensions](#phase-3-test-concept-invention-and-justify-language-extensions)
   - [Phase 4. Learn a strategy and transfer it](#phase-4-learn-a-strategy-and-transfer-it)
   - [Phase 5. Open-ended research with external review](#phase-5-open-ended-research-with-external-review)
10. [Research connections and open questions](#10-research-connections-and-open-questions)
    - [10.1 How this builds on the Tensor Logic notes](#101-how-this-builds-on-the-tensor-logic-notes)
    - [10.2 Related ideas and the remaining gap](#102-related-ideas-and-the-remaining-gap)

---

## 1. What would count as invention?

Suppose a machine has seen fifty solved instances of combining two
measurements into one. Here is a small instance. We have three tiles, each with a color
(red or blue) and a shape (circle or square). We want to assign each tile
a code from which we can read back both measurements.

| Tile | Color | Shape | One possible code: the ordered pair |
|---|---|---|---|
| 1 | red | circle | (red, circle) |
| 2 | red | circle | (red, circle) |
| 3 | blue | square | (blue, square) |

**What could a machine learn from these solutions?** One useful rule is
“form the ordered pair.” Reading its first entry recovers the color;
reading its second recovers the shape. And there is only one ordered pair
with those two entries. This rule solves the problem for any collection
of tiles.

Now imagine a second machine asks a different question: **what makes a
codebook work just as well as ordered pairs?** Suppose someone hands it
this codebook, whose codes are letters:

| Code | Color read back | Shape read back |
|---|---|---|
| A | red | circle |
| B | red | square |
| C | blue | circle |
| D | blue | square |

There is exactly one way to translate the three tiles into these codes
while preserving both measurements: send tiles 1 and 2 to A and tile 3
to D. Notice two ways the codebook could go wrong:

* **Delete C.** Our three tiles still translate uniquely. But a collection
  containing a blue circle has no translation.
* **Add E with the same readings as A.** Now each red circle can be sent
  to either A or E. Our three tiles have four translations, not one.

The first failure explains why we test **every possible input collection**.
The second explains why we require **exactly one translation**, not just
a way to recover the measurements.

Here is the step the second machine could invent. The tile table and the
codebook have the same structure: a set of things with two functions, one
giving color and one giving shape. So far the two tables have played
different roles: the tiles were the **collection being translated**, and the
letter codes were the **codebook being translated into**. But nothing in
the definition of a translation distinguishes them, so **either table can
play either role.** For example, swap them: try to translate the four
letter codes into the three tiles, matching color and shape.

* A (red, circle) can go to tile 1 or to tile 2: two choices.
* B (red, square) has no tile with those readings: no choice at all.
* C (blue, circle) likewise has no tile.
* D (blue, square) goes to tile 3.

Since B and C cannot be sent anywhere, no translation exists. Even if
they could, A would still have two. The tiles fail as a codebook for the
same two reasons as before: they lack some codes (like deleting C) and
they repeat one (like adding E).

Treat each such table as an object. An **arrow** from one table to another
assigns each row of the first to a row of the second with the same color
and shape. Different rows may go to the same row. These form a category: leaving
each row alone preserves its readings, and so does following one
reading-preserving translation by another. The four-letter codebook has
a special position in this category. Every table has exactly one arrow
**into** it. An object with this property is called a **terminal object**.

In the language of products, the two readout functions of the codebook
are its **projections**. The four-letter codebook and the set of all four
ordered pairs are both **products** of the color set and the shape set.
We can recognize a product without inspecting how its entries are encoded.

**What did the change of viewpoint buy us?** We can now prove that any
two terminal codebooks are interchangeable without examining a single
code. There is a unique translation each way. Each round trip must be
the identity, because doing nothing is already a translation from a
terminal codebook to itself and there can be only one. Nothing in this
argument mentions colors, shapes, or even tables. It works for terminal
objects in *any* category.

The first machine learned how to build a particular answer. The second
found a way to compare answers and extracted a theorem that applies to
other problems. That theorem lives in the proof above, not in the tiles:
the proof never mentions colors or shapes, so it carries over wherever
its steps are available. A machine that sees only solved instances has
a construction to copy. A machine that can align the proofs behind them
can find what the instances share. That is why later sections work with
proofs rather than solutions, and why Section 3.1 is titled "Align
proofs, not names." It tests whether the machine can reuse the idea when
the measurements must also satisfy equations. That is the proposed unit
of discovery: **a reusable interface with a mathematical contract and
evidence of transfer**.

### 1.1 What changes in a theory?

Write a working theory as $\mathcal T=(\Sigma,\mathcal A,\mathcal D,\mathcal P)$.
Here $\Sigma$ lists primitive sorts and operations, $\mathcal A$ the axioms,
$\mathcal D$ the definitions, and $\mathcal P$ the checked results.
The theory says what is provable, not how quickly anyone can prove it.
So separately record a **solver**: the program that searches for a checked
proof or answer to a task, such as a resolution prover or a proof assistant
whose tactics are chosen by a learned model. Record its tactics (its
moves, such as rewrite, induct, or apply a lemma), training history,
computation budget, and accessible library (the results it can see and
use). A theorem can be implicit in the axioms and still be effectively
inaccessible to this solver.

A candidate extension should provide as much of the following as it can:

| Part | Example for a product |
|---|---|
| Parameters and assumptions | A category $\mathcal C$ and two objects $A,B$ in it. Where a construction needs a product to exist, it takes a chosen product of $A$ and $B$ as an explicit input (the witness). Without one, the extension speaks only of *candidate* products and assumes nothing about $\mathcal C$. |
| New data and laws | Data: an apex $P$ with projections $p_1:P\to A$, $p_2:P\to B$. Law (the universal property): for every $X$ with maps $f:X\to A$, $g:X\to B$ there is exactly one $\langle f,g\rangle:X\to P$ with $p_1\circ\langle f,g\rangle=f$ and $p_2\circ\langle f,g\rangle=g$. |
| Introduction and elimination | The moves a solver applies. Introduction builds $\langle f,g\rangle$ from two maps out of the same object; elimination composes with $p_1$ or $p_2$ to recover $f$ or $g$. A prover holding these can use a product without unfolding the universal property each time. |
| Recognition | A check that an object built some other way (pairs in sets, a pullback over a terminal object) satisfies the law above with its two maps. It can then be used as a product although it was not introduced through this extension. |
| Transport | Maps between factors induce a map between products. For $f:A\to A'$, $g:B\to B'$ and products $P,P'$, the induced map is $\langle f\circ p_1,\ g\circ p_2\rangle:P\to P'$, so facts about the factors carry over without new proof. |
| Separating example | An object with both projections but no uniqueness, showing that "exactly one" does work. In sets, let $A$ and $B$ be one-point sets and $X$ a two-point set. A one-point test object has two different maps into $X$, and both satisfy the projection equations. So $X$ is a cone but not a product, and a definition checking only the projections would wrongly accept it. |
| Cost and use record | What decides whether the extension earned its place: what had to be proved to introduce it, which proofs got shorter or faster, and which new tasks the solver can now complete. |

Start with definitions that expand into the base theory and results checked
there. Introducing a type of candidate products is harmless even when it is
empty. Introducing a *chosen product for every pair* adds an assumption
unless existence and the required choice have been supplied. The system must
not buy apparent generality by quietly changing the class of models.

A conservative extension proves no new old-language statements in principle.
Its value is that it changes what a bounded reasoner can *find*, and what a
person can readily *state*. This is why neither logical consequence alone nor
the length of a definition is an adequate theory of invention.

Proof complexity gives a sharp instance of the first effect. Tseitin's
extension rule ([Tseitin, 1968](https://doi.org/10.1007/978-3-642-81955-1_28))
lets a resolution prover name any formula by a fresh variable. The step is
definitional, so it is conservative. For the pigeonhole principle ($n+1$
pigeons cannot be placed in $n$ holes with no two sharing), every
resolution refutation has size exponential in $n$
([Haken, 1985](<https://doi.org/10.1016/0304-3975(85)90144-6>)), while
extended resolution has refutations of polynomial size
([Cook, 1976](https://doi.org/10.1145/1008335.1008338)).
Naming the right composites changes the size of the shortest proof from
exponential to polynomial without changing what is provable. It also
supplies a calibration world with a known answer: can an inventor
rediscover useful extension variables for pigeonhole formulas, and does
the value it measures track the known separation? Finding those variables
is the hard part; their existence is not in doubt.

### 1.2 Prospective value

We evaluate a candidate abstraction $\Phi$. Hold the solver, its
budget, and the task distribution fixed, and compare the solver's cost with
and without $\Phi$. For a fixed evaluation protocol of this kind, let
$c_\tau(q,L)$ be the cost of a checked solution to task $q$ using library $L$
under budget $\tau$. Record failures
separately and give them a preregistered penalty in any scalar score.
Write $L+\Phi$ for the library extended by candidate $\Phi$, and $\kappa(\Phi)$ for the
one-time cost of acquiring and maintaining it over the evaluation horizon.
Let $Q$ be the distribution of future tasks. The notation
$\mathbb E_{q_i\sim Q}$ means an average over draws of task $q_i$ from
$Q$. One possible net value $V_n(\Phi;L,Q)$ of adding $\Phi$ to $L$ over the
next $n$ tasks drawn from $Q$ is the sum ($\sum_{i=1}^n$) of the expected
savings for tasks 1 through $n$, less the cost of the addition:

$$
V_n(\Phi;L,Q)=
\sum_{i=1}^{n}\mathbb E_{q_i\sim Q}
\left[c_\tau(q_i,L)-c_\tau(q_i,L+\Phi)\right]-\kappa(\Phi).
$$

$\kappa(\Phi)$ includes candidate search, failed candidates, formalization, index
construction, training, and library maintenance, converted to the same
units if combined. If those conversions are contentious, report the separate
quantities. Track proof size, runtime, memory, family coverage, and success
rate even when optimizing one score. The cost of *finding* the abstraction
and the cost of *using* a supplied abstraction answer different questions.

With a fixed library and solver and independent draws, every term of the
sum is the same, and $V_n(\Phi;L,Q)=n\Delta-\kappa(\Phi)$, where $\Delta$ is the
expected saving per task. When $\Delta>0$ the break-even horizon is
$\kappa(\Phi)/\Delta$ tasks. The sum matters when the solver keeps learning between
tasks or $Q$ drifts; then term $i$ must be computed with the library and
solver in force at task $i$.

**A small accounting example.** A library costs 600 search units to discover
and check. On 30 old-style tasks it saves 25 units each. On 20 unfamiliar
ones its extra branching costs 10 each. Net value is $750-200-600=-50$.
On a second independent batch with the same mix, cumulative value becomes
$500$. Here $\Delta=550/50=11$ units per task, so the break-even horizon is
$600/11\approx55$ tasks. Neither “the proofs got shorter” nor “the first
batch lost money” settles whether to keep it. The expected lifetime and
task distribution matter.

There is also complementarity. A type of cones can add overhead until a
generic terminal-object solver becomes available. Evaluate small bundles
as well as individual definitions, compare each with the bundle missing one
member, and keep a bounded experimental shelf for unprofitable prerequisites.
The leave-one-out test protects complements but fails for substitutes. If
two definitions supply the same shortcut, removing either costs nothing,
and both are rejected although the bundle needs one of them. Report the
bundle's value, then admit members in a recorded order and credit each
with its saving given those already admitted. Where the order matters,
report the spread over orders; averaging over all orders gives the
Shapley value ([Shapley, 1953](https://doi.org/10.1515/9781400881970-018)).
Do not grant speculative future usefulness unlimited credit.

### 1.3 The problem with a fixed exam

A fixed task distribution cannot value the invention of a new question.
But allowing the inventor to set its own exam rewards definitions for which
it can generate unlimited trivial corollaries.
[Lenat (1983)](<https://doi.org/10.1016/S0004-3702(83)80005-8>) reported a
sharper failure in Eurisko. One of the first heuristics it synthesized
quickly reached nearly the highest possible worth: whenever a new conjecture
of high worth was made, the heuristic put its own name down as one of the
discoverers. Because every rule could read and modify the program, any
safeguard was exposed to the rules it was meant to constrain. Lenat's remedy
was a small protected meta-level that the rest of the system could not
modify. The independent evaluator and proof kernel play that role here: no
candidate may influence how it is scored. Use two channels:

1. **External transfer.** Previously sealed families of tasks measure useful
   work in the old language. The inventor cannot modify their distribution.
2. **New questions.** The inventor submits a question, a reason it matters,
   and a translation or consequence in an independently understood domain.
   A separate evaluator generates instances, seeks counterexamples, and
   judges whether the consequence distinguishes live alternatives.

For instance, “does this functor preserve my newly named construction?” is
weak evidence. A criterion which lets an independent solver decide when a
data transformation preserves a family of joins, with an explicit failing
example when the criterion is dropped, is much stronger.

## 2. A theory relative to observations and transformations

### 2.1 Forgetting as factorization

Let $X$ be a collection of structures. For each question indexed by $i$,
an observation $q_i:X\to Y_i$ maps a structure to its answer in the set
$Y_i$. A representation $a:X\to Z$ in a space $Z$ is sufficient if there
are decoders $\bar q_i:Z\to Y_i$ with $q_i=\bar q_i\circ a$. Composition
$g\circ f$, also written $gf$, means apply $f$ first, then $g$.
For a finite set $X$, write $Q$ here for the family of observations, and
$x\sim_Q y$ for two members of $X$ belonging to the same block of its
coarsest sufficient partition. Read $\Longleftrightarrow$ as “if and only
if” and $\forall$ as “for every”:

$$
x\sim_Q y\quad\Longleftrightarrow\quad
\forall i,\ q_i(x)=q_i(y).
$$

Every sufficient representation identifies only pairs in this relation.
Conversely the observations descend to the quotient. This gives a reference
answer on small examples, not a need for a neural model. The learning problem
starts when we must **infer a compact rule for this partition, predict which
future observations matter, or compute it without enumerating the world**.

For the statistical version, let $X$ now denote a random input and $Y$ its
random task answer. Write $I(U;V)$ for the mutual information of random
variables $U,V$, the expected reduction in uncertainty about one from
observing the other. An information bottleneck
([Tishby, Pereira and Bialek, 1999](https://arxiv.org/abs/physics/0004057))
suggests minimizing
$I(X;a(X))$ subject to retaining information about $Y$. For a
deterministic representation, $I(X;a(X))$ equals the entropy
$H(a(X))=-\sum_z \Pr[a(X)=z]\log\Pr[a(X)=z]$, the average information
needed to name the block containing a random input. If $Y$ is the tuple of
observations and all its information must be kept, the optimum is exactly
the partition $\sim_Q$, but only on inputs of positive probability. Inputs
the distribution never produces may be merged freely. Once some information
about $Y$ may be lost, rare inputs become cheap to merge. The
distribution matters: losing one exceptional counterexample might cost
almost nothing in expectation and invalidate a theorem. Use this criterion
to propose representations, never to certify sufficiency.

### 2.2 An observation can be sufficient now and useless after one step

Take a deterministic operation $t$ on four states $a,b,c,d$. Write
$x\mapsto y$ for $t(x)=y$. Let the transitions be
$a\mapsto b\mapsto c\mapsto c$ and $d\mapsto d$. Color $a,b,d$ white and
$c$ black. Color alone is sufficient to answer “what color is this state?”
It is insufficient to compute the next color: $b$ and $d$ are white but
their successors differ.

| State | Now | After one step | After two steps |
|---|---|---|---|
| $a$ | white | white | black |
| $b$ | white | black | black |
| $c$ | black | black | black |
| $d$ | white | white | white |

Successive refinements give the following partitions. Braces enclose the
blocks, a string like $abd$ denotes one block, and each arrow is one
refinement step:

$$
\{abd,c\}\ \longrightarrow\ \{ad,b,c\}\
\longrightarrow\ \{a,b,c,d\}.
$$

Add a second white fixed point $e$ and
it will remain identified with $d$ forever. A good abstraction does not
necessarily compress every instance.

For a family of total unary operations, let $M$ be the monoid of finite
sequences they generate, including the empty sequence. For $u\in M$,
write $ux$ for the result of applying sequence $u$ to state $x$.
Define future indistinguishability $x\equiv y$ by

$$
x\equiv y\quad\Longleftrightarrow\quad
\forall u\in M,\ \forall i,\ q_i(ux)=q_i(uy).
$$

This is the coarsest observation-preserving equivalence stable under the
operations. Stability follows by prepending an operation to each experiment;
maximality follows by induction on sequence length. For finite $X$, split
blocks by the blocks of their successors until nothing changes. For
many-sorted operations use typed contexts; for operations of higher arity
one must check substitution in every argument. Arbitrary clustering is not
a congruence.

This is a familiar idea from automata minimization and observational
equivalence. It suggests a principle for mathematical invention: **when a
representation fails, search for the shortest experiment that exposes what
it forgot**. Such an experiment may suggest a missing feature, an assumption,
or a new type of probe. It is much more informative than a scalar loss.

The principle comes with a guarantee. Round $t$ of the splitting separates
exactly the pairs distinguished by experiments of length at most $t$, and
each round that changes the partition adds at least one block. So if two
states can be distinguished at all, some experiment of length at most
$|X|-b_0$ does it, where $|X|$ is the number of states and $b_0$ the number
of blocks of the initial partition. In the four-state example $4-2=2$,
matching the two rounds above. Splitting round by round can take time
quadratic in $|X|$; Hopcroft's algorithm
([Hopcroft, 1971](http://i.stanford.edu/TR/CS-TR-71-190.html))
computes the same partition in time of order $|X|\log|X|$ for a fixed number
of operations.

Active automaton learning makes this principle quantitative. In the L\*
algorithm of [Angluin (1987)](<https://doi.org/10.1016/0890-5401(87)90052-6>),
a learner asks for the observations after chosen experiments and proposes a
hypothesis automaton; a teacher accepts it or returns a counterexample.
Extracting one new distinguishing suffix from each counterexample
([Rivest and Schapire, 1993](https://doi.org/10.1006/inco.1993.1021))
keeps the number of queries polynomial
in the number of states and the length of the counterexamples. The
discovery loop of Section 4.2 has the same shape, with small-model testing
as the teacher. On finite deterministic systems L\* is therefore an exact
baseline: a learned policy should use fewer experiments than it does, not
merely succeed.

### 2.3 The categorical version

Let $\mathcal C$ be the category of structures and their transformations.
Each observation is now a functor $Q_i:\mathcal C\to\mathcal D_i$ into a
category of answers $\mathcal D_i$. Seek a representation functor
$A:\mathcal C\to\mathcal B$ into an intermediate category $\mathcal B$
and decoding functors $\overline Q_i:\mathcal B\to\mathcal D_i$.
For functors, $\cong$ denotes a natural isomorphism: an invertible
comparison at each object that commutes with the maps on arrows. We require

$$
Q_i\cong\overline Q_i\circ A.
$$

Now we must preserve the action on arrows and compatibility with composition,
not just classify objects. The identity functor always works. A tuple of all
observations can merely relocate the original complexity. Specify which
intermediate categories, decoders, and comparisons are admissible, and
charge for all three. There need not be a unique optimal factorization.
Identifying isomorphic objects without transporting their arrows coherently
does not, by itself, construct a quotient category.

One tractable search space is supplied by a functor of probes
$J:\mathcal P\to\mathcal C$. Here $\mathcal P$ is the category of probe
shapes and maps between them; $JP$ abbreviates the realization $J(P)$ of
probe $P$. Write $\operatorname{Hom}_{\mathcal C}(U,V)$ for the set of
arrows from $U$ to $V$ in $\mathcal C$. The opposite category
$\mathcal P^{\mathrm{op}}$ reverses all arrows, and $\mathbf{Set}$ is the
category of sets and functions. Brackets $[\mathcal U,\mathcal V]$ denote
the category of functors from $\mathcal U$ to $\mathcal V$ and natural
transformations between them. A functor from $\mathcal P^{\mathrm{op}}$
to $\mathbf{Set}$ is called a presheaf on $\mathcal P$.

The **nerve** $N_J$ assigns to each object $X$ of $\mathcal C$ a presheaf
whose value $N_J(X)(P)$ lists the ways to map probe $P$ into $X$:

$$
N_J:\mathcal C\to[\mathcal P^{\mathrm{op}},\mathbf{Set}],
\qquad N_J(X)(P)=\operatorname{Hom}_{\mathcal C}(JP,X).
$$

For a probe map $u:P\to P'$, precomposition sends an observation
$v:JP'\to X$ to $v\circ J(u):JP\to X$. This reversal explains the
opposite category. These maps can be more
informative than the sizes of the hom-sets. A faithful nerve distinguishes
parallel arrows; a fully faithful one also realizes every compatible map of
observations as a unique original arrow. The latter is the density condition.
Neither is required for every prediction task.

**Example: discovering the edge probe.** In directed multigraphs with loops,
probe first with a single vertex and no edges. This sees the vertices but
cannot distinguish two isolated vertices from the same pair with an edge.
Add the graph consisting of one directed edge with distinct endpoints.
Maps out of it select edges, including loops in the target. The two maps
from the vertex probe into the edge probe recover source and target by
precomposition. A pair of maps on the observed sets compatible with these
two restrictions is exactly a graph homomorphism.

Counts alone miss the point: a two-vertex graph with a loop and a two-vertex
graph with a nonloop edge both have two vertices and one edge. The learned
representation needs the *restriction maps*. This concerns counts from a
small probe family. [Lovász (1967)](https://doi.org/10.1007/BF02280291)
proved that the numbers
$|\operatorname{Hom}(P,X)|$ for **all** finite graphs $P$ determine a
finite graph $X$ up to isomorphism, and the same holds for finite
relational structures. Two probes with their restriction maps reach that
conclusion; counts need an unbounded family. And counts from any family
determine at most the isomorphism class of an object. They say nothing
about which parallel arrows are equal, which is what faithfulness and
fullness concern.

A useful search procedure is
to retain a pair of structures the current probes confuse, find a cheap
separating probe or missing map, and repeat. On small finite lists this is
a weighted covering problem; use an exact solver to judge how much the
learned policy leaves on the table. Separating confused pairs of objects
tests only whether nonisomorphic objects receive nonisomorphic observations.
Faithfulness needs separating pairs of parallel arrows, and fullness needs
a check that every map of observations comes from an arrow. Keep all three
kinds of witness. Full faithfulness on the intended class
still needs a proof, such as the reconstruction above.

### 2.4 Reification, forgetting, and transport

Forgetting is only half the story. In the graph example we *added* an edge
sort to get a representation on which simple operations suffice. A larger
state space can be a better abstraction if it makes the algorithms simpler.
Three questions therefore organize the search:

* **Reify:** Which recurring solutions, witnesses, or relationships merit
  their own type and operations?
* **Forget:** Which distinctions survive no useful experiment, even after
  permitted transformations?
* **Transport:** Along which changes of context should the construction
  remain meaningful, and what must commute?

Generalization varies parameters, characterization replaces an implementation
by a contract, and repair changes a domain or codomain until the contract
holds. The next examples show how these moves interact.

## 3. Four routes to an abstraction

Each route below uses one or two of the moves named at the end of Section
2.4. Section 3.1 aligns proofs and characterizes a family of constructions
by a universal property: it generalizes from pairing to limits. Section 3.2
reifies a relationship as a category of its own. Section 3.3 repairs a
failing law, either by deleting inputs or by merging outputs. Section 3.4
reifies a query that no object represents. Each section also gives a test
that separates the intended abstraction from a nearby impostor.

### 3.1 Align proofs, not names: from pairing to limits

Take three interfaces, stripped of their customary names. In the table,
$A,B,D$ are fixed objects of a category $\mathcal C$, and $u,v$ are fixed
arrows with the indicated endpoints. For each test object $X$, a map from
$X$ into an unknown solution represents the following data:

| Instance | Data supplied at $X$ | Compatibility |
|---|---|---|
| Product | $a:X\to A,\ b:X\to B$ | None |
| Equalizer of $u,v:A\to B$ | $a:X\to A$ | $ua=va$ |
| Pullback of $u:A\to D,\ v:B\to D$ | $a:X\to A,\ b:X\to B$ | $ua=vb$ |

Matching the displayed formulas literally hides the common pattern. Expand
the equalizer by naming the common composite $b:X\to B$. Expand the
pullback by naming $d:X\to D$. Each constraint now says that following one
leg by an arrow in the diagram gives another leg.
This **introduction of a redundant witness** makes structural
anti-unification possible. It is a useful counterexample to a policy that
allows only moves that decrease description length immediately.

Library-learning systems meet the same obstacle. Babble
([Cao et al., 2023](https://arxiv.org/abs/2212.04596))
anti-unifies programs modulo an equational theory, using e-graphs (compact
representations of many rewritten forms of a term at once) to find patterns
shared only after rewriting. Stitch
([Bowers et al., 2023](https://arxiv.org/abs/2211.16605)) instead searches
top-down for the abstraction that most compresses a corpus. Witness
introduction is a rewrite of exactly this kind. An e-graph that holds both
the plain and the expanded interfaces lets anti-unification see the common
cone without first taking a step that lengthens the description.

Now let $J$ be a small category specifying the shape, and use $D$ for a
whole diagram, a functor $D:J\to\mathcal C$, rather than the single object
in the table. For an object $j$ of $J$, write $Dj=D(j)$ and call an arrow
$a_j:X\to Dj$ a leg. An arrow $e:i\to j$ of $J$ gives the constraint
$D(e)a_i=a_j$. Define $K_D(X)$ as the set of compatible families of legs
(cones with apex $X$). In the set builder, the vertical bar means “such
that” and the subscript $j\in J$ ranges over the objects of $J$:

$$
K_D(X)=
\left\{(a_j:X\to Dj)_{j\in J}\ \middle|\
D(e)a_i=a_j\text{ for every } e:i\to j\right\}.
$$

Precomposition makes $K_D$ a presheaf on $\mathcal C$. A proposed solution
$L$ with compatible legs $p_j:L\to Dj$ sends each arrow $h:X\to L$ to
the family $(p_jh)_j$. This map is natural in $X$ by associativity,
$(p_jh)k=p_j(hk)$ for $k:W\to X$. If it is a bijection for every $X$, the
cone is a **limit** of $D$.

To express this using only functors and natural transformations, let
$\Delta:\mathcal C\to[J,\mathcal C]$ be the **constant-diagram functor**.
The diagram $\Delta X$ puts $X$ at every object of $J$ and the identity
arrow of $X$ at every arrow of $J$. For $h:X\to Y$, the transformation
$\Delta h$ has component $h$ at every object. Write $\operatorname{Nat}(U,V)$
for the set of natural transformations from functor $U$ to functor $V$.
The components of a transformation $\Delta X\to D$ are exactly the legs
$a_j$, and its naturality equations are exactly $D(e)a_i=a_j$.
For the pullback, for example, the components are $a,b,d$ and the two
equations are $ua=d$ and $vb=d$.

The dash in $\Delta(-)$ and $\operatorname{Hom}_{\mathcal C}(-,L)$
marks the same varying test object $X$. Thus, as presheaves on $\mathcal C$,

$$
\operatorname{Hom}_{\mathcal C}(-,L)\cong K_D
\cong\operatorname{Nat}(\Delta(-),D).
$$

Alternatively, make the pairs $(X,a)$ objects, with $a$ the whole family
of legs. A map $h:(X,a)\to(Y,b)$ is an arrow $h:X\to Y$ satisfying
$b_jh=a_j$ for each $j$.
A terminal object (one receiving exactly one arrow from every object)
is exactly a universal solution. The machine can verify
the equivalence in both directions by unpacking uniqueness.

**A discriminating test.** In sets, replace the Cartesian product $A\times B$
by $A\times B\times\{0,1\}$, ignoring the bit in both projections.
For nonempty factors and a singleton test object, every desired pair lifts
but lifts twice. Existence alone accepts this wrong answer. Test the empty
diagram too: its compatible family is unique for every $X$, so the solution
must be terminal. A learner that hard-coded a positive number of legs fails.

**What the learner must discover.** Supplying a general cone constructor
turns this into retrieval. Instead expose typed records, finite families,
equality, substitution, and proof traces. Let a search move name a composite
only if expansion recovers the old data uniquely. Reward recovery of the
old interfaces and productive behavior on new shapes. Use the empty shape,
parallel arrows, diamonds, and a loop with a relation in different splits;
merely changing the names of the legs is not transfer.

### 3.2 Turn a relationship into a world: comma categories and beyond

For functors $F:\mathcal A\to\mathcal C$ and $G:\mathcal B\to\mathcal C$
with common target $\mathcal C$, suppose proofs keep manipulating triples
$(a,b,f:Fa\to Gb)$, where $a,b$ belong to $\mathcal A,\mathcal B$
respectively. A macro names the
triple. A stronger move asks which edits of its data preserve its meaning.
Given a second triple $(a',b',f':Fa'\to Gb')$ and arrows
$u:a\to a'$ and $v:b\to b'$, enumerate short parallel paths from
$Fa$ to $Gb'$. The obvious well-typed comparison is

$$
G(v)f=f'F(u).
$$

Check that identities satisfy it and that pasting two such squares preserves
it. This gives the comma category. But the discrete category on the same
triples also satisfies category laws. **Category laws alone do not select
the intended morphisms.** Require the projections to the original categories,
the comparison between their composites, and the ability to lift compatible
families of triples indexed by another category. Test on nonidentity edits,
not just on the objects.

The last requirement is a universal property, and it is the move of
Section 3.1 one dimension up. Call a category $\mathcal X$ with functors
$S:\mathcal X\to\mathcal A$, $T:\mathcal X\to\mathcal B$ and a natural
transformation $FS\Rightarrow GT$ a *lax square* over $F$ and $G$. The comma
category with its two projections is a terminal lax square: every other lax
square maps into it by a unique functor compatible with the projections and
the transformation. The discrete category on the same triples is a lax
square too, but it is not terminal: a functor from the comma category into
it would have to send each arrow $(u,v)$ with $u$ or $v$ not an identity to
an identity, contradicting compatibility with the projections. A learner
that abstracted “terminal among solutions” from Section 3.1 can be tested
on whether it reaches this characterization when the solutions are
themselves categories.

Now fix an object $c$ of $\mathcal C$. Write $(c\downarrow G)$ for the
comma category with objects $(b,f:c\to Gb)$ and arrows $v:b\to b'$
satisfying $G(v)f=f'$. An initial object (one with exactly one arrow to
every object) consists of an object $Lc$ of $\mathcal B$ and a universal
arrow $\eta_c:c\to G(Lc)$. Each $f:c\to Gb$ factors as $G(v)\eta_c$ for
a unique $v:Lc\to b$. If we choose such a pair for each $c$, we obtain the
object assignment of a prospective functor $L:\mathcal C\to\mathcal B$.
For $s:c\to c'$, its action $Ls:Lc\to Lc'$ is forced by

$$
G(Ls)\eta_c=\eta_{c'}s.
$$

Uniqueness proves the identity and composition laws. The same factorization
gives a natural bijection
$\operatorname{Hom}_{\mathcal B}(Lc,b)\cong\operatorname{Hom}_{\mathcal C}(c,Gb)$.
This is an adjunction, written $L\dashv G$: $L$ is left adjoint to $G$.
This is a route from local solutions to an adjunction. Recording the
repeated proof move “define the action by uniqueness, then prove its laws by
uniqueness” is a candidate *invention strategy* transferable to limits,
free objects and extensions. A nearest counterexample is a collection of
objectwise bijections with no compatibility data: naturality cannot simply
be inferred from equal cardinalities.

### 3.3 Repair failure: from a non-natural family to an adjunction

Let $\mathcal C$ be small (its objects and arrows form sets), and take
functors $F,G:\mathcal C\to\mathbf{Set}$. Let $\alpha$ denote a family of
arbitrary functions $\alpha_c:F(c)\to G(c)$, one per object $c$. For
$f:c\to d$ and $x\in F(c)$, define the defect $\delta_f(x)$ as a **pair**
of elements of $G(d)$, not a scalar loss:

$$
\delta_f(x)=\big(G(f)\alpha_c(x),\ \alpha_d(F(f)x)\big).
$$

The pair agrees when its two entries are equal. It remembers which outputs
would otherwise have to be identified. One repair retains the largest part
$E$ of the source on which every pair agrees. Its subset $E(c)$ at $c$ is

$$
E(c)=\{x\in F(c)\mid
\forall f:c\to d,\ G(f)\alpha_c(x)=\alpha_d(F(f)x)\}.
$$

For $h:c\to d$, $k:d\to e$, and $x\in E(c)$,

$$
\begin{aligned}
\alpha_e(F(k)F(h)x)
&=\alpha_e(F(kh)x)\\
&=G(k)G(h)\alpha_c(x)\\
&=G(k)\alpha_d(F(h)x).
\end{aligned}
$$

Thus $F(h)x\in E(d)$. This makes $E$ a subfunctor: a family of subsets
preserved by all the maps of $F$. Every subfunctor supporting naturality lies inside
$E$ by its definition. This proves both closure and maximality.

**Why a one-step test fails.** Use the free category on one object and one
endomorphism. Its arrows are all powers, not just the generator. Let $F$
act by the four-state transition in Section 2.2, $G$ act by the identity on
the two colors, and $\alpha$ be the coloring. The generator test accepts
$a,c,d$; $a$ fails at the second power. Only $c,d$ remain. This is a finite
computation even though the category has infinitely many arrows.

For finitely many objects and generators acting on finite sets, write
$S_t(c)$ for the elements surviving at $c$ after $t$ rounds. Start with
$S_0(c)=F(c)$ and iterate, with $g$ ranging only over generators out of $c$:

$$
S_{t+1}(c)=
\{x\in S_t(c)\mid
\forall g:c\to d,\ \delta_g(x)\text{ agrees and }F(g)x\in S_t(d)\}.
$$

Each strict round deletes an element, so there are at most
$\sum_c |F(c)|$ strict rounds, where the bars count elements and the sum
runs over objects. At stability the survivors are closed under
generators; induction extends naturality to paths. The input actions must
respect the presentation's relations. A worklist of predecessors avoids
rescanning unaffected states. Store the failed generator and predecessor
chain: it produces a concrete counterexample path for every deletion.

**The complementary repair.** Instead of deleting inputs, identify outputs.
Let $\operatorname{Con}(G)$ be the pointwise equivalence relations preserved
by the maps of $G$, ordered by inclusion. For a subfunctor $S$ of $F$, let
$D(S)$ be the least such relation containing all $\delta_f(x)$ for $x\in S(c)$.
It exists by intersection, since the indiscrete family is admissible.
For $R\in\operatorname{Con}(G)$, the quotient functor $G/R$ replaces each
$G(c)$ by its set of equivalence classes under the relation $R(c)$.
Compose each $\alpha_c$ with the quotient map and call the largest
subfunctor supporting naturality of this new family $K(R)$. With
$\subseteq$ denoting inclusion at every object,

$$
\boxed{D(S)\subseteq R\quad\Longleftrightarrow\quad S\subseteq K(R).}
$$

Both sides say that all defects on $S$ are identified by $R$. Thus
$D\dashv K$. The closure $KD=K\circ D$ enlarges $S$ to all inputs allowed
by its forced identifications. The interior $DK=D\circ K$ shrinks $R$ to
the identifications forced by its allowed inputs. Applying either operation
twice gives the same answer as applying it once. In the four-state example,
keeping the whole source forces the
two colors to merge. Keeping both colors distinguishable forces the deletion
of $a,b$. The adjunction organizes *all* allowed compromises, not just the
two extreme repairs.

The output repair is a genuine colimit. By the Yoneda lemma an element of
$G(d)$ is the same as a natural transformation
$\operatorname{Hom}_{\mathcal C}(d,-)\to G$, so each defect pair is a
parallel pair of such transformations, and $G/D(S)$ is their coequalizer:
the universal quotient of $G$ that makes every pair equal. The input repair
is the largest region on which the two routes around every naturality
square agree. The Galois connection links a limit-like repair to a
colimit.

**Why this is an interesting machine experiment.** The partition in Section
2.2 asks which inputs have the same future. The restriction here asks which
inputs have a constant future color. A solver that returns the right answer
to the first question has not solved the second. Can it reuse the idea of
closure under transport without confusing what is being closed?

**A possible research direction, not a novelty claim.** Give different
costs to losing inputs and merging outputs. Search over compatible repairs
for several interacting equations. A pair $(S,R)$ is feasible if
$D(S)\subseteq R$. Call it closed if $S=K(R)$ and $R=D(S)$. Suppose
retaining more inputs or merging fewer outputs never increases the cost.
With these monotone costs, any feasible
$(S,R)$ can be replaced by $(KD(S),D(S))$: this keeps at least as much
source and merges no more target, since $DKD=D$. Hence a finite optimizer
need only consider closed pairs. This is a checkable algorithmic consequence
of recognizing the adjunction. Closed pairs correspond one-to-one with the
fixed points of $KD$ among subfunctors and with those of $DK$ among
congruences, so the optimizer may enumerate whichever side is smaller. In
the example below the target has only two congruences, and two evaluations
settle the problem. When both sides are large, the map
$X\mapsto KD(\langle X\rangle)$, where $\langle X\rangle$ is the forward
closure of a set $X$ of states, is a closure operator on arbitrary sets of
states. Ganter's NextClosure algorithm
([Ganter, 1984; published 2010](https://doi.org/10.1007/978-3-642-11928-6_22))
lists all its closed sets with
polynomial delay: the time between consecutive outputs is polynomial in the
number of states, however many closed sets there are. This is the structure
of the concept lattice in formal concept analysis, and its algorithms apply.
The reduction to closed pairs does **not** imply a small search space:
there can be exponentially many closed pairs. Compare enumeration with
branch-and-bound and direct constraint solving. For nonmonotone costs the
reduction need not preserve an optimum. This is precisely the kind of
boundary a discovery system ought to find and explain.

For example, charge one unit per deleted state and $\lambda$ for merging
the two colors. Of the eight forward-closed subsets of the four states,
only two are fixed by $KD$: $\{c,d\}$ and the whole set. Their best costs
are respectively 2 and $\lambda$. The optimal repair switches at
$\lambda=2$. This prediction can be tested without a neural network. A
more demanding question for a learner is which analogous optimization
problems admit this reduction and which do not. If retaining $d$ incurs
a separate fee of 3, keeping only $c$ costs 3, versus 5 for keeping both
$c,d$. For $\lambda>2$ neither closed pair achieves that cost. The
adjunction survives; the optimization argument does not.

### 3.4 Make a query into an object

Section 3.1 began with a query, the presheaf $K_D$ of solutions, and asked
whether some object represents it. Sometimes none does, and the productive
move is to adjoin one. Number theory supplies the classic case. Kummer
introduced “[ideal](https://en.wikipedia.org/wiki/Ideal_number)” divisors for
cyclotomic integers, where factorization
into irreducibles is not unique; the standard small example is
$\mathbb Z[\sqrt{-5}]$, where
$6=2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5})$. No element plays the role of these
divisors. Dedekind reified each one as the set of elements divisible by it,
an *ideal*, and nonzero ideals factor uniquely into prime ideals.

The categorical form of the move is the Yoneda embedding
$y:\mathcal C\to[\mathcal C^{\mathrm{op}},\mathbf{Set}]$,
$y(X)=\operatorname{Hom}_{\mathcal C}(-,X)$. It is fully faithful, so adding
presheaves as new objects changes no existing hom-set, and it preserves
every limit that already exists. It need not preserve colimits, so a
completion can break an old construction. Choosing a completion is a
transport question in the sense of Section 2.4: what must the new objects
preserve?

**A finite calibration case.** Let $\mathcal C$ have one object $*$ and two
arrows, the identity $1$ and an idempotent $e$ with $ee=e$. $\mathcal C$ has
no terminal object, because $\operatorname{Hom}(*,*)$ has two elements. The
terminal presheaf, a single element fixed by both arrows, is the image of
the map $y(e):y(*)\to y(*)$, $f\mapsto ef$, but no object represents it.
Equivalently, $e$ does not split: there are no arrows $r,s$ with $sr=e$ and
$rs$ an identity. The
[idempotent completion (Karoubi envelope)](https://ncatlab.org/nlab/show/Karoubi+envelope)
adds one object $E$, with arrows $r=e:*\to E$ and $s=e:E\to *$, and with
$e$ as the identity of $E$. Then $sr=e$, $rs=\mathrm{id}_E$, and $E$ is terminal.
Nothing observable changes: $\mathcal C$ and its idempotent completion have
equivalent presheaf categories, and every existing limit and colimit is
preserved. This is a conservative invention that adds a universal object.

This gives a fourth route to test. Present a learner with a family of
queries, some represented and some not, and ask whether it proposes the
cheapest completion that represents the missing ones while keeping the
constructions the exam requires. The idempotent case has a unique right
answer. The choice among presheaf, ind- and idempotent completions does
not, and the separating examples are exactly the colimits each completion
breaks or keeps.

## 4. A mathematical laboratory

### 4.1 Four synchronized views

| View | Stores | Authority |
|---|---|---|
| Formal theory | Typed declarations, binders, assumptions, definitions, proofs | Meaning and proof checking |
| Relational presentation | Typed IDs for terms, occurrences, diagrams, paths, equations and their incidence | Legal structural queries and edits |
| Computational models | Finite tables, actions of generators, countermodels, witness traces | Exact answers in a specified instance |
| Learned state | Entity, relation, program and task features | Predictions about where to spend search |

Give each view a translation back to the declarations and assumptions it
uses. Store a bound variable's binder, not just its printed name. Keep a
path occurrence distinct from its composite and from a proof of equality.
Normalize bound names and harmless parenthesization, but retain provenance:
the two paths around a square can denote the same arrow and still supply
the very comparison the learner needs.

Use three statuses for a proposed equality: proved, refuted under the stated
assumptions, unresolved. A finite countermodel refutes a universal assertion
only if the model satisfies *all* its hypotheses. No countermodel up to a
size bound means just that. Equality in arbitrary finitely presented
categories need not be decidable. Start with explicit finite tables, free
acyclic categories, and selected presentations with checked normal forms.
For the rest, give proof and refutation attempts budgets and retain unknowns.

### 4.2 The discovery loop

```text
tasks and accessible theory
        | solve, retaining proof steps, frontiers and counterexamples
        v
typed relational store <------- finite models and distinguishing probes
        | encode and align
        v
ranked edits of a typed candidate program
        | elaborate; reject invalid scope, typing and assumption changes
        v
small-model tests ---> counterexample ---> revise or abandon
        | surviving conjectures
        v
proof search and independent kernel checking
        | verified contracts
        v
paired trials with and without the new interface
        | admit, shelve, or reject; train on the whole trajectory
        v
versioned library and a new round of problems
```

The controller enumerates legal actions; the network ranks them. When there
are too many to enumerate, select a type of edit first, then its operands,
checking each partial application. Keep a modest fair enumeration stream so
a confident policy cannot exclude an entire branch. Compare that stream
alone with the learned ranking. Cache by normalized syntax **and context**,
including assumptions and library version. Equal behavior on a few models
is useful for clustering candidates, not sound grounds for permanent merging.

### 4.3 What is an action?

Begin with a small typed construction language: introduce a parameter,
form a record or a finite family, substitute, name a composite, add a
well-typed equation, project, form a subtype, abstract a binder, or propose a
map between records. Derived operations can include reversing arrows,
forming a solution category, quotienting by a checked congruence and seeking
a representing object. Which operations are available depends on the exam.

For example, a defect pair suggests three branches: discard the input,
identify the outputs, or track the discrepancy as new data. A purely
scalar error permits gradient descent but discards the operands that make
the second and third branches easy to generate. Keep both.

Every submission should contain the candidate, its expansion, the exact
claim, the proof or unresolved obligations, a small positive instance,
a near miss, and how a downstream solver invokes it. A proved statement
about the wrong formalization is a real failure: use independent instance
generators, round-trip checks and, for significant claims, human scrutiny of
the contract. The proof kernel is not an oracle for intended meaning.

## 5. From a mathematical query to a neural layer

### 5.1 The key construction

Take a finite diagram pattern $J$, a specified boundary, and a finite
category $\mathcal C$. A legal assignment is a functor $D:J\to\mathcal C$,
or equivalently an assignment to generators satisfying the stated relations.
Let $E$ be the set of assignments, $B$ the set of boundary assignments,
and $p:E\to B$ the map that forgets the internal data. The **fiber**
$p^{-1}(b)=\{e\in E\mid p(e)=b\}$ lists all completions of boundary
$b\in B$; it does not require $p$ to be invertible. Let $\theta$ denote
trainable parameters and $\Phi_\theta(e)$ a feature vector computed from
assignment $e$. The output feature $Y(b)$ sums these vectors over the fiber:

$$
Y(b)=\sum_{e\in p^{-1}(b)}\Phi_\theta(e).
$$

For factorizations the boundary is an arrow $h$ and the internal data are
$f,g$ with $gf=h$. For a commuting square the internal data may be the
other three edges. For a cone the apex and its legs can be internal.
This is a relational join followed by a grouped reduction. It is also a
receptive field defined by a mathematical problem.

The critical distinction is whether $e$ denotes a labeled assignment, a
distinct solution, an isomorphism class, or a proof of a solution. A join
can duplicate rows; a logical existential ignores multiplicity; attention
changes when only some rows are duplicated. The intended units must be
declared **before** choosing a sparse representation.

### 5.2 A complete small instance

Use the category of the chain $0<1<2$: there is exactly one arrow from
each object to itself or a larger object, and none in the other direction.
Write $\mathrm{id}_i$ for the identity arrow at object $i$. Let $f:0\to1$,
$g:1\to2$, $h:0\to2$. All factorizations of $h$ are:

| Row | First | Second | Composite |
|---|---|---|---|
| 1 | $\mathrm{id}_0$ | $h$ | $h$ |
| 2 | $f$ | $g$ | $h$ |
| 3 | $h$ | $\mathrm{id}_2$ | $h$ |

There are six arrows and ten composable pairs in the entire category, versus
216 entries in a dense ternary composition table. With row values $2,8,5$,
the sum for $h$ is 15, the count is 3, and attention with equal logits gives
5. Restrict to proper factorizations (neither factor an identity) and only
8 remains. The arrow $f$ has
no proper factorization: its count is zero, but a normalized distribution
over its proper factorizations does not exist. Return an explicit absence
indicator and take a specified no-message branch, or use the full domain
including identities. Do not infer an empty-set policy from floating point.

For a chain with $n$ objects the row set is the weakly increasing triples,
of size $\binom{n+2}{3}$, the number of ways to choose three positions
from $n+2$ without repetition. Indeed, adding zero, one and two to the
successive entries turns a weakly increasing triple into a strictly
increasing one. A dense ternary table grows as order $n^6$.
Conversely a one-object group with $m$ arrows has $m^2$ composable pairs;
typing alone gives no reduction over the Cartesian product of two arrows.
Measure the actual join cardinalities, not just the number of sorts.

### 5.3 A baseline that does not require dependent TL

Enumerate legal rows outside TL. For row $r$, let $\ell(r)$ and $s(r)$ be
its first and second arrows, and $p(r)=s(r)\circ\ell(r)$ its composite.
Use three numeric incidence matrices: $L[r,f]$ is 1 if $f=\ell(r)$ and
0 otherwise, $R[r,g]$ similarly selects $g=s(r)$, and $P[r,h]$ selects
$h=p(r)$. Brackets here select tensor entries, not functor categories.
The input $H[f,a]$ stores channel $a$ of arrow $f$'s features. Learned
weights $W[a,b,d]$ combine channels $a,b$ of the two factors into output
channel $d$.

In the schematic TL below, juxtaposition multiplies entries and right-hand
indices absent from the left are summed over their domains. `First` and
`Second` gather the two input vectors, `Pair` combines them per row, and
`Message` sums those vectors per composite:

```text
First[r,a]  = L[r,f] H[f,a]
Second[r,b] = R[r,g] H[g,b]
Pair[r,d]   = First[r,a] Second[r,b] W[a,b,d]
Message[h,d] = P[r,h] Pair[r,d]
```

Writing subscripts for tensor entries and $M_{hd}$ for `Message[h,d]`,
we obtain the following operator. The outer sum ranges over rows with
composite $h$; the inner sum ranges over both input channels:

$$
M_{hd}=\sum_{r:p(r)=h}\sum_{a,b}
H_{\ell(r),a} H_{s(r),b} W_{abd}.
$$

The role-specific weights matter:
composition is ordered. The gradient of a sum back to the rows simply
gathers the output gradient along $p$. Gradients from all uses of a shared
arrow must add. Check both directions against tiny explicit loops.

The incidence form is a *dense reference*, not the proposed production
layout. Three integer columns and segment offsets suffice for a packed
implementation. For batches, include the instance ID in every joining key;
otherwise identically numbered arrows from separate categories interact.
Cache static geometry across layers. Recompute it when the candidate schema
or instance changes. The table itself is not a trainable parameter.

### 5.4 A concrete model and prediction task

Start with a typed incidence encoder. Give objects, arrows, paths, equations,
binders, and proof goals separate feature channels. Initialize from sorts
and structural roles, not row IDs, theorem names, or proof labels. Send
endpoint messages in both directions, then the factorization message above
and messages from composites back to factors. Update each state with a
shared residual map for its sort. Retain counts alongside means: a mean of
identical witnesses cannot distinguish uniqueness from multiplicity.

For attention, take $p$ to map each legal row $r$ to its query $q$.
For a nonempty fiber, let $s_\theta(q,r)$ be a learned scalar score and
$V_\theta(r)$ a learned value vector. Normalize the exponential ($\exp$)
of each score against all rows $u$ of the same query to get weight $w_r$.
The message $m_q$ is their weighted sum:

$$
w_r=\frac{\exp(s_\theta(q,r))}
{\sum_{p(u)=q}\exp(s_\theta(q,u))},
\qquad m_q=\sum_{p(r)=q}w_r V_\theta(r).
$$

Score one concrete decision: given a failed attempted proof, which
parallel pair of paths should be compared next? The candidate rows must be
computable *before* solving that equality. Feeding only commuting squares
when training a commutativity predictor would supply the answer. Use open
squares for prediction; verified squares are legitimate context for later
tasks. Compare against shortest-path-first and a frequency heuristic.

### 5.5 What message passing cannot see

The encoder of Section 5.4 keeps one state per entity. Maintain pair states
only for parallel paths or other relevant tuples. Ordinary node message
passing can miss global distinctions: with identical
initial features, a directed six-cycle and two directed triangles have the
same in/out degrees, node updates and sum readout. A query for a closed
three-step walk separates them. This is a graph diagnostic, not a claim
that any fixed tuple order distinguishes all categories.

Two results make this diagnostic systematic. First, the number of
homomorphisms from a pattern graph $P$ into a graph is one tensor
contraction: an index for each vertex of $P$, an adjacency factor for each
edge, and a sum over all indices.
[Dell, Grohe and Rattan (2018)](https://arxiv.org/abs/1802.08876) proved that
the colors computed by node message passing (the one-dimensional
Weisfeiler–Leman test) carry exactly the information in homomorphism counts
from trees, and that in their convention the $k$-dimensional test
corresponds to patterns of treewidth at most $k$. Treewidth measures how far
a graph is from a tree: a tree has treewidth 1 and a cycle 2. In the
example every oriented tree has exactly six homomorphisms into either
graph, because each vertex has one incoming and one outgoing edge; the
directed triangle has none into the six-cycle and six into the two
triangles. Second, the same width bounds the cost: a pattern of treewidth
$k$ can be counted in a graph with $n$ vertices in time of order $n^{k+1}$,
by contracting along a tree decomposition. Distinguishing power and
contraction cost are governed by one parameter, so a proposed probe can be
priced before it is tried.

### 5.6 Aligning two presentations

To align two presentations, let $M_{fu}$ now denote a soft match score
between arrow $f$ in the first presentation and $u$ in the second.
Superscripts label presentations: $C^1_{fgh}$ is 1 when $gf=h$ and 0
otherwise (including noncomposable pairs), and $C^2_{uvk}$ similarly
tests $vu=k$. A consistency feature $B_{hk}$ for matching composites
$h,k$ sums products of match scores over pairs of factorizations:

$$
B_{hk}=\sum_{f,g,u,v} C^1_{fgh}C^2_{uvk}M_{fu}M_{gv}.
$$

Normalize for opportunity counts and compare against typed random matches;
otherwise rich hom-sets dominate. A discrete decoder still has to choose
object and arrow maps, enforce endpoints, identities and composition, and
check the result. A functor can be many-to-one; forcing a permutation here
would exclude precisely the forgetful maps we want to find.

## 6. What to add to Tensor Logic

The following are proposed interfaces. They should earn their place by
removing a measured obstacle in the baseline, not by the elegance of their
categorical interpretation.

### 6.1 Finite dependent contexts, not unrestricted proof search in the compiler

An ordinary array has independent index sets $I,J$ and domain $I\times J$.
In a dependent index context $\Gamma$, the declaration $i:I$ means that
index $i$ ranges over $I$. The next index $j$ ranges over a set $J(i)$
chosen by $i$, and $k$ over a set $K(i,j)$ chosen by both. Here $|\Gamma|$
denotes the **set** of valid assignments, not its cardinality. The sums
below are **dependent sums**: they form tagged tuples rather than adding
numbers. Thus $|\Gamma|$ consists of all legal triples $(i,j,k)$:

$$
\Gamma=(i:I,\ j:J(i),\ k:K(i,j)),\qquad
|\Gamma|=\sum_{i:I}\sum_{j:J(i)}K(i,j).
$$

A feature tensor is a function $|\Gamma|\to V$ into a fixed feature space
$V$. The dependency is in the legal coordinates. In the proposed syntax
below, `Factor(C)` is the row type for a finite category `C`. `Obj` and
`Mor` list its objects and all its arrows; `Hom(C,A,B)` lists just the
arrows from `A` to `B`. The symbol `:=` defines a computed field.
`compose(g,f)` applies `f` then `g`; `composite` projects the resulting
field `h` from a row. `Fiber(composite,h)` lists rows with that composite.
An `axis` declaration binds an index (`r`, `h` or `u`) over the listed set.

```text
schema Factor(C : FiniteCategory):
    A, B, D : Obj(C)
    f : Hom(C,A,B)
    g : Hom(C,B,D)
    h := compose(g,f)

axis r : Factor(C)
axis h : Mor(C)
axis u : Fiber(composite,h)
```

A ragged length says how many arrows exist; a fiber also says **which**
arrows, how they project, and which substitutions type-check. Two hom-sets
of size three cannot be silently aligned. Preserve axis identity separately
from equal extent, compatible type, and shared action. Require explicit
transport along a supplied map.

Begin with finite sums, products, fibers of total tables, and decidable
constraints. Lower to rows with projection columns. Make the compiler check
scope, endpoints, bounds, totality, and duplicate policy. The schema is
static; extents and columns may arrive with an instance. A general theorem
about equality in a presented category is not an index solver. If a query
needs such a theorem, take evidence as input or return it to the laboratory.

### 6.2 Pull, collect, and quantify

For a map $p:E\to B$ of finite sets, let $x$ assign a number to each
$b\in B$ and $y$ a number to each $e\in E$. The pullback $p^*x$ copies a
value to each row above it; the additive pushforward $p_!y$ collects rows
at their destinations:

$$
(p^*x)(e)=x(p(e)),\qquad
(p_!y)(b)=\sum_{p(e)=b}y(e).
$$

For arrays of real numbers on a finite set, write $\langle u,v\rangle=\sum_i u_i v_i$
for the dot product over their common coordinates $i$. Expanding both sums proves
$\langle p_!y,x\rangle=\langle y,p^*x\rangle$. This explains the gather
and scatter adjoints in Section 5. For a family of sets indexed by $E$,
$\Sigma_p$ forms the tagged union over each fiber and $\Pi_p$ forms the
set of choices of one element per row in that fiber. In this setting
$p^*$ reindexes a family on $B$ by $p$, and
$\Sigma_p\dashv p^*\dashv\Pi_p$. For predicates, $\exists_p$ tests whether
some row in the fiber satisfies the predicate and $\forall_p$ whether all
do. On an empty fiber these give false and true respectively. With $p^*$
now reindexing predicates, $\exists_p\dashv p^*\dashv\forall_p$.
**These statements live in different
categories.** A neural softmax is not a universal quantifier.

Let $\mathcal B$ now be the category of index contexts and substitutions,
and $\mathbf{Cat}$ the category of small categories and functors.
One possible semantics uses an indexed category
$\mathcal E:\mathcal B^{\mathrm{op}}\to\mathbf{Cat}$. It assigns to each
context $\Gamma$ a category $\mathcal E(\Gamma)$ of representations and
to each substitution a reindexing functor in the reverse direction.
Its Grothendieck construction
puts the fibers in one category over $\mathcal B$. This suggests a concrete
compiler test: restrict the boundary of a query, form the corresponding
pullback of its rows, and sum. The result should equal summing first and
then restricting, because the matching fibers are in bijection. This
base-change law needs a genuine pullback, matching multiplicities and a
lawful reduction. It does not license dropping undefined computations or
changing an ordered floating-point sum.

### 6.3 Coupled symmetry

Let $A$ be a graph adjacency matrix and $P$ the permutation matrix of a
vertex relabeling. The superscript $\top$ denotes transpose. Both slots
transform by the same permutation: $A\mapsto PAP^\top$. In a category,
use $P,Q$ for the permutation matrices of object and arrow relabelings.
The source matrix $S$ has a 1 in each arrow's row at its source object's
column and zeros elsewhere. The relabelings act by $S\mapsto QSP^\top$ and
on all three slots of composition by the same $Q$. Independent relabeling
of the two factors of a composite is wrong. Distinguish the identity of a
bound index, the set it ranges over, and the identity of the action.
In the sketch, `Perm` is the group of permutations of the indicated set.
`@sigma` and `@tau` mark slots sharing the same object or arrow relabeling,
respectively. `Channel` indexes feature coordinates unaffected by either.

```text
action sigma : Perm(Obj)
action tau   : Perm(Mor)
source      : [Mor@tau, Obj@sigma]
composition : [Mor@tau, Mor@tau, Mor@tau]
parameters  : [Channel, Channel] invariant under (sigma,tau)
```

Arbitrary relabeling changes the structural tables too. An automorphism
fixes those tables. Confusing the two can make a test meaningless. For an
equivariant layer, row enumeration must transform by a row permutation, and
the row projections must commute with it. Then gathering, shared feature
maps, and symmetric aggregation commute with relabeling. This short proof
is preferable to hoping augmentation eventually teaches the rule.

For scalar features and the full permutation group on $n\ge2$ positions,
there are just two orbits of ordered pairs: diagonal and off-diagonal.
Let $X_i,Y_i$ be the input and output scalars at position $i$.
A linear map commuting with all these permutations has two shared
coefficients $\alpha,\beta$ and takes the form
$Y_i=\alpha X_i+\beta\sum_j X_j$. Tying weights by orbits generalizes to
finite permutation representations. It need not be cheap for high arity.
For linear maps from arrays with $k$ position indices to arrays with $l$,
over $n\ge k+l$ positions, the number of shared coefficients is the Bell
number $B(k+l)$, the number of partitions of $k+l$ items
([Maron et al., 2019](https://arxiv.org/abs/1812.09902)): 2 for $k=l=1$,
15 for $k=l=2$.
For other representations, prove that the nonlinearity as well as the
linear map respects the action. Coordinatewise ReLU commutes with
permutations but not with sign reversal.

There is a serious obstruction to a deterministic selector. If two valid
witnesses are swapped by an automorphism fixing the input, an equivariant
answer must be fixed by that swap. Neither witness is. Return the set, an
orbit, an equivariant distribution, or a universal object up to the relevant
isomorphism. A computational representative chosen afterward must not leak
its row number into the learned features. Score the contract, not agreement
with an arbitrary reference representative.

### 6.4 Controlled naturality

Symmetry concerns changes of context that can be undone. Naturality extends
the idea to changes that cannot. Let $D,D'$ be contexts, $u:D\to D'$ a
possibly noninvertible change of context, and $X,Y$ functors assigning input
and output spaces to contexts.
Their maps $X(u),Y(u)$ transport inputs and outputs along $u$.
For a network $F_D:X(D)\to Y(D)$ at each context, naturality asks whether

$$
Y(u)F_D=F_{D'}X(u).
$$

Do not impose this for all maps indiscriminately. For a finite set $I$,
write $\mathbb R$ for the real numbers and $\mathbb R^I$ for arrays $x$
of real numbers indexed by $I$, with entry $x_i$
at $i$. A family $F_I:\mathbb R^I\to\mathbb R^I$ commuting with pullback
along **every** finite-set map commutes with each point inclusion $1\to I$,
the function from a singleton $1$ selecting position $i$. Pullback reverses
direction: a map $u:I\to I'$ gives $u^*:\mathbb R^{I'}\to\mathbb R^I$ with
$(u^*x)_i=x_{u(i)}$, so the naturality square here reads
$u^*F_{I'}=F_Iu^*$. Identifying a
one-entry array with its scalar, the singleton network $F_1$ therefore gives
$F_I(x)_i=F_1(x_i)$: all contextual interaction disappears. Only the point
inclusions were used, so naturality along injections alone, that is, under
every restriction to a subset, already forces this. Conversely every such
pointwise family is natural along all maps. Bijections give permutation
equivariance and keep interaction; the choice of transformations is the
design decision. Use guaranteed
relabeling symmetry, selected additional verified transformations, and
separately labeled conjectures about new symmetries. Search for counterexamples
to proposed transformations before tying weights. Identity-only actions and
constant encoders get perfect consistency scores; require useful predictions
and a nontrivial action on held-out examples too.

Naturality is also a tool for proving what a network *cannot* do. Call a
map of directed graphs a covering if at each vertex it is bijective on
incoming edges and on outgoing edges. Node message passing with sum
aggregation along both edge directions commutes with pullback along
coverings: each vertex receives the features of its image
([Boldi and Vigna, 2002](<https://doi.org/10.1016/S0012-365X(00)00455-6>), on
graph fibrations). The directed six-cycle and two directed
triangles both cover a single directed triangle, so every vertex of both
graphs receives the same features and every sum readout agrees. This is the
diagnostic of Section 5.5 as a theorem. To show that an architecture cannot
separate two structures, look for a common structure onto which both map
along transformations the architecture is natural for. To separate them, add
a probe that is not natural along those maps, such as the count of closed
three-step walks.

### 6.5 Scalar algebras, recursion, and evidence

The same factorization query can ask different questions:

| Interpretation | Combine alternatives | Combine factors | Beware |
|---|---|---|---|
| Existence | OR | AND | Erases multiplicity |
| Counting | Addition | Multiplication | Counts assignments, not isomorphism classes |
| Cheapest derivation | Minimum | Addition | The score does not recover a witness |
| Log weights | Log-sum-exp | Addition | Duplicate derivations change mass |
| Provenance | Collect tagged alternatives | Compose compatible witnesses | Proof sets can grow exponentially |

Make the interpretation explicit. Supply a witness or backpointer when
needed. Do not silently reinterpret a numerical mask as a logical proof.
Require algebraic laws for rewrites that use them. Log-sum-exp in exact
mathematics and a particular floating-point implementation have different
reordering guarantees.

For closure, distinguish a bounded scan from a least or greatest fixed
point of a monotone map on a finite lattice. The deletion algorithm in
Section 3.3 admits a proven bound, so a scan or host worklist suffices.
A learned, nonmonotone update can oscillate. Let $F_\theta$ be a
differentiable update of state vector $z$ at fixed input $x$ with parameters
$\theta$. Computing an equilibrium $z=F_\theta(z,x)$ by iteration needs
convergence conditions. For ordinary implicit differentiation at that
equilibrium, require $I-\partial_zF_\theta$ to be nonsingular, where $I$
is the identity matrix and $\partial_zF_\theta$ is the Jacobian of the
update with respect to the state, evaluated at the equilibrium. Do not use
that derivative for a discrete change of equivalence classes.

Classify laws as **guaranteed by construction**, **proved under recorded
assumptions**, or **encouraged by training**. For example, let $\phi$ map
a set bijectively onto a vector space and let $\phi^{-1}$ be its inverse.
Transporting addition back to elements $x,y$ of the set gives the associative
binary operation
$m(x,y)=\phi^{-1}(\phi(x)+\phi(y))$ in exact arithmetic. A small associativity
loss on triples is evidence of neither bijectivity nor a universal law.
An optimizer may use the former proof within scope, never the latter score.

### 6.6 What stays outside the numerical core

Use a typed, staged language for constructing schemas and programs.
For input type $A$ and output type $B$, write $\operatorname{Code}(A\to B)$
for the type of syntax trees representing programs from $A$ to $B$.
An encoder can embed a quoted program, and a decoder can fill a hole
requiring such a tree. Only an elaborated program is executed.
Learning a new index type means proposing a finite query, allocating features
on its rows, and comparing the result with the same model without those
features. It does not mean differentiating through arbitrary type formation.

Keep proof search, congruence generation, canonical-form decisions,
universal-object search and historical novelty review outside TL. To test a
candidate terminal object $T$ in a finite category $\mathcal C$, sum over
all objects $X$ the squared deviation of the arrow count from one:
$\sum_X(|\operatorname{Hom}_{\mathcal C}(X,T)|-1)^2$. Zero is decisive for a complete
finite table with exact counts. Zero on sampled objects is a ranking feature.
Giving that diagnostic to a learner meant to invent terminality would also
invalidate the experiment.

## 7. Learning the invention process

### 7.1 Learn from contrasts and interventions

Generate episodes, not isolated theorem strings. Each episode contains a
task family, several solutions when available, failed frontier states, a
small mutation of a hypothesis, and a fresh transfer problem. Start with
finite posets, groups or monoids as one-object categories, finite graphs,
and finite-set actions of presented categories. Include genuinely parallel
arrows: in a poset every parallel pair is equal, so uniqueness and
commutativity are dangerously easy to fake.

Pretrain on missing endpoints, composites, violated relations, and matching
renamed presentations. Then train edit ranking from bounded exact searches
on small cases. Label an edit by what happens when the search budget is
spent on its descendants, not simply by whether it appears in one textbook
proof. Multiple edits can be good. A timeout is censored evidence, not a
negative example of a theorem. Retain incorrect *nearby* candidates: existence
without uniqueness, one-step coherence, an action on only one matrix axis.

For a search state $s$, let $G_s$ be the verified productive actions among
the explored legal actions. Write $\pi_\theta(a\mid s)$ for the probability
the policy with parameters $\theta$ assigns to legal action $a$ given $s$.
When $G_s$ is nonempty, define the edit loss $\mathcal L_{\mathrm{edit}}(s)$
as the negative natural logarithm ($-\log$) of the total probability
assigned to productive actions:

$$
\mathcal L_{\mathrm{edit}}(s)=
-\log\sum_{a\in G_s}\pi_\theta(a\mid s).
$$

Add a value head trained on measured future savings and a separate head
predicting where a counterexample can be found. Report calibration on
unseen families. Keep policy scores out of the proof checker. A practical
first learner is a small shared relational encoder with these heads, not a
foundation model trained on an untraceable mathematics corpus.

### 7.2 From solving tasks to improving the solver

Alternate a solving phase and a library phase. In the latter, align traces,
generalize common obligations, and search for definitions with useful
consequences. Generate new tasks from accepted abstractions, but mix them
with independently generated and older tasks to prevent a self-confirming
curriculum. Preserve a replay set of previously solved problems: a new
abstraction can slow search by increasing branching even if never applied.

Only after a learned ranker beats fair enumeration should long-horizon
reinforcement learning be considered. The outer state includes the versioned
library, open problems and experimental history. A useful delayed reward is
the improvement after a library intervention on fresh development tasks,
minus all search and verification costs. Run paired rollouts from the same
snapshot and random seeds. Reserve the final test families for one-time
assessment, not reward. When the library changes, old value labels may
become stale; condition them on the version or remeasure them.

### 7.3 Learn operators on inventions

Given several pairs of before/after programs, infer a typed transformation
that explains them. Dualizing a category reverses its arrows; dualizing a
functor preserves its direction between opposite categories; dualizing a
natural transformation reverses its direction. A single “swap all arrows”
text rewrite will fail. Check the inferred operation on a different sort of
example, then test its composition with itself up to the specified equality.

Let $T,U$ be program transformations with $U$ applicable after $T$.
Write $z_T,z_U,z_{U\circ T}$ for learned vector encodings of the two
transformations and their composite. For retrieval, train a predictor
$m_\theta$ to approximate the composite encoding from the other two:
$z_{U\circ T}\approx m_\theta(z_U,z_T)$, where $\approx$ means closeness
in the chosen vector metric, not equality of programs. Composability is
decided by the typed interfaces, and correctness by decoding and checking.
A learned reusable strategy should outperform memorized edits on tasks
whose concrete operations were absent from training. For example, learn
“define by uniqueness” on products and free objects, then test its use in
extending an assignment along a functor. If the test library already
contains the extension theorem, the test measures retrieval.

## 8. How to tell whether it worked

### 8.1 Guard against rediscovery by leakage

Publish an exposure ledger: primitive grammar, training declarations and
their dependency closure, generators, model initialization, accessible
tactics, and all scoring features. Removing the name *limit* while retaining
a generic theorem about terminal cones does not withhold limits. Likewise,
handing a model the type of all naturality repairs leaks much of Section 3.
Keep rich reference answers in a separate evaluator. Audit indirect leakage
through instance synthesis, simplification, file paths and example ordering.
Train the controlled model from scratch. AM is the cautionary precedent.
[Lenat (1983)](<https://doi.org/10.1016/S0004-3702(83)80005-8>) and
[Lenat and Brown (1984)](<https://doi.org/10.1016/0004-3702(84)90016-X>)
attribute much of its success to the close fit between its Lisp
representation and elementary mathematics: syntactic mutations of Lisp code
tended to land on meaningful concepts. Lenat also notes that AM's
rediscovery of arithmetic carries little weight, because AM already
possessed bags (multisets), the natural representation for the arguments of
arithmetic functions. The primitive grammar belongs in the exposure ledger
for that reason. A pretrained assistant can help interpret outputs later,
but that is a different experimental condition.

Split by construction family, presentation and size. Random relabelings of
the same instance belong in the same split. Freeze a candidate before
generating secret evaluation instances. For rediscovery, accept an alternative
interface if it has checked translations both ways preserving the relevant
operations, not merely a similar embedding or a familiar name.

### 8.2 Controls and falsifiers

| Claim | Closest serious control | Evidence against the claim |
|---|---|---|
| Learned guidance helps | Same grammar, enumerator and checker, hand-ranked search | Gains vanish after including feature and join costs |
| A new concept helps | Proof macros, cached lemmas, and a size-matched unrelated definition | Only the training proofs get shorter |
| The interface matters | Expand it away while retaining its derived results where possible | A single lemma accounts for all transfer |
| Structural bias helps | Dense incidence baseline and generic graph encoder with equal information | Gains come from answer-bearing tables |
| Symmetry helps | Relabeling augmentation without tied parameters | Benefit disappears off the training sizes |
| A strategy was learned | Library of concrete edits with the same search budget | No transfer across constructions |
| The proposed language feature helps | Host-generated rows and ordinary TL | No semantic, maintenance or measured execution advantage |

Use paired outcomes per task, aggregate by family, and report variation
across seeds and families, including failures, timeouts, and peak memory.
Give both equal wall-time and equal symbolic-expansion comparisons. A
definition supplied by a human is a useful reference, not an upper bound.
For a valuable candidate, rerun with frozen weights to isolate immediate
library value and with retraining to estimate the longer-term effect.

### 8.3 Novelty is a separate inquiry

Distinguish new to a run, absent from the supplied theory, absent from an
audited corpus, and plausibly new to mathematics. Normalize notation, look
for duals and alternative universal characterizations, search library
statements and literature, and invite experts to identify known equivalents.
A short equivalence to a known concept can itself be valuable, but it changes
the claim. The examples above are calibrations, not claims of historical
priority. There is no general decision procedure for conceptual novelty.

## 9. A phased research program

The order below deliberately postpones language development. Each phase
produces something usable even if the next hypothesis fails. These are
research milestones, not a multi-slice implementation plan.

### Phase 0. Build an exam the machine can fail

Construct the three small worlds in Sections 2, 3 and 5: graph probes,
finite actions with naturality defects, and factorization tables. Add the
calibration cases of Sections 1.1 and 3.4: pigeonhole formulas with
extension variables, and the one-object idempotent category with its
completion. Implement
independent direct enumerators. For tiny actions, enumerate all subfunctors
and congruences to check maximality and the adjunction. Record every
generator and assumption available to each experiment.

**Advance when** the exam rejects the one-step repair, the product with an
extra bit, counts-only graph reconstruction, and a selector scored by
arbitrary row number. Relabeling must leave the intended scores unchanged.
If an oracle and a solver share the same query generator, replace one with
a different construction before proceeding.

### Phase 1. Establish the cheapest useful neural experiment

Use ordinary TL on externally constructed rows. Rank the next path comparison
or separating probe. Compare with enumeration, greedy separation per unit
cost, and a generic graph encoder. Check gradients, empty domains, duplicate
rows, and independent relabelings of separate batch members. Profile time
in enumeration, compilation, tensor execution and checking.

A well-calibrated variant is probe invention. Give the learner pairs of
graphs that node message passing confuses and let it propose pattern graphs.
Score each proposal by the newly separated pairs per unit of contraction
cost, order $n^{k+1}$ for treewidth $k$. Exact homomorphism counting checks
every claim, the theory of Section 5.5 says which pairs any pattern of a
given width can separate, and the invented object is itself an ordinary TL
contraction.

**Advance when** a controlled learned policy improves held-out search at
matched cost, or when a specific measured representation bottleneck blocks
the test. If the exact algorithm dominates, use it. Move learning up to
choosing the family of experiments, not approximating a solved subroutine.

### Phase 2. Discover a repair without naming the target

Provide generator actions, arbitrary component maps, and a request to
retain as many usable inputs as possible while preserving transport.
Allow predicates and bounded iteration, but supply no maximal-subfunctor
template. Hold out branching generators, multiple objects, and relations.
Then allow output identifications and compare independent repairs.

**Advance when** the system synthesizes a reusable rule, produces
counterexample traces, and establishes its contract beyond tested sizes.
If it finds only an algorithm, report that result separately. Introduce a
generic proof skeleton in a second, explicitly assisted condition to
locate the difficulty in invention versus proof search.

### Phase 3. Test concept invention and justify language extensions

Run the withheld-limit and comma-category experiments, and the completion
experiment of Section 3.4, separately. Train on
some known abstractions, hold out their target and equivalent interfaces,
and test reconstruction and downstream use. Add finite fibers and segmented
reductions only if row materialization dominates or repeated encoding
errors justify static checks. Add coupled action checking when it removes
measured relabeling failures or replaces repetitive proof obligations.

**Advance when** an invented interface improves fresh families beyond macro
compression and its semantic contract checks. Each new TL operation must
agree with the dense reference on values, applicable gradients, multiplicity
and definedness. If diagrams explode, bound query width, plan joins, and
sample only for ranking; never use sampling to certify uniqueness.

### Phase 4. Learn a strategy and transfer it

Train over successful *and failed* discoveries. Hold out an entire use of
an invention strategy: transport by uniqueness, repair by closure, or adding
a witness to expose a common pattern. Test on extensions, free constructions,
or a second domain such as typed data transformations. Allocate a fixed
budget to proposed new relation types and compare with an equally large
fixed relational model.

**Advance when** the inferred operator produces checked new instances on
different underlying structures and beats replaying memorized edits.
Otherwise keep a human-designed repertoire and characterize its limits.

### Phase 5. Open-ended research with external review

Remove target names. Start with one frontier, such as interacting repairs
with costs, or minimal probe families stable under a chosen class of context
changes. Require an independently meaningful consequence: a faster checked
construction, a sharp obstruction, a theorem with a separating example, or
an unexpected equivalence. Submit the strongest cases, including failures
and nearest known results, for literature and expert review.

**Success is not a count of definitions.** One independently useful,
well-understood result would be stronger evidence than a library of
thousands of formally valid specializations.

## 10. Research connections and open questions

### 10.1 How this builds on the Tensor Logic notes

The prior notes have different purposes. The structural proposals suggest
what the language might express; the operational semantics constrains what
implementations may do; the executable examples show what has actually been
exercised. The [repository support matrix](../README.md#what-is-supported-and-how-it-is-checked)
is the starting point for backend claims. In particular, Python/PyTorch
and Lean/JAX results are not a general cross-backend agreement theorem.

| Existing line of inquiry | Consequence for this proposal |
|---|---|
| [Tensor Logic integration](tensorLogicNCDIntegration.md), [index arithmetic](index_arithmetic.md), and [weaves](weaves.md) | Start with explicit incidence contractions. An arbitrary table lookup is not necessarily an affine reindexing; do not silently enlarge the meaning of existing wiring. |
| [Generalized tensors](generalized_tensors.md), especially §§2, 4, 8, 10 | Use shapes and positions for legal rows, then require separate capabilities for enumeration, contraction and actions. A representation alone does not justify a fold. |
| [Naperian typing](NaperianTyping.md), especially §§2 and 5 | Separate symbolic position types and maps from finite representatives supplied for execution. Test the base-change law in §6.2 before proposing unrestricted dependent computation. |
| [Graded colored PROPs](graded_prop.md), §§3–7, and [GNNs](gnn.md) | Treat graph structure as wiring and learned feature transformations as reusable operations. Share parameters across instances; do not allocate weights per object ID. |
| [Equivariance unification](equivariance_unification.md), especially §5 | For action-based symmetries compare base grading, representation-valued features and symmetry algebras. Extra relations and actions on broadcasting need their own hypotheses; a learned quotient is not automatically covered. |
| [Future ideas](future_ideas.md), Appendix B on neuro-relational programs | Read a diagram contraction as a sum over homomorphisms. The candidate bridge is a fragment correspondence with explicit witness multiplicity, not a blanket equivalence of languages. |
| [Iteration](iteration.md) and [Scan and Route](scan_route.md) | A fixed deletion bound, a static row table and value-dependent routing are three different problems. A host worklist may be preferable to all three for exact closure. |
| [Categorical TL semantics](semantics/categorical_tensor_logic_semantics.md), §§1–5, and [component interfaces](semantics/categorical_tensor_logic_component_interfaces.md) | Keep index geometry, partial computation, tagged contributions, logical readiness and execution refinement separate. A candidate component needs an actual contract match, not just matching tensor sizes. |
| [Core elaboration and fibers](semantics/tensor_logic_semantics_part_ii.md), [definedness](semantics/tensor_logic_semantics_part_iii.md), [boundary policies](semantics/tensor_logic_boundary_policies.md), and [kernel obligations](semantics/tensor_logic_semantics_part_v.md) | Check legal valuations, empty fibers, collision policy and strict complete-array evaluation when replacing dense computation by joins. |
| [JAX scan and model evidence](semantics/jax_scan_record.md), §§22 and 44 | Dense directed messages and ragged sequence fixtures offer reference cases. Neither supplies dependent categorical domains or a general symmetry checker. |

**A concrete semantic trap.** Suppose an expression first constructs the
array $(1/1,1/0)$ and then selects coordinate zero. Under strict complete-array
semantics the expression is undefined. A sparse kernel that computes only
the selected coordinate returns 1. By contrast, a source whose binder ranges
only over the first coordinate never requests the division by zero.
Consequently, “enumerate only legal diagrams” is a sound starting *source
design*; it is not an unconditional optimization of a masked dense program.
Similarly, two separately tagged occurrences contributing 3 to the same
additive destination give 6, even if the underlying mathematical diagrams
are isomorphic. Quotienting is a change of specification unless justified.

### 10.2 Related ideas and the remaining gap

* [DreamCoder](https://arxiv.org/abs/2006.08381) (Ellis et al., 2021)
  motivates alternating
  program search with library and policy learning. The proposed extra test
  is whether a learned interface supports transport, recognition and new
  questions, not just shorter programs.
* [Peano](https://arxiv.org/abs/2211.15864) (Poesia and Goodman, 2023) is a
  point of comparison for
  learning formal reasoning from scratch in a constrained environment.
  Here the intervention under study is a change to the available concepts.
* [Neural Algorithmic Reasoning](https://arxiv.org/abs/2105.02761)
  (Veličković and Blundell, 2021) motivates
  testing procedural transfer across sizes; here the procedure can also
  change the vocabulary of the next problem.
* [How Powerful are Graph Neural Networks?](https://arxiv.org/abs/1810.00826)
  (Xu et al., 2019)
  motivates explicit indistinguishability tests before adding depth.
* [The Information Bottleneck Method](https://arxiv.org/abs/physics/0004057)
  (Tishby, Pereira and Bialek, 1999) gives a statistical view of relevance.
  Exact congruence and naturality add obligations that a distributional
  criterion alone cannot enforce.
* AM and Eurisko ([Lenat, 1983](<https://doi.org/10.1016/S0004-3702(83)80005-8>);
  [Lenat and Brown, 1984](<https://doi.org/10.1016/0004-3702(84)90016-X>))
  and HR ([Colton, 2002](https://doi.org/10.1007/978-1-4471-0147-5)) are
  the classic automated theory-formation systems, with interestingness
  heuristics for concepts. Here interestingness is replaced by measured
  transfer and a checked contract, and the representation itself is audited
  as a source of leakage.
* Babble ([Cao et al., 2023](https://arxiv.org/abs/2212.04596)) and Stitch
  ([Bowers et al., 2023](https://arxiv.org/abs/2211.16605)) learn libraries
  by anti-unification and
  compression. The proposed extra test is recognition and transport of the
  learned interface, not only compression.
* The L\* algorithm of [Angluin (1987)](<https://doi.org/10.1016/0890-5401(87)90052-6>)
  gives query bounds for learning finite automata from
  counterexamples, an exact baseline for experiment selection in
  Section 2.2.
* The homomorphism-count theorem of
  [Lovász (1967)](https://doi.org/10.1007/BF02280291) and the
  characterization of Weisfeiler–Leman by
  [Dell, Grohe and Rattan (2018)](https://arxiv.org/abs/1802.08876)
  tie probe families to expressivity, giving the probe-invention experiment
  exact answers.

The most consequential open question is whether the right unit of learning
is an embedding, a proof tactic, a diagram schema, or an operation that
constructs schemas. These alternatives can be compared on the same
four-state example. A classifier predicts which states survive. A tactic
proves a given survivor set is stable. A schema defines the survivor set
for every action. An invention operator notices a different failing law and
constructs the corresponding repair problem. Each success demands a
different test.

The first convincing result would be modest: a machine encounters a failed
comparison, invents a type of witnesses or a stable restriction, explains
why it works, and uses it to solve a second family of problems more cheaply
than its previous language allowed. If that works, the next experiment is
to give the machine its own Tensor Logic programs as the mathematical domain.
Can it discover, for example, when two apparently different aggregation
procedures are instances of the same transport law, and produce the counterexample
that explains why the law stops at a particular boundary?
