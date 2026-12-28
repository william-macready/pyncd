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
2. [A theory relative to observations and transformations](#2-a-theory-relative-to-observations-and-transformations)
3. [Three routes to an abstraction](#3-three-routes-to-an-abstraction)
4. [A mathematical laboratory](#4-a-mathematical-laboratory)
5. [From a mathematical query to a neural layer](#5-from-a-mathematical-query-to-a-neural-layer)
6. [What to add to Tensor Logic](#6-what-to-add-to-tensor-logic)
7. [Learning the invention process](#7-learning-the-invention-process)
8. [How to tell whether it worked](#8-how-to-tell-whether-it-worked)
9. [A phased research program](#9-a-phased-research-program)
10. [Research connections and open questions](#10-research-connections-and-open-questions)

---

## 1. What would count as invention?

Imagine two machines given the same fifty proofs about products. One learns
to predict the next proof step. The other notices that a recurring obligation
is to produce an arrow, check its composites with two projections, and prove
uniqueness. It makes the *obligation* an object of study. It defines maps
between proposed solutions. Now it can ask whether the solutions form a
category, whether a terminal solution exists, and which operations preserve
it. Some of these questions were never among the fifty problems.

Both machines may shorten the original proofs. The difference emerges when
we give them an unfamiliar diagram, remove a hypothesis, or ask them to
compare two ways of solving a problem. That observation suggests a useful
unit of discovery: **a reusable interface with a mathematical contract and
evidence of transfer**.

### 1.1 What changes in a theory?

Write a working theory as $\mathcal T=(\Sigma,\mathcal A,\mathcal D,\mathcal P)$:
primitive sorts and operations, axioms, definitions, and checked results.
Separately record a solver, its tactics, training history, computation
budget, and accessible library. A theorem can be implicit in the axioms
and still be effectively inaccessible to this solver.

A candidate extension should provide as much of the following as it can:

| Part | Example for a product |
|---|---|
| Parameters and assumptions | A category, two objects, and a product witness when needed |
| New data and laws | An apex, projections, and unique pairing |
| Introduction and elimination | Pair two maps; compose with either projection |
| Recognition | Establish the contract for an independently constructed object |
| Transport | Derive the induced map between products from maps of factors |
| Separating example | A cone with both projections but nonunique pairing |
| Cost and use record | What had to be proved, what ran faster, what new tasks succeeded |

Start with definitions that expand into the base theory and results checked
there. Introducing a type of candidate products is harmless even when it is
empty. Introducing a *chosen product for every pair* adds an assumption
unless existence and the required choice have been supplied. The system must
not buy apparent generality by quietly changing the class of models.

A conservative extension proves no new old-language statements in principle.
Its value is that it changes what a bounded reasoner can *find*, and what a
person can readily *state*. This is why neither logical consequence alone nor
the length of a definition is an adequate theory of invention.

### 1.2 Prospective value

For a fixed evaluation protocol, let $c_B(q,L)$ be the cost of a checked
solution using library $L$ under budget $B$. Record failures separately and
give them a preregistered penalty in any scalar score. For a horizon of $n$
future tasks, one possible net value is

$$
V_n(A;L,Q)=
\sum_{i=1}^{n}\mathbb E_{q_i\sim Q}
\left[c_B(q_i,L)-c_B(q_i,L+A)\right]-K(A).
$$

$K$ includes candidate search, failed candidates, formalization, index
construction, training, and library maintenance, converted to the same
units if combined. If those conversions are contentious, report the separate
quantities. Track proof size, runtime, memory, family coverage, and success
rate even when optimizing one score. The cost of *finding* the abstraction
and the cost of *using* a supplied abstraction answer different questions.

**A small accounting example.** A library costs 600 search units to discover
and check. On 30 old-style tasks it saves 25 units each. On 20 unfamiliar
ones its extra branching costs 10 each. Net value is $750-200-600=-50$.
On a second independent batch with the same mix, cumulative value becomes
$500$. Neither “the proofs got shorter” nor “the first batch lost money”
settles whether to keep it. The expected lifetime and task distribution matter.

There is also complementarity. A type of cones can add overhead until a
generic terminal-object solver becomes available. Evaluate small bundles
as well as individual definitions, compare each with the bundle missing one
member, and keep a bounded experimental shelf for unprofitable prerequisites.
Do not grant speculative future usefulness unlimited credit.

### 1.3 The problem with a fixed exam

A fixed task distribution cannot value the invention of a new question.
But allowing the inventor to set its own exam rewards definitions for which
it can generate unlimited trivial corollaries. Use two channels:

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

Let $X$ be a collection of structures. Suppose we care about observations
$q_i:X\to Y_i$. A representation $a:X\to Z$ is sufficient for them if
there are decoders with $q_i=\bar q_i\circ a$. In the finite set case the
coarsest sufficient partition is easy to derive:

$$
x\sim_Q y\quad\Longleftrightarrow\quad
\forall i,\ q_i(x)=q_i(y).
$$

Every sufficient representation identifies only pairs in this relation.
Conversely the observations descend to the quotient. This gives a reference
answer on small examples, not a need for a neural model. The learning problem
starts when we must **infer a compact rule for this partition, predict which
future observations matter, or compute it without enumerating the world**.

For random inputs and task answers $Y$, an information bottleneck suggests
minimizing $I(X;a(X))$ subject to retaining information about $Y$. The
distribution matters: losing one exceptional counterexample might cost
almost nothing in expectation and invalidate a theorem. Use this criterion
to propose representations, never to certify sufficiency.

### 2.2 An observation can be sufficient now and useless after one step

Take a deterministic operation $t$ with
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

Successive refinements give partitions

$$
\{abd,c\}\ \longrightarrow\ \{ad,b,c\}\
\longrightarrow\ \{a,b,c,d\},
$$

where a string denotes one block. Add a second white fixed point $e$ and
it will remain identified with $d$ forever. A good abstraction does not
necessarily compress every instance.

For a family of total unary operations, let $M$ be the monoid of finite
sequences they generate, including the empty sequence. Define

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

### 2.3 The categorical version

Let observations be functors $Q_i:\mathcal C\to\mathcal D_i$. Seek
$A:\mathcal C\to\mathcal B$ and natural isomorphisms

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
$J:\mathcal P\to\mathcal C$. Its nerve is

$$
N_J:\mathcal C\to[\mathcal P^{\mathrm{op}},\mathbf{Set}],
\qquad N_J(X)(P)=\operatorname{Hom}_{\mathcal C}(JP,X).
$$

Precomposition relates the different observations. These maps can be more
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
representation needs the *restriction maps*. A useful search procedure is
to retain a pair of structures the current probes confuse, find a cheap
separating probe or missing map, and repeat. On small finite lists this is
a weighted covering problem; use an exact solver to judge how much the
learned policy leaves on the table. Full faithfulness on the intended class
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

## 3. Three routes to an abstraction

### 3.1 Align proofs, not names: from pairing to limits

Take three interfaces, stripped of their customary names. For each test
object $X$, a map from $X$ into an unknown solution represents:

| Instance | Data supplied at $X$ | Compatibility |
|---|---|---|
| Product | $a:X\to A,\ b:X\to B$ | None |
| Equalizer of $u,v:A\to B$ | $a:X\to A$ | $ua=va$ |
| Pullback of $u:A\to D,\ v:B\to D$ | $a:X\to A,\ b:X\to B$ | $ua=vb$ |

Matching the displayed formulas literally hides the common pattern. Expand
the equalizer by naming the common composite $b:X\to B$. Expand the
pullback by naming $d:X\to D$. Every constraint now has the form
$D(e)a_i=a_j$. This **introduction of a redundant witness** makes structural
anti-unification possible. It is a useful counterexample to a policy that
allows only moves that decrease description length immediately.

Vary the shape $J$ and diagram $D:J\to\mathcal C$. Define

$$
K_D(X)=
\left\{(a_j:X\to Dj)_{j\in J}\ \middle|\
D(e)a_i=a_j\text{ for every } e:i\to j\right\}.
$$

Precomposition makes $K_D$ a presheaf. A proposed solution $L$ with legs
$p_j$ induces $h\mapsto(p_jh)_j$. If this map is a bijection for every
$X$, its naturality follows from associativity. Thus

$$
\operatorname{Hom}_{\mathcal C}(-,L)\cong K_D
=\operatorname{Nat}(\Delta(-),D),
$$

with the last equality read pointwise. Alternatively, make the pairs
$(X,a)$ objects and a map $h:(X,a)\to(Y,b)$ an arrow satisfying $b_jh=a_j$.
A terminal object is exactly a universal solution. The machine can verify
the equivalence in both directions by unpacking uniqueness.

**A discriminating test.** In sets, replace the proposed product $A\times B$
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

For $F:\mathcal A\to\mathcal C$ and $G:\mathcal B\to\mathcal C$, suppose
proofs keep manipulating triples $(a,b,f:Fa\to Gb)$. A macro names the
triple. A stronger move asks which edits of its data preserve its meaning.
Given $u:a\to a'$ and $v:b\to b'$, enumerate short parallel paths from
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

Now specialize one side to a fixed object $c$. An initial object of
$(c\downarrow G)$ consists of $Lc$ and $\eta_c:c\to GLc$ through which
every $c\to Gb$ factors uniquely via $G$. If such choices are supplied for
each $c$, a map $s:c\to c'$ forces $Ls$ by

$$
G(Ls)\eta_c=\eta_{c'}s.
$$

Uniqueness proves the identity and composition laws. The same factorization
gives a natural bijection $\mathcal B(Lc,b)\cong\mathcal C(c,Gb)$.
This is a route from local solutions to an adjunction. Recording the
repeated proof move “define the action by uniqueness, then prove its laws by
uniqueness” is a candidate *invention strategy* transferable to limits,
free objects and extensions. A nearest counterexample is a collection of
objectwise bijections with no compatibility data: naturality cannot simply
be inferred from equal cardinalities.

### 3.3 Repair failure: from a non-natural family to an adjunction

Let $\mathcal C$ be small, $F,G:\mathcal C\to\mathbf{Set}$, and let
$\alpha_c:F(c)\to G(c)$ be arbitrary functions. For $f:c\to d$ and
$x\in F(c)$, the defect is a **pair**, not a scalar loss:

$$
\delta_f(x)=\big(G(f)\alpha_c(x),\ \alpha_d(F(f)x)\big).
$$

The pair remembers which outputs would have to be identified. One repair
retains the largest part of the source on which every pair agrees:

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

Thus $F(h)x\in E(d)$. Every subfunctor supporting naturality lies inside
$E$ by its definition. This proves both closure and maximality.

**Why a one-step test fails.** Use the free category on one object and one
endomorphism. Its arrows are all powers, not just the generator. Let $F$
act by the four-state transition in Section 2.2, $G$ act by the identity on
the two colors, and $\alpha$ be the coloring. The generator test accepts
$a,c,d$; $a$ fails at the second power. Only $c,d$ remain. This is a finite
computation even though the category has infinitely many arrows.

For finitely many generators acting on finite sets, start with all elements
and iterate, over generators out of $c$,

$$
S_{t+1}(c)=
\{x\in S_t(c)\mid
\forall g:c\to d,\ \delta_g(x)\text{ agrees and }F(g)x\in S_t(d)\}.
$$

Each strict round deletes an element, so there are at most
$\sum_c |F(c)|$ strict rounds. At stability the survivors are closed under
generators; induction extends naturality to paths. The input actions must
respect the presentation's relations. A worklist of predecessors avoids
rescanning unaffected states. Store the failed generator and predecessor
chain: it produces a concrete counterexample path for every deletion.

**The complementary repair.** Instead of deleting inputs, identify outputs.
Let $\operatorname{Con}(G)$ be the pointwise equivalence relations preserved
by the maps of $G$, ordered by inclusion. For a subfunctor $S$ of $F$, let
$D(S)$ be the least such relation containing all $\delta_f(x)$ for $x\in S(c)$.
It exists by intersection, since the indiscrete family is admissible.
For $R\in\operatorname{Con}(G)$, apply the preceding restriction construction
to $F\to G/R$ componentwise; call the result $K(R)$. Then

$$
\boxed{D(S)\subseteq R\quad\Longleftrightarrow\quad S\subseteq K(R).}
$$

Both sides say that all defects on $S$ are identified by $R$. Thus
$D\dashv K$, with closure $KD$ on subfunctors and interior $DK$ on
congruences. In the four-state example, keeping the whole source forces the
two colors to merge. Keeping both colors distinguishable forces the deletion
of $a,b$. The adjunction organizes *all* allowed compromises, not just the
two extreme repairs.

**Why this is an interesting machine experiment.** The partition in Section
2.2 asks which inputs have the same future. The restriction here asks which
inputs have a constant future color. A solver that returns the right answer
to the first question has not solved the second. Can it reuse the idea of
closure under transport without confusing what is being closed?

**A possible research direction, not a novelty claim.** Give different
costs to losing inputs and merging outputs. Search over compatible repairs
for several interacting equations. With monotone costs, any feasible
$(S,R)$ can be replaced by $(KD(S),D(S))$: this keeps at least as much
source and merges no more target, since $DKD=D$. Hence a finite optimizer
need only consider closed pairs. This is a checkable algorithmic consequence
of recognizing the adjunction. It does **not** imply a small search space:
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
Let $E$ be the assignments and $p:E\to B$ restriction to the boundary.
Given a learned feature $\Phi_\theta$ of an assignment, compute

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

Use the thin category $0<1<2$ with identities. Write $f:0\to1$,
$g:1\to2$, $h:0\to2$. All factorizations of $h$ are:

| Row | First | Second | Composite |
|---|---|---|---|
| 1 | $\mathrm{id}_0$ | $h$ | $h$ |
| 2 | $f$ | $g$ | $h$ |
| 3 | $h$ | $\mathrm{id}_2$ | $h$ |

There are six arrows and ten composable pairs in the entire category, versus
216 entries in a dense ternary composition table. With row values $2,8,5$,
the sum for $h$ is 15, the count is 3, and attention with equal logits gives
5. Restrict to proper factorizations and only 8 remains. The arrow $f$ has
no proper factorization: its count is zero, but a normalized distribution
over its proper factorizations does not exist. Return an explicit absence
indicator and take a specified no-message branch, or use the full domain
including identities. Do not infer an empty-set policy from floating point.

For a chain with $n$ objects the row set is the weakly increasing triples,
of size $\binom{n+2}{3}$. A dense ternary table grows as order $n^6$.
Conversely a one-object group with $m$ arrows has $m^2$ composable pairs;
typing alone gives no reduction over the Cartesian product of two arrows.
Measure the actual join cardinalities, not just the number of sorts.

### 5.3 A baseline that does not require dependent TL

Enumerate legal rows outside TL. Let $L[r,f],R[r,g],P[r,h]$ be numeric
one-hot incidence matrices for first, second, composite. Supply features
$H[f,a]$ and learned weights $W[a,b,d]$. In schematic TL notation,
indices absent from the left are contracted:

```text
First[r,a]  = L[r,f] H[f,a]
Second[r,b] = R[r,g] H[g,b]
Pair[r,d]   = First[r,a] Second[r,b] W[a,b,d]
Message[h,d] = P[r,h] Pair[r,d]
```

The resulting operator is

$$
M_{hd}=\sum_{r:p(r)=h}\sum_{a,b}
H_{\ell(r),a} H_{s(r),b} W_{abd},
$$

where $\ell,s$ select first and second. The role-specific weights matter:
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

For a query $q$ and legal rows $r$ above it, let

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

Maintain pair states only for parallel paths or other relevant tuples.
Ordinary node message passing can miss global distinctions: with identical
initial features, a directed six-cycle and two directed triangles have the
same in/out degrees, node updates and sum readout. A query for a closed
three-step walk separates them. This is a graph diagnostic, not a claim
that any fixed tuple order distinguishes all categories.

To align two presentations, start from a soft arrow correspondence $M$.
If $C^1,C^2$ are composition incidence tensors, a consistency feature is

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

An ordinary array has domain $I\times J$. More generally let

$$
\Gamma=(i:I,\ j:J(i),\ k:K(i,j)),\qquad
|\Gamma|=\sum_{i:I}\sum_{j:J(i)}K(i,j).
$$

A feature tensor is a function $|\Gamma|\to V$. Its codomain can initially
stay a fixed feature space. The dependency is in the legal coordinates:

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

For $p:E\to B$, the common operations are

$$
(p^*x)(e)=x(p(e)),\qquad
(p_!y)(b)=\sum_{p(e)=b}y(e).
$$

Over finite reals, expanding both sums proves
$\langle p_!y,x\rangle=\langle y,p^*x\rangle$. This explains the gather
and scatter adjoints in Section 5. In families of sets the corresponding
adjunctions are $\Sigma_p\dashv p^*\dashv\Pi_p$; in predicates they are
$\exists_p\dashv p^*\dashv\forall_p$. **These statements live in different
categories.** A neural softmax is not a universal quantifier.

One possible semantics uses an indexed category
$\mathcal E:\mathcal B^{\mathrm{op}}\to\mathbf{Cat}$ of representations
over contexts, with reindexing as substitution. Its Grothendieck construction
puts the fibers in one category over $\mathcal B$. This suggests a concrete
compiler test: restrict the boundary of a query, form the corresponding
pullback of its rows, and sum. The result should equal summing first and
then restricting, because the matching fibers are in bijection. This
base-change law needs a genuine pullback, matching multiplicities and a
lawful reduction. It does not license dropping undefined computations or
changing an ordered floating-point sum.

### 6.3 Coupled symmetry and controlled naturality

In a graph adjacency matrix both slots transform by the same vertex
permutation: $A\mapsto PAP^\top$. In a category, object and arrow
relabelings $P,Q$ act on the source matrix by $S\mapsto QSP^\top$ and
on all three slots of composition by the same $Q$. Independent relabeling
of the two factors of a composite is wrong. Distinguish the identity of a
bound index, the set it ranges over, and the identity of the action.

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
Consequently a commuting linear map has the form
$Y_i=\alpha X_i+\beta\sum_j X_j$. Tying weights by orbits generalizes to
finite permutation representations. It need not be cheap for high arity.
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

For noninvertible context changes $u:D\to D'$, ask when

$$
Y(u)F_D=F_{D'}X(u).
$$

Do not impose this for all maps indiscriminately. A family
$F_I:\mathbb R^I\to\mathbb R^I$ commuting with pullback along **every**
finite-set map commutes with each point inclusion $1\to I$. Hence
$F_I(x)_i=F_1(x_i)$: all contextual interaction disappears. Use guaranteed
relabeling symmetry, selected additional verified transformations, and
separately labeled conjectures about new symmetries. Search for counterexamples
to proposed transformations before tying weights. Identity-only actions and
constant encoders get perfect consistency scores; require useful predictions
and a nontrivial action on held-out examples too.

### 6.4 Scalar algebras, recursion, and evidence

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
A learned, nonmonotone update can oscillate. A differentiable equilibrium
$z=F_\theta(z,x)$ needs its own convergence conditions and a nonsingular
$I-\partial_zF_\theta$ for ordinary implicit differentiation. Do not use
that derivative for a discrete change of equivalence classes.

Classify laws as **guaranteed by construction**, **proved under recorded
assumptions**, or **encouraged by training**. For example, transporting
addition through a bijection $\phi$ gives an associative operation
$m(x,y)=\phi^{-1}(\phi(x)+\phi(y))$ in exact arithmetic. A small associativity
loss on triples is evidence of neither bijectivity nor a universal law.
An optimizer may use the former proof within scope, never the latter score.

### 6.5 What stays outside the numerical core

Use a typed, staged language for constructing schemas and programs.
An encoder can embed a quoted program, and a decoder can fill a hole of type
$\operatorname{Code}(A\to B)$. Only an elaborated program is executed.
Learning a new index type means proposing a finite query, allocating features
on its rows, and comparing the result with the same model without those
features. It does not mean differentiating through arbitrary type formation.

Keep proof search, congruence generation, canonical-form decisions,
universal-object search and historical novelty review outside TL. A finite
terminal-object diagnostic, for instance, is
$\sum_X(|\operatorname{Hom}(X,T)|-1)^2$. Zero is decisive for a complete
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
the explored legal actions. A simple imitation objective on states with
nonempty $G_s$ is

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

One may encode an operation by a latent vector $z_T$ and learn
$z_{U\circ T}\approx m_\theta(z_U,z_T)$ for retrieval. Composability is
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
Train the controlled model from scratch. A pretrained assistant can help
interpret outputs later, but that is a different experimental condition.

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
finite actions with naturality defects, and factorization tables. Implement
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

Run the withheld-limit and comma-category experiments separately. Train on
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

* [DreamCoder](https://arxiv.org/abs/2006.08381) motivates alternating
  program search with library and policy learning. The proposed extra test
  is whether a learned interface supports transport, recognition and new
  questions, not just shorter programs.
* [Peano](https://github.com/gpoesia/peano) is a point of comparison for
  learning formal reasoning from scratch in a constrained environment.
  Here the intervention under study is a change to the available concepts.
* [Neural Algorithmic Reasoning](https://arxiv.org/abs/2105.02761) motivates
  testing procedural transfer across sizes; here the procedure can also
  change the vocabulary of the next problem.
* [How Powerful are Graph Neural Networks?](https://arxiv.org/abs/1810.00826)
  motivates explicit indistinguishability tests before adding depth.
* [The Information Bottleneck Method](https://arxiv.org/abs/physics/0004057)
  gives a statistical view of relevance. Exact congruence and naturality add
  obligations that a distributional criterion alone cannot enforce.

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
