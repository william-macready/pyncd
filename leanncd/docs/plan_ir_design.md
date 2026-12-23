# Plan IR design

**Status:** Design draft. The retyping proposal refines D4 of the
[architecture assessment](lean_architecture_assessment.md) and was revised against the
[post-refactor reassessment](lean_architecture_reassessment.md) on 2026-12-20.
[R1](#routing-and-br-options) is implemented; [L0–L4](#proposed-design) remain proposals.
The broader goals below are design direction, not commitments to an implementation or schedule.

## Table of contents

- [Introduction and goals](#introduction-and-goals)
  - [Near-term goals](#near-term-goals) · [Longer-term goals](#longer-term-goals)
- [How the goals shape the design](#how-the-goals-shape-the-design)
  - [Near-term design priorities](#near-term-design-priorities) · [Longer-term design checks](#longer-term-design-checks)
- [Worked examples for tensor networks](#worked-examples-for-tensor-networks)
  - [Typed matrix composition](#typed-matrix-composition) · [Its design implications](#design-implications-for-typed-composition)
  - [Shared indices and coupling tensors](#shared-indices-and-coupling-tensors) · [Their design implications](#design-implications-for-shared-indices)
  - [Factorization and approximate contraction](#factorization-and-approximate-contraction) · [Its design implications](#design-implications-for-approximate-contraction)
  - [Charge-preserving block-sparse contraction](#charge-preserving-block-sparse-contraction) · [Its design implications](#design-implications-for-sector-dependent-contraction)
  - [Contraction with coupled sectors](#contraction-with-coupled-sectors) · [Its design implications](#design-implications-for-sector-fusion)
  - [Non-Abelian recoupling](#non-abelian-recoupling) · [Its design implications](#design-implications-for-recoupling)
  - [Naperian index domains for symmetry](#naperian-index-domains-for-symmetry)
- [Worked example: ragged batched attention](#worked-example-ragged-batched-attention) · [Its design implications](#design-implications-for-ragged-attention)
- [Worked example: graph message passing](#worked-example-graph-message-passing) · [Its design implications](#design-implications-for-graph-message-passing)
- [Worked example: sparse mixture-of-experts](#worked-example-sparse-mixture-of-experts) · [Its design implications](#design-implications-for-mixture-of-experts)
- [Worked example: input-dependent token pruning](#worked-example-input-dependent-token-pruning) · [Its design implications](#design-implications-for-token-pruning)
- [Worked example: sparse voxel skip connection](#worked-example-sparse-voxel-skip-connection) · [Its design implications](#design-implications-for-sparse-voxel-fusion)
- [Current architecture](#current-architecture)
  - [Source boundary](#source-boundary-and-specialization) · [Checked interface](#raw-graph-checked-evidence-and-external-interface) · [Backend execution](#lowering-execution-and-observation)
- [Problems to solve](#problems-to-solve)
- [Proposed design](#proposed-design)
  - [L0: Raw vocabulary](#l0-separate-raw-vocabulary-from-interpretation) · [L1: Shared validation](#l1-share-local-step-validation) · [L2: Located errors](#l2-separate-error-causes-from-locations)
  - [L3: Shared diagram type](#l3-consider-a-shared-diagram-type) · [L3b: Ordered interface](#l3b-derive-an-ordered-checked-interface) · [L4: Semantics and categorical foundation](#l4-semantics-and-categorical-foundation)
- [Evidence from probes](#evidence-from-probes)
  - [P1: Plan shapes](#p1-compare-the-plan-shapes) · [P2: Wiring guarantees](#p2-compare-wiring-guarantees) · [P3: Shape projection](#p3-test-the-shape-projection)
- [Routing and `Br` options](#routing-and-br-options)
- [Decisions and scope](#decisions-and-scope)
- [Staging and gates](#staging-and-gates)
- [Reassessment notes](#reassessment-notes)

## Introduction and goals

The goal is one Plan IR that can serve execution, rendering, and mathematical reasoning without
requiring each consumer to reconstruct the computation from source. The redesign starts with the
checked, specialized graph we already have. It should make the graph's contracts explicit without
turning today's Dense storage format or the current JAX subset into permanent limits on the IR.

### Near-term goals

0. **Improve type safety and flexibility.** Separate raw syntax from execution, make the checked
   interface explicit, and share validation where the invariants really agree. The
   [proposed design](#proposed-design) starts with changes that preserve existing behavior.
1. **Render from the same IR for Lean and JAX.** Use the same checked computation and interface as
   the source for target-specific rendering, rather than deriving the computation twice. The
   [current backend boundary](#lowering-execution-and-observation) is a starting point: Lean Dense
   interprets the plan today, while the JAX emitter renders a supported fragment. Interpretation is
   not itself a Lean renderer.
2. **Define denotational and operational semantics.** Specify what a plan denotes and, separately,
   how it executes: in what order it evaluates operations and reductions, how it advances scans,
   and what happens on failure. State when an implementation agrees with a model and what that
   agreement observes. The [semantic foundation](#l4-semantics-and-categorical-foundation) sketches
   this distinction; it does not yet define both semantics in full.

### Longer-term goals

3. **Derive categorical descriptions and proofs from the executable IR.** Start with ordered
   interfaces and typed wiring, and retain operation payload wherever a claim depends on values.
   The [categorical foundation](#l4-semantics-and-categorical-foundation) is independent of whether
   the existing [`Br` representation](#routing-and-br-options) is retained.
4. **Support tensor-network algorithms, including complex-valued tensors.** A wider scalar
   vocabulary is only part of this goal. Investigate whether signatures should distinguish
   covariant from contravariant indices, what pairings admit contraction, and how tensor adjoints
   and factorizations enter the IR. [TensorKit.jl](https://quantumkithub.github.io/TensorKit.jl/latest/)
   is a design reference, not a proposed dependency.
5. **Explore Naperian tensor structure and richer index domains.** Investigate what Naperian
   representations can express and what separate structure is needed for ragged tensors and
   symmetries. The current concrete shape vector is the baseline, not a decision about the final
   representation.

## How the goals shape the design

The [retyping proposal](#proposed-design) improves the existing evaluator without changing its
behavior. The broader goals add a design criterion: preserve the meaning of the computation and
its checked interface, but distinguish those contracts from restrictions of today's specialization
and backends. Concrete rectangular shapes, one real carrier per graph, and one destination per
local step are current restrictions, not commitments for every future plan.

### Near-term design priorities

- **Treat the ordered checked interface as shared infrastructure.** [L0](#l0-separate-raw-vocabulary-from-interpretation),
  [L1](#l1-share-local-step-validation), and [L2](#l2-separate-error-causes-from-locations) make the
  existing syntax, checks, and diagnostics easier to evolve. Consider bringing
  [L3b](#l3b-derive-an-ordered-checked-interface) forward: rendering and semantic definitions need
  the same ordered inputs, public outputs, and signatures as categorical proofs. Derive this view
  from the existing checked plan and bindings without changing publication rules. It need not wait
  for the [optional shared diagram type](#l3-consider-a-shared-diagram-type).
- **Test the shared boundary with a small example.** Use one checked contraction with a public
  output to drive Lean and JAX rendering and to exercise both semantic definitions. Each backend
  should state its supported fragment and reject unsupported operations rather than silently
  substituting a different computation. A shared IR does not require a shared executable format.
- **Specify what agreement means.** The denotational semantics says what the plan computes in a
  stated mathematical model; the operational semantics says how it evaluates, including fold
  order, scan state, and failures. State which observations a backend must preserve. For example,
  exact contraction identities do not imply that a JAX contraction preserves the Dense worker's
  floating-point fold order, and equal successful outputs do not imply equal error behavior.
  The [semantic foundation](#l4-semantics-and-categorical-foundation) gives the starting distinctions.

### Longer-term design checks

- **Categorical reasoning:** derive ordered wiring from the checked graph, make copying and
  discarding explicit in the interpretation, and retain operation payload for value-level claims.
  The [existing `Br` projection](#routing-and-br-options) is useful for structural comparisons but
  should not be required for semantics or proofs about values.
- **Complex tensor networks:** use a complex contraction with an adjoint to test whether signatures
  and operations express conjugation, duality, and admissible pairings. A complex dtype alone does
  not express those rules. Use a [multi-output factorization](#factorization-and-approximate-contraction)
  to test whether local steps and their
  checked ports can describe several results, and specify agreement by the factorization contract
  where the factors themselves are not unique.
- **Richer index domains:** use a [sector-dependent contraction](#charge-preserving-block-sparse-contraction),
  [ragged batched attention](#worked-example-ragged-batched-attention), and
  [graph message passing](#worked-example-graph-message-passing) to test which wiring and kernel
  rules really require rectangular extents and affine coordinates. Keep logical index
  structure separate from physical layout. A fixed representable domain is a starting point;
  ragged fibers may need dependent index domains, and symmetry may need separate sector and
  compatibility information.

These examples are design checks, not a reason to add a general signature or operation abstraction
before it has a concrete use. The priorities above are recommendations; they do not replace the
[recorded decisions](#recorded-decisions).

<a id="worked-example-adjoints-contraction-and-shared-indices"></a>
<a id="worked-examples-adjoints-contraction-and-shared-indices"></a>

## Worked examples for tensor networks

These examples cover typed composition, shared-coordinate computation, deliberate approximation,
sector-dependent index domains, and changes of fusion basis. Each gives a Tensor Logic example
and draws out what it requires of the IR.

### Typed matrix composition

#### Example: Compose with an adjoint

Let $A : V \to W$ and $B : U \to W$ be linear maps between complex inner-product spaces with
orthonormal bases. Propose an explicit tensor operation `adj(A)` for $A^\dagger : W \to V$.
Using that operator directly in the Tensor Logic assignment, the contraction
$A^\dagger B : U \to V$ would read:

```text
Y[v, u] := adj(A)[v, w] · B[w, u]
```

| Index | Indexes basis vectors of | Role |
|---|---|---|
| `w` | $W$ | Output of $B$ and input of $A^\dagger$; summed over. |
| `v` | $V$ | Output of $A^\dagger$ and of $Y$; retained. |
| `u` | $U$ | Input of $B$ and of $Y$; retained. |

In these coordinates, `adj(A)[v, w]` is the complex conjugate of `A[w, v]`. The adjoint notation is
illustrative, not supported DSL syntax; the current evaluator does not support complex values.

If $B$ instead lands in a distinct space $W'$ of the same dimension, the coordinate expression still has matching extents,
but it no longer describes the stated composition. Typed composition should reject it unless an
explicit map $W' \to W$ is supplied. This gives a positive example and an otherwise identical
negative example for the checker.

<a id="design-implications"></a>

#### Design implications for typed composition

1. **Distinguish graph ports from tensor legs.** A graph port is one input or output position
   on a plan or operation's interface. It carries a whole tensor, has a tensor signature, and
   refers to the slot holding that tensor. For example, if `A` is supplied to the plan, one
   graph input port carries the entire matrix `A`. That matrix has two tensor legs: the
   codomain leg `w` in $W$ and the domain leg `v` in $V$. Neither leg is a separate graph port.
   The [ordered checked interface](#l3b-derive-an-ordered-checked-interface) describes ports;
   the signature at each port can describe its tensor's ordered legs.
2. **Check typed pairings before lowering.** For matrix composition, check the space and the
   input/output roles of the connected legs, not just their lengths. A repeated index tells
   the compiler where to connect; it does not establish that the connection is legal.
3. **Represent adjoint as an explicit IR operation.** For a typed map $A : V \to W$ with the
   applicable inner products, `adj` produces a map $W \to V$. In orthonormal coordinates, it
   conjugates and transposes the matrix. A backend can fuse it into the contraction, but neither
   a permutation nor a repeated index implies conjugation.
4. **Preserve the pairing, not the source spelling.** The checked plan needs enough information
   to interpret the operation unambiguously. It can still use positional indexing, and a backend
   need not carry the source index names or the checking metadata at runtime.

### Shared indices and coupling tensors

#### Example: Share a coordinate or specify a coupling

The typed matrix-composition rule must not replace the existing rule for shared coordinates.
Using the same three factors, keeping `a` on the left selects a common coordinate, while leaving
it off the left sums over that coordinate:

```text
T[a, i, j, k] := A[a, i] · B[a, j] · C[a, k]
S[i, j, k]    := A[a, i] · B[a, j] · C[a, k]
```

The summed form appears in [CP tensor decomposition](https://doi.org/10.1137/07070111X),
where `a` picks a rank-one component. It also arises when eliminating a discrete variable shared
by three factors in a partition function. In a tensor network with pairwise edges, a
[COPY tensor](https://arxiv.org/abs/1012.0531) can enforce equality of the three coordinates; an
implementation need not materialize that tensor. If the three legs instead denote outputs in an
abstract vector space, their space and extents alone do not supply this three-way form: the COPY
tensor in this example is tied to the chosen coordinate basis.

A symmetry coupling is different. For example, a
[Wigner $3j$ symbol](https://dlmf.nist.gov/34.2) supplies coefficients for combining three
angular-momentum legs. Write the coupling explicitly:

```text
Z[i, j, k] := G[a, b, c] · A[a, i] · B[b, j] · C[c, k]
```

Here `a`, `b`, and `c` can have different extents. `G` determines which triples contribute and
with what coefficients; it does not impose equality of indices.

#### Design implications for shared indices

1. **Represent a shared coordinate once.** The three reads of `a` in `S` use the same iteration
   coordinate, and the term sums over it once. The existing positional term representation can
   express this without adding a three-way wire.
2. **Distinguish sharing from reduction.** `T` retains `a`; `S` reduces it. The checked term
   should record output and reduction positions explicitly, not infer them from how many times a
   label appears.
3. **Keep coordinate copying distinct from typed pairing.** A tensor-network interpretation can
   use a COPY tensor for the chosen coordinate basis, but this is not a canonical pairing on an
   arbitrary vector space. A backend need not allocate the COPY tensor to execute the term.
4. **Represent general coupling as tensor payload.** In `Z`, each of `a`, `b`, and `c` connects
   a leg of one factor to a leg of `G`. The coupling rule is the value of `G`, not a special
   rule for repeated labels or equal extents.

### Factorization and approximate contraction

#### Example: Contract two sites, then truncate the bond

Contract two neighboring tensors over their shared bond `b`. The resulting tensor `Theta` has
external legs `(l, s, t, r)` and no `b` leg:

```text
Theta[l, s, t, r] := A[l, s, b] · B[b, t, r]
```

Group `(l, s)` as matrix rows and `(t, r)` as columns, then take a truncated SVD keeping the
largest `k` singular values, with `k` no larger than either grouped dimension. A split returns
two tensors connected by a new bond `q` of extent `k`. For this example, put the retained
singular values into `R`. The following split notation is illustrative, not existing DSL syntax:

```text
(L, R) := splitSVD(Theta; left = (l, s), right = (t, r), rank = k)
```

The factors represent an approximation to `Theta` through this Tensor Logic contraction:

```text
ThetaApprox[l, s, t, r] := L[l, s, q] · R[q, t, r]
```

This last line defines what the factors represent, not a requirement to allocate `ThetaApprox`.
An algorithm can pass `L` and `R` to later network operations without reconstructing the tensor.

#### Design implications for approximate contraction

1. **Distinguish factored representation from materialization.** A logical tensor may be
   represented by a network with internal bonds and ordered external legs. Producing the factors
   and requesting a dense reconstruction should be distinguishable. Naming the intermediate
   `Theta` in the example does not itself settle whether a backend needs to materialize it.
2. **Make the split and its outputs explicit.** The operation specifies the ordered leg groups,
   the retained bond extent, and the ordered result ports and their signatures. This tests the
   [checked interface](#l3b-derive-an-ordered-checked-interface) at the local-operation level:
   one operation returns two whole tensors. Fixed extent keeps both signatures static; a
   tolerance-selected rank may depend on the input values and is a separate design problem.
3. **Make truncation explicit rather than hiding it in a contraction schedule.** Changing the
   schedule of a mathematically exact contraction can change cost and machine rounding.
   Truncating changes the mathematical result itself, and moving the truncation to a different
   intermediate can change the algorithm. Renegotiating the schedule must respect that boundary.
4. **Compare reconstructions and error guarantees, not factor entries.** Phases and choices of
   basis in degenerate singular subspaces can make valid factors differ. Even the reconstruction
   need not be unique if the cutoff splits a degenerate subspace. For a mathematically exact
   truncated SVD, the squared local Frobenius reconstruction error is the sum of the squares of
   the discarded singular values. A machine implementation needs a stated numerical tolerance,
   and a local reconstruction error is not automatically an error bound for the whole network.

### Charge-preserving block-sparse contraction

#### Example: Compose within each charge sector

Suppose the input, intermediate, and output spaces decompose into charge sectors indexed by `q`.
The maps preserve charge: in sector $q$, $B_q : U_q \to W_q$ and $A_q : W_q \to V_q$.
Blocks between different sectors are zero. A proposed Tensor Logic spelling would declare the
graded spaces and maps, but leave the contraction in the existing assignment notation:

```text
graded space U : U1 { 0 => 1, 1 => 2 }
graded space W : U1 { 0 => 2, 1 => 3 }
graded space V : U1 { 0 => 2, 1 => 1 }

tensor map B : U -> W
tensor map A : W -> V
tensor map Y : U -> V

Y[v, u] := A[v, w] · B[w, u]
```

In these illustrative declarations, `0 => 2` gives charge 0 dimension 2, and a `tensor map`
between graded spaces preserves total charge. Indexed reads list codomain legs before domain
legs. There is only one leg on each side of each map, so preserving total charge means using
the same `q` on both sides; the [next example](#contraction-with-coupled-sectors) defines how
`U1` combines charges when there are two legs. Writing out the block structure gives:

```text
Y[q, v, u] := A[q, v, w] · B[q, w, u]
```

| Index | Domain | Role |
|---|---|---|
| `q` | Allowed charge sectors | Retained; selects the block. |
| `v` | Basis of $V_q$ | Retained; selects the output coordinate within the block. |
| `u` | Basis of $U_q$ | Retained; selects the input coordinate within the block. |
| `w` | Basis of $W_q$ | Summed over within the selected block. |

For example, if $\dim W_0 = 2$ and $\dim W_1 = 3$, the first block contracts over two coordinates
and the second over three. There is no single rectangular extent for `w` that describes both.
The assignment is illustrative: the current DSL does not express these sector-dependent domains.

#### Design implications for sector-dependent contraction

1. **Separate sector rules from index extents.** Charge preservation says which blocks can exist;
   the dimension of each sector says which coordinates exist inside a block. Neither fact follows
   from a rectangular shape or from a flat total dimension.
2. **Make dependent iteration explicit.** For each retained `q`, iterate the output over the
   bases of $V_q$ and $U_q$, and reduce over the basis of $W_q$. A coordinate outside a sector's
   extent is not part of that reduction; it is not an implicit padded read.
3. **Check compatibility sector by sector.** The output leg of $B$ and input leg of $A$ must
   match as sector-indexed spaces, not just have the same total dimension. For example, sector
   dimensions `(2, 3)` and `(3, 2)` have the same total but do not match sector by sector.
4. **Keep logical block structure separate from storage.** An off-diagonal block is zero by
   symmetry; allocating zeros for it or padding a small block is a representation choice. A
   backend can contract just the allowed blocks or use a dense representation, subject to the
   same [semantic contract](#l4-semantics-and-categorical-foundation).

### Contraction with coupled sectors

#### Example: Sum over ways to make the same total charge

Now let $B : D \to X \otimes Y$ and $A : X \otimes Y \to Z$. The maps still preserve total
charge, but several pairs of sectors on $X$ and $Y$ can combine to make a single total charge.
In [TensorKit's notation](https://quantumkithub.github.io/TensorKit.jl/latest/man/contractions/),
the spaces of the `TensorMap` objects carry that structure. The semicolon separates the new
result's codomain and domain legs:

```julia
@tensor C[(z,); (d,)] := A[z, x, y] * B[x, y, d]
```

An analogous Tensor Logic example would define the `U1` charge rule once and name that symmetry
in the graded declarations. This is proposed syntax:

```text
symmetry U1
  charges : Int
  combine(r, s) := r + s

graded space X : U1 { 0 => 2, 1 => 3 }
graded space Y : U1 { 0 => 1, 1 => 2 }
graded space D : U1 { 1 => 2 }
graded space Z : U1 { 1 => 1 }

tensor map B : D -> X ⊗ Y
tensor map A : X ⊗ Y -> Z
tensor map C : D -> Z

C[z, d] := A[z, x, y] · B[x, y, d]
```

Here `x` and `y` connect whole graded legs. The symmetry declaration gives the product sector
the charge `combine(r, s)`, and charge preservation in `A` and `B` requires it to match the
external charge `q`. Thus the checked reduction has an explicit sector restriction,
`r + s = q`. Writing out that restriction alongside the block-level assignment:

```text
C[q, z, d] := A[q, z, r, x, s, y] · B[r, x, s, y, q, d]
  admissible sectors: r + s = q
```

The second line describes the derived iteration domain; it is not proposed assignment syntax.
For each admissible pair, `x` ranges over the basis of $X_r$ and `y` over the basis of $Y_s$.
The only external charge here is 1: the `(0, 1)` pair contributes $2 \times 2$ coordinates, and
`(1, 0)` contributes $3 \times 1$. The bare block-level assignment in today's Tensor Logic
would instead sum over the rectangular product of `r, x, s, y`.

#### Design implications for sector fusion

1. **Keep the fusion rule with the symmetry.** `U1` supplies charge addition; the tensor map
   declares charge preservation. The user should not have to repeat `r + s = q` at each
   contraction.
2. **Distinguish wiring from the iteration domain.** The assignment identifies which legs
   connect. The checked plan needs to record or derive the admissible sector tuples and the
   coordinate ranges within each tuple, not just which indices to reduce.
3. **Distinguish domain restriction from a mask.** A mask on padded rectangular arrays can
   multiply forbidden terms by zero, but it does not change the domain or guarantee that those
   terms are not evaluated. A lowering can enumerate only the admissible blocks when that
   preserves the specified semantics.
4. **Do not assume all fusion is charge addition.** With other symmetries, a pair of sectors
   can fuse to multiple total sectors, or reach one total sector through several independent
   channels. A rule like `multiplicity(r, s; q)` could count the channels for a triple: zero
   forbids it, one allows one channel, and higher counts allow several. The count alone does
   not choose a fusion basis or specify coefficients for changing that basis.
   [TensorKit's fusion trees](https://quantumkithub.github.io/TensorKit.jl/latest/man/fusiontrees/)
   account for that structure; this example does not require the IR to choose a representation
   for it yet.

### Non-Abelian recoupling

#### Example: Change the coupling basis of three spins

Take three spin-$\tfrac12$ legs and fix their total spin at $\tfrac12$. Coupling the first two
legs first gives a basis labeled by their intermediate spin `f`, which can be 0 or 1. Coupling
the last two first gives another basis labeled by their intermediate spin `e`, also 0 or 1.
The external legs and total spin are unchanged, but `f = 0` and `e = 0` describe different
couplings. These are two bases of the same two-dimensional space of fusion channels, not a
reordering of two coordinate labels.

With the external legs and total spin fixed, let `X` be the coefficient vector in the first
basis and let `F` be the $2 \times 2$ recoupling matrix that converts it to the second. The
coordinate computation uses ordinary Tensor Logic assignment notation:

```text
Y[e] := F[e, f] · X[f]
```

In the full tensor, the unchanged legs are spectators to this basis change. The displayed
assignment can apply a supplied matrix; today's DSL does not identify fusion bases or derive
`F`. TensorKit describes such basis changes using
[fusion trees](https://quantumkithub.github.io/TensorKit.jl/latest/man/fusiontrees/).

#### Design implications for recoupling

1. **Distinguish a logical space from its coordinate basis.** The two channel axes describe
   the same coupled space but use different coordinates. Equal dimensions, sector labels,
   and channel counts are not enough to justify directly matching those coordinates.
2. **Make basis conversions explicit in the checked computation.** If the source and consumer
   use different coupling bases, the plan must record the conversion or reject the connection.
   Whether the user writes the conversion or the checker inserts it under a declared rule is
   a separate surface-language decision.
3. **Carry coefficients, not just admissibility.** Knowing that both channels are allowed does
   not determine `F`. Recoupling mixes coordinates; it is not a mask, reshape, or permutation.
   The plan needs the coefficient tensor or enough symmetry and basis information to derive it.
4. **Separate mathematical equivalence from numerical execution.** Recoupling preserves the
   abstract tensor while changing its coordinate values. The
   [semantic contract](#l4-semantics-and-categorical-foundation) should compare the two after
   conversion to a common basis, not require matching coefficient arrays or bit-identical
   results for different machine execution paths.

### Naperian index domains for symmetry

The [generalized tensor proposal](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos)
uses `shape` and `pos` to describe which coordinates exist. For fixed sector dimensions and a
chosen basis, a tensor's stored coefficients are Naperian: they can be represented as a
function from a fixed type of legal coordinates to scalars. As in
[ragged attention](#worked-example-ragged-batched-attention), those coordinates need not form
a rectangular product. Unlike in ragged attention, symmetry also determines how sectors
combine and how their coordinates transform.

In the [charge-preserving example](#charge-preserving-block-sparse-contraction), `W.pos(q)` can
return the basis positions of $W_q$. The same `q` selects the block on both sides of the
contraction, and `w` ranges only over `W.pos(q)`. In the
[coupled-sector example](#contraction-with-coupled-sectors), each total charge `q` instead has a
fiber containing every admissible pair of sectors and their coordinates. Schematic notation:

```text
container ProductSector[X, Y] where
  shape := TotalCharge
  pos(q) := { (r, x, s, y) |
    r in sectors(X), s in sectors(Y),
    x in X.pos(r), y in Y.pos(s),
    U1.combine(r, s) = q }
```

`TotalCharge` is the domain of total charges under consideration. `U1` supplies
`combine(r, s) := r + s`; `pos(q)` uses that rule rather than defining it. In the example at
charge 1, the fiber contains four coordinates from `(0, 1)` and three from `(1, 0)`.
The checked reduction can traverse that seven-position fiber without constructing a
rectangular domain or masking forbidden combinations.

For [non-Abelian recoupling](#non-abelian-recoupling), `pos(q)` can also enumerate intermediate
sectors and multiplicity channels **in a chosen fusion basis**. It cannot determine the
conversion to another basis: both spin bases in the example have two positions, but connecting
them requires the coefficients of `F`. Keep the logical leg and basis information in the
checked interface; use Naperian domains to describe available coordinates and explicit
conversions to describe how those coordinates change. Neither a flat position count nor the
choice of dense or block-sparse storage supplies that information.

### What the examples leave open

Retain both coordinate summation and typed composition. Where a
[mathematical interpretation](#l4-semantics-and-categorical-foundation) needs a multi-leg form,
make that form explicit rather than infer it from equal extents or names. The examples do not
decide whether signatures should ultimately use domain/codomain roles, explicit duals, or a richer
description of tensor legs. The fixed-rank split leaves tolerance-driven ranks and
symmetry-aware truncation open. The graded examples leave the surface syntax and the
representation of general fusion channels and basis conversions open.

## Worked example: ragged batched attention

### Example: Attend within each sequence

Take a batch of sequences whose lengths are `[2, 4, 0]`, known at plan preparation as shape
metadata `lengths`. Use the same sequence positions for queries and keys.

The [generalized tensor proposal](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos)
uses `shape` and `pos` to describe a container's legal positions. The following proposed
declarations extend that notation with a binder `b : Batch`, so that a later axis `Tok(b)` can
refer to the current batch entry. `nScore` and `nValue` are fixed feature extents:

```text
container Batch = List[3]
container ScoreFeature = List[nScore]
container ValueFeature = List[nValue]

container Tok where
  shape := Batch
  pos(b) := { t | 0 <= t < lengths[b] }

tensor Q(b : Batch, Tok(b), ScoreFeature)
tensor K(b : Batch, Tok(b), ScoreFeature)
tensor V(b : Batch, Tok(b), ValueFeature)
tensor P(b : Batch, Tok(b), Tok(b))
tensor Y(b : Batch, Tok(b), ValueFeature)
```

In `P`, the two `Tok(b)` axes are independent choices from the same sequence: `q` and `k`
both depend on `b`, but need not equal each other. The assignments use existing Tensor Logic
notation; it is the declarations that supply the dependent domains:

```text
P[b, q, k.] := softmax(Q[b, q, d] · K[b, k, d])
Y[b, q, v]  := P[b, q, k] · V[b, k, v]
```

For each batch entry `b`, the first assignment contracts the feature index `d` and normalizes
each existing query row over the keys of that sequence (`k.` marks the softmax axis). The second
assignment sums over those same keys. Both `q` and `k` range from zero up to, but not including,
the length of sequence `b`; `d` and `v` have fixed feature extents. The attention blocks have
shapes $2 \times 2$, $4 \times 4$, and $0 \times 0$. The empty sequence has **no query rows**,
so no softmax is evaluated for it.

For fixed lengths $L$, `P` is Naperian in the sense that it is representable as a function
from one fixed coordinate type to scalars:

$$
I_L = \{(b,q,k) \mid 0 \le b < 3,\; 0 \le q < L(b),\; 0 \le k < L(b)\}.
$$

This type has 20 positions, with no padding. Flattening it to a 20-element index preserves
lookup but hides the key positions belonging to each query. The checked plan needs the
dependent structure to interpret `k.` as normalization over the keys for the current `(b, q)`.
If lengths vary at runtime, each choice of lengths determines its own coordinate type; there
is no one fixed coordinate type for the entire family.

### Design implications for ragged attention

1. **Keep the dependency in the checked domain.** The range of `q` and `k` is determined by
   the retained index `b`, not by one global token extent. Preparation can check that `Q`,
   `K`, and `V` agree on the sequence domains required by this self-attention computation.
2. **Distinguish absent coordinates from masked ones.** An out-of-domain token is not an
   existing token with a masked score. A future causal mask would further restrict which
   existing keys a query can attend to; it would not define the sequence's extent.
3. **Keep padding in the lowering, not the meaning.** A Lean reference can traverse the
   actual rows and keys. A JAX lowering could use padded buffers, provided padding does not
   affect valid reads or normalization, and only the logical output rows are published.
   The backend must not expose a spurious empty-softmax failure for a nonexistent row.
4. **Compare the logical outputs across backends.** Check both nonempty sequences against
   independent attention on their own domains, and require zero output rows for the empty
   sequence. This tests that a rectangular lowering respects the ragged semantics, not just
   that it returns a buffer of the expected padded shape. Runtime-dependent lengths and
   causal masking are separate extensions.

## Worked example: graph message passing

### Example: Gather and sum incoming messages

Fix a graph at plan preparation. For each vertex `v`, `adj[v]` lists the source vertices of
its incoming edges in slot order. The [generalized tensor proposal's neighborhood gather](../../papers/generalized_tensors.md#91-gather-over-neighborhood)
uses `Neighborhood[Node]` for those local slots and `nbr(v, p)` for the source vertex of slot
`p`. Below, `Nbr` spells out that domain using the proposal's
[`shape`/`pos` notation](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos).
`deg(v)` is the length of `adj[v]`. The separate map `nbr(v, p) = adj[v][p]` must return a
valid vertex for every legal slot.

Using the proposed dependent-axis binder from the [ragged example](#worked-example-ragged-batched-attention),
one weighted sum-aggregation layer can be written as:

```text
container Node = List[numNodes]
container Feature = List[numFeatures]

container Nbr where
  shape := Node
  pos(v) := { p | 0 <= p < deg(v) }

tensor X(Node, Feature)
tensor W(v : Node, Nbr(v))
tensor M(v : Node, Nbr(v), Feature)
tensor Y(Node, Feature)

M[v, p, f] := W[v, p] · X[nbr(v, p), f]
Y[v, f]    := M[v, p, f]
```

The declarations and `nbr` gather are proposed notation. `M` is Naperian for this fixed graph:
its coordinates are triples `(v, p, f)` with `p` in `pos(v)`. The reduction in `Y` sums over
that fiber. A vertex with no incoming edges still has an output row, but has no message positions; its
row is zero under sum aggregation.

### Design implications for graph message passing

1. **Keep the position domain separate from the gather map.** Neighborhood sizes determine
   which `(v, p)` positions exist, not which source vertex each position reads. Graphs with
   incoming lists `[[], [0], [0, 1]]` and `[[], [2], [0, 1]]` have the same message domain.
   With unit weights and one feature `[2, 3, 5]`, they must produce `[0, 2, 5]` and
   `[0, 5, 5]` respectively.
2. **Check gathers against their declared domains.** `nbr` must be defined on every legal
   slot and land in `Node`. It need not be affine or injective: distinct message slots can
   read the same source. An invalid endpoint should be rejected, not turned into a padded read.
3. **Specify the fiber reduction.** The operation reduces `p` for each `(v, f)`, uses zero
   for an empty fiber, and uses the declared slot order where machine fold order is observable.
   Unlike the empty sequence in ragged attention, a vertex with no incoming edges still has a
   result because `Y` is indexed by vertices, not by edge slots.
4. **Leave graph storage and intermediates to lowering.** A backend can use an adjacency
   table or compressed sparse rows and can fuse the gather, weighting, and reduction without
   materializing `M`, provided it preserves the checked computation. Learned or runtime-varying
   topology is outside this fixed-graph example.

## Worked example: sparse mixture-of-experts

### Example: Route each token to two experts

Fix the number of tokens, at least two experts, and the feature extents at plan preparation.
Each token selects two distinct experts from its router scores. The token and choice axes
are fixed, but the number of tokens assigned to each expert is known only after routing.
Start with no capacity limit or dropped tokens, and use a linear map for each expert.

The following is a complete illustrative layer. It uses the
[generalized tensor proposal's `shape`/`pos` notation](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos)
for the expert batches. The `index table` declarations, `routeTop2`, and dependence on its
runtime output `Load` are proposed extensions, not existing DSL syntax:

```text
container Token = List[numTokens]
container Expert = List[numExperts]
container Choice = List[2]
container InFeature = List[numIn]
container OutFeature = List[numOut]

index table Load(Expert) : Nat
index table ExpertOf(Token, Choice) : Expert

container Slots where
  shape := Expert
  pos(e) := { p | 0 <= p < Load[e] }

index table SlotOf(t : Token, k : Choice) : Slots(ExpertOf[t, k])
index table TokenAt(e : Expert, Slots(e)) : Token

tensor X(Token, InFeature)
tensor Router(Expert, InFeature)
tensor Weight(Expert, OutFeature, InFeature)
tensor Scores(Token, Expert)
tensor Selected(Token, Choice)
tensor Gate(Token, Choice)
tensor Packed(e : Expert, Slots(e), InFeature)
tensor ExpertResult(e : Expert, Slots(e), OutFeature)
tensor Y(Token, OutFeature)

Scores[t, e] := Router[e, d] · X[t, d]
(Selected, ExpertOf, Load, SlotOf, TokenAt) := routeTop2(Scores)
Gate[t, k.] := softmax(Selected[t, k])
Packed[e, p, d] := X[TokenAt[e, p], d]
ExpertResult[e, p, f] := Weight[e, f, d] · Packed[e, p, d]
Y[t, f] := Gate[t, k] · ExpertResult[ExpertOf[t, k], SlotOf[t, k], f]
```

For finite scores, `routeTop2` returns the selected scores and expert IDs in descending score
order, breaking ties by lower expert ID. Within each expert it assigns packed slots in
lexicographic `(t, k)` order. `Load[e]` counts those slots, and `TokenAt` maps each packed slot
back to its source token. The gather that forms `Packed` uses that reverse lookup. The final
assignment uses the forward lookup and sums over the two choices.

For example, with three experts, two tokens choosing `(0, 1)` and `(0, 2)` give loads
`[2, 1, 1]`. If the second token instead chooses `(0, 1)`, the loads become `[2, 2, 0]`.
Both runs have the same input and output domains, but in the second run expert 2 has no
packed positions.

### Design implications for mixture-of-experts

1. **Distinguish prepared domains from runtime-derived domains.** Each concrete routing
   result gives `Packed` and `ExpertResult` fixed, Naperian coordinate types. Across runs
   those types form a family indexed by `Load`. Unlike
   [fixed-topology message passing](#worked-example-graph-message-passing), a single checked
   plan must describe how to construct that domain during execution.
2. **Check the routing outputs together.** Each `(t, k)` must map to a distinct valid
   `(e, p)`, every packed slot must be assigned, and the reverse lookup must satisfy
   `TokenAt[e, p] = t` at that slot. Checking the arrays' shapes separately does not establish
   that dispatch and recombination use the same routing.
3. **Keep routing policy in the semantics.** Tie-breaking and normalizing the selected
   scores rather than all scores are part of the operation. A future limit on expert capacity
   would also need a defined overflow policy; it cannot be introduced as a storage optimization.
4. **Preserve fixed external ports without freezing the internal layout.** A backend can
   pack the slots or use padded buffers, provided it honors the logical domain and gathers.
   One test is to run the same checked plan on the two routing patterns above and compare
   each result with independent per-token execution of its selected experts, including the
   case where one expert receives no tokens.

## Worked example: input-dependent token pruning

### Example: Keep selected patches before self-attention

A vision transformer can score its patch tokens, keep only the patches whose scores exceed a
threshold, and run attention on the survivors. Token `0` is the class token and is always kept.
The input token count and the output class count are fixed at preparation, but the number of
retained tokens and their original positions depend on the input. This example uses a single
attention head with the packed features as queries, keys, and values.

The following illustrative layer uses the [generalized tensor proposal's `shape`/`pos` notation](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos).
The `extent` and `index table` declarations, `prune`, and the runtime specialization of `Kept`
are proposed extensions:

```text
container Token = List[numTokens]
container Feature = List[numFeatures]
container Class = List[numClasses]

extent Count : Nat
container Kept where
  shape := Nat
  pos(n) := { p | 0 <= p < n }

index table OrigAt(Kept[Count]) : Token

tensor X(Token, Feature)
tensor ScoreWeight(Feature)
tensor Position(Token, Feature)
tensor Head(Class, Feature)
tensor Score(Token)
tensor Packed(Kept[Count], Feature)
tensor P(Kept[Count], Kept[Count])
tensor H(Kept[Count], Feature)
tensor Logits(Class)

Score[t] := ScoreWeight[d] · X[t, d]
(Count, OrigAt) := prune(Score; threshold = tau, alwaysKeep = 0)
Packed[p, d] := X[OrigAt[p], d] + Position[OrigAt[p], d]
P[p, s.] := softmax(Packed[p, d] · Packed[s, d])
H[p, d] := P[p, s] · Packed[s, d]
Logits[c] := Head[c, d] · H[0, d]
```

`prune` keeps token `0` and the patches with `Score[t] > tau`, in ascending original token
order. Thus `OrigAt[0] = 0`, and `1 <= Count <= numTokens`. For example, survivors `[0, 3, 7]`
occupy packed positions `[0, 1, 2]`, but their position embeddings still come from original
positions `0`, `3`, and `7`. A different input of the same shape can retain only `[0, 7]`:
attention then runs over two rather than three tokens, while `Logits` has the same domain.

### Design implications for token pruning

1. **Represent a runtime domain and its index map together.** The pruning result must establish
   that `OrigAt` is total on `Kept[Count]`, in bounds, and strictly increasing, with the class
   token first. The plan should not be able to combine a count from one pruning result with
   the index map from another.
2. **Preserve original positions after compaction.** The packed index determines the attention
   domain, not the token's original position. Two inputs retaining `[0, 3, 7]` and `[0, 2, 7]`
   have the same packed extent but must gather different position embeddings. Checking extents
   alone cannot detect a lowering that uses packed indices for those lookups.
3. **Carry a bound without fixing the logical extent.** In
   [top-2 expert routing](#worked-example-sparse-mixture-of-experts), the total number of
   assignments is fixed. Here the number of live positions changes, but `numTokens` still
   bounds it. A backend can use bounded buffers or specialization buckets, provided dropped
   tokens do not enter the logical softmax or change the class result.
4. **Test both the variable domain and the fixed result interface.** Run the same prepared
   plan on inputs that retain different sets at the same count and on inputs that change the
   count. Compare the class logits with attention on the explicitly gathered subsequences,
   using their original positions. Include the class-token-only case: it has one valid
   attention row, not an empty softmax.

## Worked example: sparse voxel skip connection

### Example: Add encoder and decoder features on the union of active voxels

In a sparse 3D segmentation U-Net, suppose the encoder skip tensor and the upsampled decoder
tensor are already on the same voxel grid and use the same feature channels. Their active
voxels can differ. The encoder might store rows for voxel IDs `[1, 4, 9]`, and the decoder for
`[1, 6, 9]`. Both buffers have three rows, but adding them row by row would incorrectly
combine voxel `4` with voxel `6`.

Here the model chooses the **union** of active voxels and explicitly treats a missing
branch contribution as zero. The following illustrative Tensor Logic code uses `shape` and
`pos` from the [generalized tensor proposal](../../papers/generalized_tensors.md#72-container-schema-declarations-shape-pos).
The runtime extents, `index table`, `alignUnion`, and `readOrZero` are proposed notation:

```text
container Voxel = List[numVoxels]
container Feature = List[numFeatures]
container Packed where
  shape := Nat
  pos(n) := { p | 0 <= p < n }

extent nSkip, nDecoded, nUnion : Nat
index table SkipId(Packed[nSkip]) : Voxel
index table DecodedId(Packed[nDecoded]) : Voxel
index table UnionId(Packed[nUnion]) : Voxel
index table SkipSlot(Packed[nUnion]) : Option[Packed[nSkip]]
index table DecodedSlot(Packed[nUnion]) : Option[Packed[nDecoded]]

tensor Skip(Packed[nSkip], Feature)
tensor Decoded(Packed[nDecoded], Feature)
tensor Y(Packed[nUnion], Feature)

(nUnion, UnionId, SkipSlot, DecodedSlot) := alignUnion(SkipId, DecodedId)
Y[u, f] := readOrZero(Skip, SkipSlot[u], f) + readOrZero(Decoded, DecodedSlot[u], f)
```

In this example, input ID tables are sorted and duplicate-free. `alignUnion` returns their
sorted union, plus an optional packed slot in each branch for each output voxel.
`readOrZero` reads a present slot and returns zero for an absent slot **without reading the
branch at all**. With one feature, skip values `[10, 40, 90]` and decoder values `[1, 6, 9]`
produce `[11, 40, 6, 99]` at union IDs `[1, 4, 6, 9]`. The ID table remains associated with
`Y` so later operations know which voxel each row represents.

### Design implications for sparse voxel fusion

1. **Check domain alignment, not just extents.** Pointwise addition without alignment is
   valid only when both sides agree on the voxel ID at every corresponding position.
   Unlike [token pruning](#worked-example-input-dependent-token-pruning), this is a join
   between independently formed domains, so a shared original grid does not establish that
   their packed rows correspond.
2. **Check the joined domain and both lookups together.** Each output ID appears exactly
   once, each appears in at least one branch, and every present lookup must land on the
   same ID in its branch. The output signature needs to keep the runtime domain together
   with its voxel map; the row count alone loses the correspondence.
3. **Treat join and fill policies as semantics.** Requiring equal domains, using their
   intersection, and using their union produce different results or admit different inputs.
   Zero fill is the chosen rule for this additive merge, not a default for absent data.
   A backend must not implement it by evaluating an invalid gather and multiplying by zero.
4. **Leave the representation to the backend and test all membership cases.** A lowering
   can merge sorted ID lists or use a dense grid with validity metadata, provided it
   returns the same logical IDs and values. The test should include voxels present in both
   branches, in only the skip branch, and in only the decoder branch; the example above
   covers all three.

## Current architecture

The Plan IR is the checked, positional representation of a **specialized tensor computation**. It sits
between the scheduled source and backend execution. Its job is to say what to compute, without carrying
runtime tensor values or committing to backend code, devices, or buffer layout. This section carries
forward the architecture of [Backend Eval IR](../../papers/eval_ir.md), not its historical feature matrix.

### Source boundary and specialization

```text
TLProgram --compileToScheduled--> ScheduledProgram
  |-- route ------------------------------------> ThreadedComposed
  |-- evalScheduled + named tensor values -------> source-level reference results
  `-- prepareEvalPlan + InputSignature ---------> PreparedPlan
                                                     |-- Lean Dense: interpret
                                                     `-- JAX: lower and render
```

The fork is at `ScheduledProgram`. It retains topologically ordered statements with base and recurrence
bodies intact. `route` produces a separate categorical wiring artifact; it is neither an input to
`prepareEvalPlan` nor an executable description of those scan bodies. The source-level reference
evaluator, `evalScheduled`, also starts from the schedule, not from the Plan IR; it is distinct from
the Lean Dense plan interpreter.

[`prepareEvalPlan`](../LeanNCD/Eval/Plan/Compile.lean) has the boundary
`ScheduledProgram → InputSignature → Except PlanCompileFailure PreparedPlan`. An
[`InputSignature`](../LeanNCD/Eval/Plan/Types.lean) maps required external names to concrete
`TensorSignature`s (ordered extents and scalar dtype), not elements. Preparation revalidates the
schedule rather than trusting cached fields, identifies inputs in first-seen read order, checks their
signatures against source declarations, and infers the remaining required extents from the declarations
and input shapes. Missing signatures and unresolved required extents are errors. Preparation lowers
source axis identities and index expressions to positional data and validates the resulting graph and
its bindings. Success means the computation is statically admitted; it does not promise that a
particular backend supports it or that evaluation on arbitrary values succeeds.

### Raw graph, checked evidence, and external interface

| Layer | Role |
|---|---|
| [`RawEvalPlan`](../LeanNCD/Eval/Plan/Graph.lean) | Freely constructible tensor-signature table, ordered input slots, and ordered steps. A `TensorSlot` indexes both the signature table and the corresponding runtime store. The graph has no source tensor names or axis UIDs, and no explicit output list. |
| [`CheckedEvalPlan`](../LeanNCD/Eval/Plan/EvalPlan.lean) | Produced by `checkPlan`; pairs the raw graph with per-step checked evidence and the selected storage kind. Checking establishes graph wiring and local operation constraints; scan checking also establishes the block and state constraints needed for causal execution. |
| [`PreparedPlan`](../LeanNCD/Eval/Plan/Prepared.lean) | Wraps the checked graph, the source-facing `PlanBindings` sidecar, and preparation warnings. `ofParts` validates the sidecar against this graph before constructing the package. |

Steps are assignments, scatters, pointwise operations, axiswise operations, or scans. An assignment
specifies its destination, contraction algebra, and ordered terms and factors. A term distinguishes
context, output, and reduction positions. A factor is a positional predicate or a read from a source
slot; the read's affine map (`source coordinate = matrix × iteration coordinate + bias`) is part of
the computation, as are padding and any admitted unary operation or read cast. A scatter adds an
affine placement into a separately shaped destination, with collisions combined by the reduction
algebra. Pointwise and axiswise steps name their input and destination, with axiswise steps specifying
a reduction position and optional mask. A scan carries base and recurrence blocks and can produce
several state histories. The blocks have local slots, an explicit context shape, and explicit outputs.
See the [kernel vocabulary](../LeanNCD/Eval/Plan/Kernel.lean) and [step vocabulary](../LeanNCD/Eval/Plan/RawStep.lean).

Today a graph selects one real machine carrier (`f32` or `f64`); mixed real precisions are rejected.
`bool` is a signature and algebra tag over that carrier, not a separate storage carrier. The ordered
factor, reduction-coordinate, and term folds are semantically relevant to
[machine execution](#l4-semantics-and-categorical-foundation).

`PlanBindings` maps distinct input names to exactly the graph's input slots; the bindings may be
listed in a different order from the positional inputs. Its output bindings name the ordered public
publication slots, including results that later steps also consume. A result is not public merely
because it has a slot: the current adjacency rule suppresses an assignment feeding the immediately
following pointwise or axiswise step, and the sidecar excludes private collector slots. Block-local
scratch never enters the outer store. The sidecar also records defined names that cannot be supplied
as inputs. These checks validate slot correspondence, not the provenance of names.

### Lowering, execution, and observation

| Stage | Contract |
|---|---|
| Backend lowering | Consume static plan information, check backend-specific support, and produce a reusable executable form if needed. A checked plan need not be renderable by every backend; unsupported operations are reported, not silently changed. |
| Runtime binding | Validate caller-supplied tensor values against the input interface (including shape and storage where applicable), and place them in positional input order. |
| Positional execution | Evaluate the checked operations in graph order over the slot store, without source-name lookup. Runtime failures, such as a unary domain error, are distinct from invalid plans or unsupported lowering. |
| Output materialization | Project the public results through the ordered output bindings. This is separate from computing the full store. |
| Reporting | Preserve typed failures at their boundary and keep preparation warnings distinct from failures. |

The Lean [Dense adapters](../LeanNCD/Eval/Plan/Adapter.lean) and [binary32 counterpart](../LeanNCD/Eval/Plan/Adapter32.lean)
use the checked graph directly: `pack → runDensePlan → unpack` (or the binary32 equivalents).
The positional runner returns the complete outer store; the named result extends the caller's
environment with public results. The [JAX emitter](../jax_emit/EvalPlanCodegen.lean) instead consumes
the same prepared boundary to render Python/JAX for the supported fragment of its selected lowering
mode. The candidate-validation API is separate from the direct emitters; a validated candidate is
not a prerequisite for rendering. The common contract is the checked computation and its interface,
not an identical executable representation or identical backend feature coverage.

## Problems to solve

The redesign keeps the [current execution boundary](#current-architecture). It addresses the
duplication and implicit contracts inside it before adding richer tensor types or formal claims.
In the design and evidence below, **[V]** means verified against the tree on 2026-12-20;
**[R]** means taken from [review 03](architecture_review/03-backend-ir.md), not re-measured;
**[?]** marks a question for the [probes](#evidence-from-probes).

1. **Two parallel sums.** `BlockStep` is `assign | pointwise | axiswise | scatter`; `PlanStep` is the same four plus `scan`
   (`Eval/Plan/RawStep.lean`). Each has its own `sourceSlots`/`destinationSlots`, and `BlockStep.sourceSlots` has no call site
   (its docstring says so). The two checkers (`checkPlan`, `checkPlanBlock`) each re-dispatch the same per-kind facts. [V]
2. **The generic wiring check already exists, but as closures.** `checkStepGraph` (`Eval/Plan/Block.lean`) takes
   `WiringNode` records (`contextCheck`, `destinationSlots`, `sourceCheck`, `localCheck`). It enforces: inputs in range, unique and ordered;
   every destination in range and not already written *by an earlier node*; every non-input slot is produced. Each checker rebuilds the closures from the step kind. [V]
   **It is not, by itself, single assignment.** It tests each destination against the availability snapshot taken before the node, and marks destinations only after the node passes, so one node listing a slot twice
   is accepted: a node with `destinationSlots = #[0, 0]` over one slot was run through `checkStepGraph` on 2026-12-20 and returned `ACCEPTED` (two nodes writing slot 0 are refused as `duplicateDestination`). [V, executed]
   `sourceCheck` is also a caller-supplied function, so read availability is only as good as the closure the caller built. Current production steps are safe (a local step has one destination;
   `checkScanCore` rejects duplicate state destinations), so this is not a defect in plans, but a
   [theorem about the generic helper](#l4-semantics-and-categorical-foundation) needs these as explicit premises.
3. **Error shape.** `PlanStepError.assign` wraps every `PlanError` (about 40 sites), `nodeError` recurses, nonlinear steps fake
   `invalidForwardRead ni 0 0 slot`, and error types live in six modules. [R]
4. **`ThreadedComposed` is a shape, not a semantics.** `BrBaseP` is `op tag + degree + input/output weaves + reindexings`; there is
   no algebra, dtype, constant or factor payload. `AssignPlan` carries `algebra`, per-term `factors` (reads and Iverson predicates)
   and shapes. So the categorical record cannot replace the plan; it can only be a projection of it. [V]
5. **No theorem relates the layers.** `Semantics.Plan` (dependent, allocation-indexed commands), `Eval` plans (positional, `TensorSlot := Nat`)
   and `ThreadedComposed` (routed DAG, quarantined by B6) are three unrelated presentations of "generators wired in order". [V from AGENTS and review 07]

## Proposed design

Start by separating the vocabulary from its implementations, then share local validation and clean
up diagnostics. That gives a basis for deciding whether to share the graph type itself. An ordered
interface then connects the executable graph to semantic models and categorical claims. The
retyping steps should land independently and preserve existing plan behavior; see
[staging and gates](#staging-and-gates) and the [reassessment notes](#reassessment-notes).

### L0. Separate raw vocabulary from interpretation

`RawStep` imports `Plan/Nonlin` only to name the two raw nonlinear node records, and `Plan/Nonlin` also holds checked evidence, checkers and workers and imports `Plan/Carrier`.
Measured 2026-12-20 over the `import LeanNCD.*` closure: `Eval/Plan/Graph` reaches **13 `Eval` modules** (`Error Gather Nonlin Plan.Carrier Plan.Coordinates Plan.Error Plan.Graph Plan.Kernel Plan.Nonlin Plan.RawStep Plan.Types Slots Tensor`),
`RawStep` 12; `Plan/Kernel` reaches 2. [V] So an IR analysis, a serializer or a formal interpretation that only wants to name a node pulls in the numerical workers.
Move `RawPointwisePlan`, `RawAxiswisePlan` and the elementary instances they need into the raw layer (next to `Kernel`); leave checked construction and workers downstream.
Gate: the import closure of `Graph` excludes `Plan.Carrier` and the dense and nonlinear implementation modules. This is a measurable dependency improvement and comes before
[L1](#l1-share-local-step-validation), which changes the types in that closure.
It is also rule C1 of [design_rules.md](design_rules.md) (the `RawStep` row of H1).

<a id="l1-one-generator-signature-one-coproduct"></a>

### L1. Share local-step validation

Use a local-or-scan coproduct to share the checker, not merely to nest constructors. The
[comparison of plan shapes](#p1-compare-the-plan-shapes) identifies which policies must stay distinct.

```lean
inductive PlanStep | local (s : BlockStep) | scan (s : RawScanPlan)   -- non-nesting stays a type fact: a scan's blocks hold `BlockStep`s

structure LocalPolicy (E : Type) where   -- what differs between the outer graph and a block
  liftWiring    : PlanError → E         -- `PlanStepError.assign` outside, `BlockError.wiring` inside
  contextRule   : Option (Array Nat)    -- outer: must be empty; block: must equal the block's `contextShape`
  nonlinSource  : Bool                  -- block only: a nonlinear step's source must be a PRECEDING `.assign` destination
def checkLocalStep (p : LocalPolicy) (kind) (sigs) (step : BlockStep) : ...    -- ONE read-availability traversal, ONE local dispatch
```

What it deletes: the read-availability traversal written twice (`readCheck` in `checkPlan`; the inline loops in `checkPlanBlockCore` for `.assign` and `.scatter`), the four-arm local-check dispatch written twice,
the four per-kind accessors on each sum (about 30 lines), the dead `BlockStep.sourceSlots`, and one evidence sum. Replacing four flat constructors by four nested ones, with no shared check, would gain nothing.

Two constraints the first draft got wrong:
- **Keep the detailed read enumeration.** A flat `reads : Array TensorSlot` cannot replace read validation: `invalidForwardRead` needs the original term and factor indices, and the nonlinear steps rely on the documented `0 0` convention.
  Use one detailed read enumeration (steps yield `(term, factor, slot)` triples) from which a port summary `{reads, writes, context}` is *derived* for interface analysis. Do not flatten and then reconstruct locators for diagnostics.
- **Keep the stronger nonlinear provenance rule inside blocks.** A block requires a nonlinear step's source to be a preceding `.assign` destination; this is one of four guards that together keep scan causality complete
  (`checkPlanBlockCore`'s docstring), and the outer graph has no such rule. It is the `nonlinSource` field above; it must not be weakened or lost when the dispatch is shared.

No compatibility constructors (`PlanStep.assign` as a `def` would be a shim): construction sites in tests become `.local (.assign a)`.
Churn: about 160 lines in 29 files match `PlanStep|BlockStep|.assign (` (an upper bound; `.assign (` also hits `Stmt.assign`), 15 uses in `EvalPlanCodegen`. [V count, R codegen]

### L2. Separate error causes from locations

```lean
inductive Loc | node (n : Nat) | term (t : Nat) | factor (f : Nat) | block (isBase : Bool) | stmt (i : Nat)
structure Located (C : Type) where (path : List Loc) (cause : C)
```

`PlanError` splits into location-free causes. `invalidForwardRead ni ti fi slot` becomes `Located [node ni, term ti, factor fi] (forwardRead slot)`;
a nonlinear step is `Located [node ni] ...` with no `0 0` placeholder. `nodeError` and the `assign` misnomer disappear. Do it after [L1](#l1-share-local-step-validation), as its own commit.
Cost: about 101 test assertions change shape [R]. The D4 phase-5 item (`checkScanWrites` behind one parser with a typed reason) belongs here.

### L3. Consider a shared diagram type

This optional design change would parameterize the shared graph by its generators; it is not an
established equivalence between outer plans and scan blocks.

```lean
structure Diagram (G : Type) where                 -- the field-level common core of both plan shapes
  tensorSigs : Array TensorSignature
  inputs     : Array TensorSlot
  steps      : Array G
structure RawPlanBlock extends Diagram BlockStep where   -- a block adds what the outer plan lacks
  contextShape : Array Nat
  outputs      : Array TensorSlot
-- RawEvalPlan := Diagram PlanStep (its `inputSlots` is the core's `inputs`); published names live in PlanBindings, not the IR
def checkDiagram (p : LocalPolicy E) : Diagram G → Except _ _   -- checkStepGraph plus the policy of L1
```

The records share three fields, but the two graphs do not share a *policy*: a block has a context and explicit outputs, a different context rule, the stronger nonlinear provenance rule, and a different error lifting, and
`PreparedPlan` defines materialization by adjacency and hidden slots. So `Diagram` is only worth having if it carries the [local policy](#l1-share-local-step-validation); without it the "common core" hides differences the checkers depend on.
Gain, if taken: a new step kind is one constructor plus its detailed read enumeration; a nested scan is a change to the body's generator parameter (`Diagram PlanStep`, a nested inductive or a depth-indexed family), not
a new checker. Not designed further now; decide after L1 shows how much of the policy is really shared.

### L3b. Derive an ordered checked interface

For compositional reasoning, first define the *interface* of a checked plan: its inputs, its outputs, their signatures, and the mapping into slots, in order. Derive it from checked construction (the checked evidence
already records signatures); do not add a second source. Preserve the [existing distinction](#raw-graph-checked-evidence-and-external-interface): the
positional runner returns the full store, and `PreparedPlan` publishes the ordered public results
using the adjacency and private-slot rules, including public intermediates. Do not fuse assign and
nonlinearity to obtain an interface (D10 stays deferred).
This addresses the [interface gap](#p2-compare-wiring-guarantees): the raw outer graph has no
designated output, so it supplies no codomain on its own. It also informs
[option R3](#routing-and-br-options).

### L4. Semantics and categorical foundation

The production plan can support a categorical description, and a useful one keeps payload and states its semantic model and its observation relation. **Three distinct claims**, proved in this order, none depending on `Br`:

1. **Typed wiring.** Generators with explicit ordered ports; composition by valid slot reindexing; tensoring over disjoint interfaces. State an independent `WiringValid` proposition (every slot written exactly once, every read
   from an earlier write, inputs and outputs in range) and prove that success of the wiring checker implies it, with explicit per-node premises: destinations are pairwise distinct *within* a node (the executed witness
   above shows the helper does not check this) and `sourceCheck` soundly reflects the node's reads. Alternatively make those facts data owned by the checker. Do not define validity as "the checker returned ok".
   Keep local numerical admission and the scan causality argument separate.
2. **Local semantics.** Affine reads as pullbacks; contractions and scatters as ordered folds and pushforwards; unary and nonlinear operations as generators with their real domain behaviour. `Semantics/Collection`
   has exact-carrier pullback and pushforward laws that can be reused under their hypotheses; its `AddCommMonoid` sums are not the Float workers' ordered folds, so reuse the lemmas, not their conclusions under another model.
3. **Iteration semantics.** A bounded causal history construction with an explicit base overlay and immutable pre-step snapshots. Prove properties of this construction, not arbitrary feedback equations.

**A DAG with sharing is not a free symmetric monoidal category on the operation nodes.** A slot can be read by several later nodes and a produced slot can be left out of the output interface; a free SMC supplies neither
fan-out nor discard. (The first draft said "free SMC, no sharing ambiguity": wrong. Single assignment makes producers unambiguous, not consumers linear.) Represent copy and discard explicitly or choose a copy/discard
calculus, and state the copying and aliasing policy rather than inferring it from SSA. `Br` already has per-wire `copyW` and discard with comonoid laws and deliberately no naturality (so it is non-cartesian), which is
the right shape for the structure but not an adequate semantics for the production plan: its
generators are [shape-only](#p3-test-the-shape-projection).

**Laws that do not hold for the operational model; do not import them:**
- Float arithmetic is ordered: reassociation, distributivity, permuting colliding scatter folds, or flattening nested reductions is not bit-preserving (Dense has three distinct folds).
- Boolean-tagged tensors are real-carrier min/max, not a Boolean-logic quotient (non-binary values, NaNs and signed zeros matter).
- Definedness is strict: a complete successful array is required before selection, and a false Iverson factor does not license skipping an undefined unary read.
- Errors are observations: reordering two independent failing computations can change the first reported error, so a symmetric interpretation needs a coarser equivalence or restrictions.
- Scans are bounded, policy-specific histories: assume neither the axioms of a general traced category, nor a floating fixpoint solver, nor a parallel scan.

Use an exact total model for algebraic identities, an ordered machine model for execution, and an explicit partial/error model for domain-sensitive rewrites, and say when an equivalence ignores diagnostics or assumes
both sides succeed (discarding an unused partial computation is not automatically semantics-preserving).

**Proof ladder (highest return first):** (1) the independent wiring invariant and its success theorem for the production checker; (2) coordinate and table lemmas (lengths, bounds, ordering, table lookup equals checked
affine gather); (3) an ordered assignment semantics with a refinement result for the worker, preserving the three nested fold orders. Connecting all three towers is not on the ladder.

The [routing options](#routing-and-br-options) build on the [shape projection probe](#p3-test-the-shape-projection).
`shape : BlockStep → BrBaseP` forgets payload and agrees structurally on the tested einsum fragment, with five limits: scans are not a projection, `route` refuses the B5
groups the plan runs, `route` gives a scatter a rank-0 output, the plan is concrete where `Br` is symbolic, and payload is invisible in `Br`. And in `Br` a scan is an atomic `BrOp` with no body while the plan's scan
carries two blocks, so the plan-to-`Br` map for a scan is a gluing of base and step axes, and `Semantics.Plan` would need a uniform iteration construct in `Program` for scans [R, review 07]. Do not promise
more than the einsum fragment. `Semantics.Plan` is a different object (memory-indexed commands); it relates to the plan through D2's translation validation on that fragment, not through this layer.
Do not build a second feature-rich categorical IR beside the executable plan: it would drift from it.

## Evidence from probes

These probes were run on 2026-12-20. They test where factoring the graph or deriving a categorical
view is justified. For the behavior-preserving [L1](#l1-share-local-step-validation) and
[L2](#l2-separate-error-causes-from-locations) changes, the oracle is the golden corpus
(`golden.sh check` must stay EMPTY over 3907) and the plan and JAX tests.

### P1. Compare the plan shapes

`RawEvalPlan` is `{tensorSigs, inputSlots, steps}`. `RawPlanBlock` is `{contextShape, tensorSigs, inputs, steps, outputs}`. The three shared fields are the same types, and both are checked by the same
`checkStepGraph`. A block adds a `contextShape` and explicit `outputs`; the outer plan has no outputs field (published names live in `PlanBindings`, outside the IR).
**Caveat (post-reassessment):** the records coincide on those fields only. The checkers differ in context rule (outer: empty; block: equal to the block's `contextShape`), in the nonlinear source rule (block only: a preceding
`.assign` destination), and in error lifting (`PlanStepError.assign` against `BlockError.wiring`), as `checkPlanBlockCore` and `checkPlan` show.
[L3](#l3-consider-a-shared-diagram-type) is viable only with the policy of [L1](#l1-share-local-step-validation).

### P2. Compare wiring guarantees

`WellFormed` (`Bridge/Realize.lean`) has four conjuncts.

| Conjunct | From a checked plan |
|---|---|
| `wellFormedDom`: every external slot is referenced, and ports reading one external agree on rank | rank agreement: yes (each read's `sourceShape` is checked equal to its slot's signature). **Referencedness: no**: a plan may carry an input no step reads, and `Br` then fails `wellFormedDom` |
| each read wire's type equals the consuming step's input weave | yes in kind (producer signature = consumer `sourceShape`), but as concrete extents, not `Br`'s symbolic `ArrayType` |
| every step has at least one output | yes by construction (every step writes at least one slot) |
| every read wire is in `poolAt i` (an external, or an earlier step's output) | **yes for the availability half**: `checkStepGraph` checks each read against the snapshot of earlier writes, through the caller-supplied `sourceCheck`. It is *not* a single-assignment guarantee for a generic node (an executed witness shows a node with `destinationSlots = #[0,0]` is accepted); see [why current production steps are safe](#problems-to-solve) |

One structural gap: `Br` designates the last step's output as the codomain (`codObj`); the plan has no designated output, only the bindings a caller publishes.

### P3. Test the shape projection

In a throwaway spike, `shape` was written for `assign`/`scatter`/`pointwise`/`axiswise` and compared with `route` on the same `ScheduledProgram`. Compared per step: class, degree length, for every read the rank,
reindexing matrix and bias, the output ranks, and the wiring (which earlier step produces each read, or external). Both sides use the same program and the plan's concrete input extents.
(A first run compared everything except output ranks and reported the scatter as equal; adding output ranks exposed the difference below, which is the known fidelity gap P-7 of the assessment.)

| Fixture | plan steps | route steps | shapes | wiring |
|---|---|---|---|---|
| matmul `C[i,k] := A[i,j]·B[j,k]` | 1 | 1 | equal | equal |
| chain (matmul then a contraction with `v`) | 2 | 2 | equal | equal |
| `relu(W·x)` (assign then pointwise) | 2 | 2 | equal | equal |
| `softmax` (assign then axiswise) | 2 | 2 | equal | equal |
| scatter `S[a+b] := A[a]·B[b]` | 1 | 1 | **differ: output rank** (`route` 0, plan 1); reads equal | equal |
| affine read `Y[i] := X[i+j]·W[j]` | 1 | 1 | equal | equal |
| two plain writers to one tensor (collector) | 3 | 3 | equal | equal |
| masked softmax `where s ≤ q` | 2 | 2 | equal | equal |
| bounded B5 group `S[2i] := A[i]; S[2i+1] := B[i]` | 3 | **route refuses** | n/a | n/a |
| tropical plus plain group on one tensor | 3 | **route refuses** | n/a | n/a |
| scan `G[j,0] := X[j]; G[k,l+1] := G[j,l]·W[j,k]` | 1 | 1 | **differ** | **differ** |

Findings:

1. **On the einsum fragment the two are the same structure, except the scatter's output.** Seven of eight non-scan, non-B5 fixtures agree on every compared field, including the nonlinear producer/consumer
   split, the multi-writer collector, affine reads and masked softmax. The eighth, the scatter, agrees on reads and wiring but `route` publishes a rank-0 output (its output weave is fixed only on retained
   LHS axes, and an affine LHS retains none) where the plan's destination has rank 1. That is a fidelity gap in `route`, not in the plan, and it is the one place a `shape` theorem would have to say "plan, not route".
   At probe time the agreement elsewhere was by construction and enforced nowhere; `DSL.Pipeline.RoutePlanDifferentialTest` now pins it with the named exclusions. `Eval/` uses none of route's derivations (`inputReadFactors`, `stepDegAxesMulti`, `elaborateReindexings`; zero matches under `LeanNCD/Eval`), so
   the reindexing matrices are computed twice, independently, from the same schedule.
2. **Payload is invisible in `Br`.** The masked softmax's predicate is not a field of `BrBaseP`, so it cannot appear in the comparison (consistent with assessment P-7: `A + B` and `A · B` route equal). An
   algebra survives only as the op tag (`maxreduce`/`minreduce`/`contract`). So `Br` can express wiring and shape laws, never value-level facts; values stay with the `Semantics` tower.
3. **Route's fragment is narrower than the plan's.** Both multi-writer groups the plan runs are refused by `route` (`routeUnsupportedMultiWriter`, because the routed diagram has no shape-obligation check for them).
4. **A scan is a gluing, not a projection.** The plan scan has a base block (context `#[]`, one 3-wide axis) and a step block (context `#[2]`, iteration `#[2,3,3]`) with positional axes and no uids.
   `route`'s scan step has one combined degree of three axes glued by uid across base and recurrence; its read matrices differ from the step block's (`W`: `[[0,0,1],[1,0,0]]` in `route`,
   `[[0,0,1],[0,1,0]]` in the plan) because the two order the combined index space differently. The correspondence is recoverable (the state write maps tie base axes to state dimensions) but is real work.
5. **`Br` is size-polymorphic; the plan is specialised.** `route` sets every size to `SizeExpr.var <axis name>` and invents names for external reads (`A_0`); the plan holds concrete `Array Nat` shapes and no names.
   So `shape(plan)` is an instance of `route`'s output under a substitution of extents, and the faithful statement is "equal up to instantiation".
6. **The comparison discriminates.** The scan row fails for the expected reason, so the `==` is not vacuous. The spike used the existing `tlprog!` surface and `prepareEvalPlan`; its source is not kept
   (a scratch file, about 150 lines).

## Routing and Br options

The [shape projection probe](#p3-test-the-shape-projection) shows that `route` and the plan derive wiring and per-step affine data independently and agree on the tested einsum fragment. `Br` adds
symbolic sizes and names but loses all payload. Today `route` is code (442 lines in `Lowering`, 870 in `RouteSpec`, 455 in `RouteFragments`) whose output feeds only the quarantined `Realize`/`Agreement`/codec
stack (`CategoricalSpec`, 22 modules); nothing executable consumes it (`compile = compileToScheduled >>= route`, and the evaluator uses the scheduled program because `ThreadedComposed` "collapses scan bodies and can't
be evaluated").

| Option | What it does | Size | Gains | Costs and risks |
|---|---|---|---|---|
| **R0** | Leave `route`/`Br` quarantined | 0 | nothing to maintain beyond today | the two derivations can drift unseen; no formal link ever |
| **R1** Pin | Promote the probe to a permanent differential test: `shape(plan)` equals `route` on the existing differential corpus, over the einsum fragment; scans, B5 groups and the scatter output rank are listed as named exclusions | S | drift between the two derivations becomes a test failure; `Br` becomes a *checked* view; nothing in the quarantine moves | a `shape` function (about 60 lines) lives in tests; does not give a theorem |
| **R2** Share | One per-statement derivation of class, degree order and read matrices used by both `toBrBaseP` and the plan compiler; delete one of the two implementations | M | agreement by construction; removes duplicated logic; the shared function is what a later theorem talks about | `RouteSpec`'s theorems are stated over `elaborateReindexings` and must be restated; touches the most guarded code (plan compile, golden gate) |
| **R3** Derive | `ThreadedComposed` becomes the image of the checked plan under `shape` (see [L4](#l4-semantics-and-categorical-foundation)); `route` is retired or kept only as a spec; `realize`/Prop 8 are restated over plans | L | one source of truth; wiring theorems about the real IR | needs five decisions (below); re-proves the `WellFormed` conjunct proofs; `Br` loses size-polymorphism unless `shape` takes the plan's extents as a substitution; un-quarantining `Realize` raises default build time (B6 measured the quarantine at 110.7 s cold default build) |
| R4 | Derive the plan from `Br` | not viable | none | `Br` has no payload (finding 2) |

**Decisions R3 needs, and which cheaper options defer:**

1. *Size polymorphism.* `route` is one morphism for every input size; the plan is per `InputSignature`. Is the polymorphic form something you want formal statements about? If yes, `shape` must be parametrised by a
   substitution and the theorem is "equal up to instantiation".
2. *Scans.* Keep `Br`'s scan an atomic generator and define the plan-to-`Br` map as a gluing of base and step axes (recoverable from the state write maps, finding 4), or give `Br` a body. The first is bounded work;
   the second is the research item of review 07.
3. *B5 groups.* Extend `route` to admit them (the plan already does) or state that `Br` covers the `route` fragment only.
4. *The scatter output rank.* `route`'s rank-0 output for an affine-LHS write is a defect for any theorem; fix it in `route` (small, but it changes `Br` for scatter programs and so the route-fragment corpus) or exclude scatter.
5. *Codomain and unreferenced inputs.* `Br` needs a designated output and referenced inputs (see [P2](#p2-compare-wiring-guarantees)); the raw graph guarantees neither. A projection must choose (last step, or the caller's published bindings) and drop unread inputs.

**R1 implemented.** `test/DSL/Pipeline/RoutePlanDifferentialTest.lean` in nondefault `CategoricalSpecTests` reuses all 11 fixtures: seven full structural equalities, the exact scatter output-rank divergence, two route-refused/plan-accepted groups, and scan non-projection. Both a plan read-bias mutation and a route coefficient mutation fail its guards; restored controls pass. It compares no extents and makes no theorem claim.

**Recommendation after R1.** Choose between R2 and R3
from what R1's corpus run shows: if the corpus exposes drift or only a handful of exclusions, R2 is the cheap route to a theorem; R3 is justified only by a concrete need for formal statements about wiring or
composition of models, since values are never in `Br`. Not examined: how `Br` relates to the Python `BroadcastedCategory` morphisms, which is where "models as morphisms in a category" lives today and may be
the real argument for or against R3.

## Decisions and scope

### Recorded decisions

On 2026-12-21 the owner agreed to start with the structural redesign, beginning with
[L0](#l0-separate-raw-vocabulary-from-interpretation) (design-rules H2 #9), then
[L1](#l1-share-local-step-validation) and [L2](#l2-separate-error-causes-from-locations),
with [L3](#l3-consider-a-shared-diagram-type) conditional on the policy actually shared.
R1 is already implemented. The decision deferred the [ordered interface](#l3b-derive-an-ordered-checked-interface)
and [wiring theorem](#l4-semantics-and-categorical-foundation) until a formal result is wanted.
Keep the `BlockStep` name and accept the mechanical test churn rather than adding compatibility
constructors. The [broader goals](#introduction-and-goals) do not settle the sequencing of work beyond
this retyping proposal.

### Outside the current proposal

Dependent slots (`Fin sigs.size`), storage-kind indexing of `CheckedEvalPlan`, `BoolExprF` and a `Semantics.Plan` rewrite: review 03 measured each as not paying now (items (e), (f), (h)).
The front-end items filed under D4 (`Decl` as a record, merging `Stmt.assign`/`Stmt.scatter`, a typed binding stage) are separate and not examined here.
The design does not yet choose representations for [tensor networks or richer index domains](#longer-term-goals).

## Staging and gates

These gates apply to the current proposal, not to future changes that deliberately extend the
meaning or capabilities of the IR.

| Step | Size | Gate |
|---|---|---|
| [L0: Raw vocabulary](#l0-separate-raw-vocabulary-from-interpretation) | S-M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored; the import closure of `Eval/Plan/Graph` excludes `Plan.Carrier` and the dense/nonlinear implementation modules (a one-off measurement, not a new script) |
| [L1: Coproduct, `LocalPolicy`, and derived ports](#l1-share-local-step-validation) | M | `full-build.sh` ALL GREEN, golden EMPTY, live manifests re-anchored (many target `Eval/Plan/*`), law mutants 11/11; the nonlinear-provenance rule keeps its mutant |
| [L2: `Located` errors](#l2-separate-error-causes-from-locations) | M | same; plus a fixture per `Loc` shape so a wrong path fails |
| [L3: `Diagram` (optional)](#l3-consider-a-shared-diagram-type) | S-M | same gates as L1; only if it carries `LocalPolicy`; unblocked by [P1](#p1-compare-the-plan-shapes) |
| [L3b: Interface view](#l3b-derive-an-ordered-checked-interface) | S-M | same gates; a fixture per input/output ordering claim, with unchanged public results and full positional store |
| [L4: Semantics and categorical foundation](#l4-semantics-and-categorical-foundation) | see [routing options](#routing-and-br-options) for `Br` work | the wiring theorem needs L3b and explicit per-node premises; it does not depend on `Br` |

## Reassessment notes

The post-refactor reassessment's [backend IR section](lean_architecture_reassessment.md#5-the-backend-ir-what-to-keep-and-what-to-change),
[categorical reasoning section](lean_architecture_reassessment.md#6-categorical-reasoning-that-would-actually-strengthen-the-foundation),
and notes N3 and N4 were read against the first draft of this document.
Each load-bearing claim was re-measured before being adopted or rejected.

**Adopted.**

- N4 as **L0**: the raw vocabulary must sit upstream of the dense/nonlinear implementation modules. Measured: the import closure of `Eval/Plan/Graph` reaches 13 `Eval` modules (`Error`, `Gather`, `Nonlin`,
  `Plan.Carrier`, `Plan.Coordinates`, `Plan.Error`, `Plan.Graph`, `Plan.Kernel`, `Plan.Nonlin`, `Plan.RawStep`, `Plan.Types`, `Slots`, `Tensor`); `RawStep` reaches 12; `Plan/Kernel` reaches 2.
- Ports derived from the detailed read enumeration, not a flat `reads` list; the gain of L1 is a shared local-step check (`LocalPolicy`), not nesting; the block-only stronger nonlinear provenance rule stays.
- `Diagram` is a design change, worthwhile only if it carries `LocalPolicy`.
- **L3b**, an ordered checked interface view; it fills the "no designated output" gap of P2 and one R3 decision.
- Section 6 of the reassessment as L4 content: the three claims, the non-laws, the proof ladder, explicit per-node premises for the wiring theorem (N3), and "no second feature-rich categorical IR".

**Corrected in the first draft.**

- "`checkStepGraph` is exactly single assignment" was wrong for a generic node. Executed witness: a `WiringNode` with `destinationSlots = #[0,0]` and one node was accepted; two nodes writing slot 0 gave
  `duplicateDestination 0 0 1`. Production steps are safe (local steps have one destination; `checkScanCore` rejects duplicate state destinations), but the kernel does not state the premise.
- "A DAG is a free symmetric monoidal category" was wrong once sharing exists: sharing needs explicit copy/discard, and `Br` has a per-wire `copyW`/discard comonoid with deliberately no naturality (`Base/Br.lean`).
- P1's "records coincide" held on three fields only; the checkers differ in context rule, nonlinear source rule and error lifting (read in `checkPlanBlockCore` and `checkPlan`).
- The P2 table's availability row: yes, through a caller-supplied `sourceCheck`, not a guarantee of the kernel.

**Not considered.** Reassessment sections 1-4 and notes N1, N2, N5, N6 were not read; if they bear on the plan IR, this document does not reflect them.
