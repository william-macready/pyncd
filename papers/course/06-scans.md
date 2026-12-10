# Chapter 6. Scans: recurrences as recursion schemes

**Summary.** A scan is a recurrence over a finite time axis. Chapters 4 and 5 already fix what it means (the unique model of its equations) and why running it works (a rank certificate). This chapter explains both as one recursion over the well-founded dependency coalgebra, and sorts recurrences into folds, bounded-window recurrences and course-of-values recurrences.

The semantic authority is the specification: the finite-history example is Sections 11.4 and 27.4, and the rank certificate is Section 23.4 (`papers/semantics/tensor_logic_semantics_part_iv.md`). The Lean counterpart of the rank certificate is `Ranks.lean` in `leanncd/LeanNCD/Semantics/` (Chapter 5, Section 8). Nothing in this chapter is a Lean theorem: the recursion theorem below is proved on paper, for finite programs only.

A word on honesty (CONVENTIONS Section 5). The names "fold" and "course-of-values recursion" are this course's reading of structures the specification already has. What is proved here is a statement about finite well-founded $\mathcal{P}_{\mathrm{fin}}$-coalgebras, by induction on a rank. It is not a general theory of recursive coalgebras.

We use [Chapter 0](00-prerequisites.md#5-algebras-and-coalgebras) for $F$-algebras and the initial algebra of $1\sqcup X$ (Definition [0.20](00-prerequisites.md#def-0-20), Proposition [0.21](00-prerequisites.md#prop-0-21)), for coalgebras (Definition [0.22](00-prerequisites.md#def-0-22), Example [0.23](00-prerequisites.md#ex-0-23)) and for well-foundedness and measures (Definition [0.25](00-prerequisites.md#def-0-25), Proposition [0.26](00-prerequisites.md#prop-0-26)). From [Chapter 5](05-operational.md#8-ranks-and-progress) we use the dependency coalgebra and rank certificates (Definitions [5.24](05-operational.md#def-5-24) and [5.25](05-operational.md#def-5-25), Proposition [5.26](05-operational.md#prop-5-26)).

## 1. A recurrence program

[Chapter 1](01-tensor-logic.md#ex-1-5) introduced a finite history $H$ with an initial slice and a step. Write $H_l$ for the time slice $l$, so the three statements collect to $H_0=X+Z$ and $H_{l+1}=X+F(H_l)$. The program names $H$ on both sides, yet at the level of coordinates $H[\cdot,l+1]$ reads only earlier slices. That is what makes it a recurrence and not a cycle.

<a id="def-6-1"></a>**Definition 6.1 (scan program).** A *scan program* is a program $P$ together with a distinguished defined tensor $H$ whose last axis is a *time axis* $[N+1]$, such that

1. $P$ has a rank certificate (Definition [5.25](05-operational.md#def-5-25)), and
2. every dependency of $(H,(p,l))$ that lies in $H$ lies in an earlier slice: if $(H,(q,m))\in\mathrm{Dep}(H,(p,l))$ then $m<l$.

The *slice* $H_l$ is the set of addresses $\{(H,(p,l))\mid p\}$. Dependencies on other tensors are unrestricted. Condition 2 says the recurrence is strictly causal in time.

<a id="ex-6-2"></a>**Example 6.2 (Example 1.5 as a scan program).** With $d$ coordinates per slice, $\mathrm{Dep}(H,(i,0))=\{(X,i),(Z,i)\}$ and $\mathrm{Dep}(H,(i,l+1))=\{(X,i)\}\cup\{(H,(j,l))\mid j\in[d]\}$ (Example [5.35](05-operational.md#ex-5-35)). Every dependency inside $H$ goes from slice $l+1$ to slice $l$, so condition 2 holds, and $r(H,(i,l))=l+1$ with $r=0$ on $X$ and $Z$ is a rank certificate. For $d=1$, $N=2$, $X[0]=2$, $Z[0]=3$ and $F(h)[0]=2h[0]$ the history is $H=(5,12,26)$.

*Why this matters for an agentic coder.* A loop over time has a meaning that does not depend on how the loop is scheduled only because every read of $H$ goes strictly back in time. An edit that adds a read of the current or a later slice changes the program class: the rank certificate is gone, and Chapter 5 no longer promises progress.

## 2. The dependency coalgebra is the recursion

[Chapter 5](05-operational.md#8-ranks-and-progress) made the dependency map a $\mathcal{P}_{\mathrm{fin}}$-coalgebra $\mathrm{Dep}:\mathrm{Addr}_\Sigma\to\mathcal{P}_{\mathrm{fin}}(\mathrm{Addr}_\Sigma)$ (Definition [0.22](00-prerequisites.md#def-0-22)) and showed that a rank certificate makes it well-founded (Proposition [5.26](05-operational.md#prop-5-26); Definition [0.25](00-prerequisites.md#def-0-25)). There it served to prove that the machine always makes progress. Here it serves a second purpose: well-foundedness is exactly what lets the equations be *solved by recursion*, one address at a time, from the addresses they depend on.

To say this precisely we need the equations in the form "the value at $a$ is computed from the values at $\mathrm{Dep}(a)$".

<a id="def-6-3"></a>**Definition 6.3 (local rule; solution).** Let $P$ be a program and $\eta\in\mathrm{Env}(\mathrm{In})$ an input. For a defined address $a$, the *local rule* at $a$ is the partial function
$$c_a:K^{\mathrm{Dep}(a)}\rightharpoonup K,\qquad c_a(\sigma)=\mathrm{Collect}_P(\rho)(a)\ \text{ for any complete environment }\rho\text{ extending }\sigma,$$
undefined when some occurrence body in the fibre $\mathcal{C}_P(a)$ is undefined at $\rho$. This is well defined: every occurrence in $\mathcal{C}_P(a)$ reads only inside $\mathrm{Dep}(a)$ (Definition [5.24](05-operational.md#def-5-24)), so by read stability (Proposition [3.22](03-partiality.md#prop-3-22)) the result, including undefinedness, does not depend on the choice of $\rho$. An empty fibre gives $c_a=0_K$. A *solution for $\eta$* is a complete environment $\rho$ with $\rho|_{\mathrm{In}}=\eta$ such that, for every defined address $a$, $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined and equals $\rho(a)$.

<a id="prop-6-4"></a>**Proposition 6.4 (models are solutions).** $\mathrm{Models}(P,\eta)$ is exactly the set of solutions for $\eta$. No rank certificate is needed.

*Proof.* By Definition [4.11](04-denotational.md#def-4-11), $\rho\in\mathrm{Models}(P,\eta)$ iff $\rho|_{\mathrm{In}}=\eta$, $\rho\in\mathrm{AdmEnv}(P)$ and $\Phi_P(\rho)=\rho$. The operator $\Phi_P$ copies inputs (Definition [4.9](04-denotational.md#def-4-9)), so the equation $\Phi_P(\rho)=\rho$ says $\rho(a)=\mathrm{Collect}_P(\rho)(a)$ at every defined address $a$. Every occurrence lies in the fibre of its destination, so $\rho\in\mathrm{AdmEnv}(P)$ (Definition [4.4](04-denotational.md#def-4-4)) iff every $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined; and then $\mathrm{Collect}_P(\rho)(a)=c_a(\rho|_{\mathrm{Dep}(a)})$. $\square$

<a id="thm-6-5"></a>**Theorem 6.5 (recursion theorem).** Let $P$ have a rank certificate $r$ and let $\eta$ be an input. Define a set $D\subseteq\mathrm{Addr}_\Sigma$ and values $\rho^\ast(a)$ for $a\in D$ by recursion on $r$: an input address $a$ is in $D$ with $\rho^\ast(a)=\eta(a)$; a defined address $a$ is in $D$ when $\mathrm{Dep}(a)\subseteq D$ and $c_a(\rho^\ast|_{\mathrm{Dep}(a)})$ is defined, and then $\rho^\ast(a)$ is that value. Then:

1. if $D=\mathrm{Addr}_\Sigma$, then $\rho^\ast$ is a solution for $\eta$ and the only one, so $\mathrm{Models}(P,\eta)=\{\rho^\ast\}$;
2. if $D\ne\mathrm{Addr}_\Sigma$, there is no solution, so $\mathrm{Models}(P,\eta)=\varnothing$.

*Proof.* The recursion is legitimate because $b\in\mathrm{Dep}(a)$ implies $r(b)<r(a)$, so the values it needs are fixed before $\rho^\ast(a)$ is. Let $\rho$ be any solution. We show by induction on $r(a)$ that $a\in D$ and $\rho(a)=\rho^\ast(a)$. For an input address this is $\rho(a)=\eta(a)=\rho^\ast(a)$. For a defined address $a$, the induction hypothesis gives $\mathrm{Dep}(a)\subseteq D$ and $\rho=\rho^\ast$ on $\mathrm{Dep}(a)$. Since $\rho$ is a solution, $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined and equals $\rho(a)$; the argument is the same store as for $\rho^\ast$, so $c_a(\rho^\ast|_{\mathrm{Dep}(a)})$ is defined, $a\in D$, and $\rho^\ast(a)=\rho(a)$. Hence a solution forces $D=\mathrm{Addr}_\Sigma$ and $\rho=\rho^\ast$, which gives part 2 and uniqueness in part 1. Conversely, if $D=\mathrm{Addr}_\Sigma$, then $\rho^\ast$ satisfies the defining equation at every defined address, so it is a solution. The identification with $\mathrm{Models}$ is Proposition [6.4](#prop-6-4). $\square$

<a id="rem-6-6"></a>**Remark 6.6 (what the theorem is, and is not).** (a) It is the finite case of the slogan "a well-founded coalgebra is recursive": the only property of $\mathrm{Dep}$ used is the rank, as in Proposition [0.26](00-prerequisites.md#prop-0-26)(a). No general result about recursive coalgebras is claimed. (b) It does not say a ranked program has a model: part 2 can happen, and a ranked program can fail (Theorem [5.28](05-operational.md#thm-5-28)). In fact $D=\mathrm{Addr}_\Sigma$ is the denotational counterpart of "a maximal run succeeds", and the theorem is Theorem [5.28](05-operational.md#thm-5-28) without the machine. (c) A rank certificate is needed. The programs of Example [5.36](05-operational.md#ex-5-36) have cycles, and they have no model, one model and many models.

For `Scorer` the recursion runs through the ranks of Chapter 5: $r=0$ on the eight input addresses, $r(Z,j)=1$, $r(Y,j)=2$ and $r(L,())=3$. On $\eta_1$ it computes $Z=(0,4)$, $Y=(0,4)$ and $L=\log 4$, so $D$ is everything and $\mathrm{Models}(\text{Scorer},\eta_1)$ is a single environment. On $\eta_0$ it computes $Z=(1,0)$ and $Y=(1,0)$, and then $c_{(L,())}$ is applied to $Y[1]=0$, where $\log$ is undefined. So $(L,())\notin D$ and $\mathrm{Models}(\text{Scorer},\eta_0)=\varnothing$, as in Chapter 4.

*Why this matters for an agentic coder.* "Compute in rank order" is not a scheduling heuristic. It is the construction in the proof of Theorem 6.5, and the proof shows why the answer does not depend on which order refining the rank you pick. An implementation that evaluates a recurrence in time order is correct for that reason, and for no other.
