# Chapter 6. Scans: recurrences as recursion schemes

**Summary.** A scan is a recurrence over a finite time axis. Chapters 4 and 5 already fix what it means (the unique model of its equations) and why running it works (a rank certificate). This chapter explains both as one recursion over the well-founded dependency coalgebra, and sorts recurrences into folds, bounded-window recurrences and course-of-values recurrences.

The semantic authority is the specification: the finite-history example is Section 11.4 (`papers/semantics/tensor_logic_semantics_part_i.md`) and Section 27.4, and the rank certificate is Section 23.4 (`papers/semantics/tensor_logic_semantics_part_iv.md`). The Lean counterpart of the rank certificate is `Ranks.lean` in `leanncd/LeanNCD/Semantics/` (Chapter 5, Section 8). Nothing in this chapter is a Lean theorem: the recursion theorem below is proved on paper, for finite programs only.

A word on honesty (CONVENTIONS Section 5). The names "fold" and "course-of-values recursion" are this course's reading of structures the specification already has. What is proved here is a statement about finite well-founded $\mathcal{P}_{\mathrm{fin}}$-coalgebras, by induction on a rank. It is not a general theory of recursive coalgebras.

We use [Chapter 0](00-prerequisites.md#5-algebras-and-coalgebras) for $F$-algebras and the initial algebra of $1\sqcup X$ (Definition [0.20](00-prerequisites.md#def-0-20), Proposition [0.21](00-prerequisites.md#prop-0-21), [Lambek's lemma](00-prerequisites.md#lem-0-lambek)), for the two kinds of recursion ([Two kinds of recursion](00-prerequisites.md#rem-0-recursion)), for coalgebras (Definition [0.22](00-prerequisites.md#def-0-22), Example [0.23](00-prerequisites.md#ex-0-23)) and for well-foundedness and measures (Definition [0.25](00-prerequisites.md#def-0-25), Proposition [0.26](00-prerequisites.md#prop-0-26)). From [Chapter 5](05-operational.md#8-ranks-and-progress) we use the dependency coalgebra and rank certificates (Definitions [5.24](05-operational.md#def-5-24) and [5.25](05-operational.md#def-5-25), Proposition [5.26](05-operational.md#prop-5-26)).

## 1. A recurrence program

[Chapter 1](01-tensor-logic.md#ex-1-5) introduced a finite history $H$ with an initial slice and a step. Write $H_l$ for the time slice $l$, so the three statements collect to $H_0=X+Z$ and $H_{l+1}=X+F(H_l)$. The program names $H$ on both sides, yet at the level of coordinates $H[\cdot,l+1]$ reads only earlier slices. That is what makes it a recurrence and not a cycle.

<a id="def-6-1"></a>**Definition 6.1 (scan program).** A *scan program* is a program $P$ together with a distinguished defined tensor $H$ whose last axis is a *time axis* $[N+1]$, such that

1. $P$ has a rank certificate (Definition [5.25](05-operational.md#def-5-25)), and
2. every dependency of $(H,(p,l))$ that lies in $H$ lies in an earlier slice: if $(H,(q,m))\in\mathrm{Dep}(H,(p,l))$ then $m<l$.

The *slice* $H_l$ is the set of addresses $\{(H,(p,l))\mid p\}$. Dependencies on other tensors are unrestricted. Condition 2 says the recurrence is strictly causal in time.

<a id="ex-6-2"></a>**Example 6.2 (Example 1.5 as a scan program).** With $d$ coordinates per slice, $\mathrm{Dep}(H,(i,0))=\{(X,i),(Z,i)\}$ and $\mathrm{Dep}(H,(i,l+1))=\{(X,i)\}\cup\{(H,(j,l))\mid j\in[d]\}$ (Example [5.35](05-operational.md#ex-5-35)). Every dependency inside $H$ goes from slice $l+1$ to slice $l$, so condition 2 holds, and $r(H,(i,l))=l+1$ with $r=0$ on $X$ and $Z$ is a rank certificate. For $d=1$, $N=2$, $X[0]=2$, $Z[0]=3$ and $F(h)[0]=2h[0]$ the history is $H=(5,12,26)$.

*Why this matters for an agentic coder.* A loop over time has a meaning that does not depend on how the loop is scheduled only because every read of $H$ goes strictly back in time. An edit that adds a read of the current or a later slice of $H$ by $H$ leaves the class of scan programs (Definition [6.1](#def-6-1), condition 2), and the time-order argument is gone. The program may still have a rank certificate (a reverse-time scan does) or not (two addresses of one slice reading each other does not), and that has to be checked again.

## 2. The dependency coalgebra is the recursion

[Chapter 5](05-operational.md#8-ranks-and-progress) made the dependency map a $\mathcal{P}_{\mathrm{fin}}$-coalgebra $\mathrm{Dep}:\mathrm{Addr}_\Sigma\to\mathcal{P}_{\mathrm{fin}}(\mathrm{Addr}_\Sigma)$ (Definition [0.22](00-prerequisites.md#def-0-22)) and showed that a rank certificate makes it well-founded (Proposition [5.26](05-operational.md#prop-5-26); Definition [0.25](00-prerequisites.md#def-0-25)). There it served to prove that the machine always makes progress. Here it serves a second purpose: well-foundedness is exactly what lets the equations be *solved by recursion*, one address at a time, from the addresses they depend on.

To say this precisely we need the equations in the form "the value at $a$ is computed from the values at $\mathrm{Dep}(a)$".

<a id="def-6-3"></a>**Definition 6.3 (local rule; solution).** Let $P$ be a program and $\eta\in\mathrm{Env}(\mathrm{In})$ an input. For a defined address $a$, the *local rule* at $a$ is the partial function
$$c_a:K^{\mathrm{Dep}(a)}\rightharpoonup K,\qquad c_a(\sigma)=\bigoplus_{(s,\nu)\in\mathcal{C}_P(a)}[\![E_s]\!]_{\rho,\nu}\ \text{ for any complete environment }\rho\text{ extending }\sigma,$$
undefined when some occurrence body in the fibre $\mathcal{C}_P(a)$ is undefined at $\rho$. This is the part of $\mathrm{Collect}_P(\rho)(a)$ that concerns the fibre of $a$ alone: $\mathrm{Collect}_P$ itself is defined only on $\mathrm{AdmEnv}(P)$, which asks every occurrence of $P$ to be defined, so it is not used here. The rule is well defined: every occurrence in $\mathcal{C}_P(a)$ reads only inside $\mathrm{Dep}(a)$ (Definition [5.24](05-operational.md#def-5-24)), so by read stability (Proposition [3.22](03-partiality.md#prop-3-22)) the result, including undefinedness, does not depend on the choice of $\rho$. An empty fibre gives $c_a=0_K$. A *solution for $\eta$* is a complete environment $\rho$ with $\rho|_{\mathrm{In}}=\eta$ such that, for every defined address $a$, $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined and equals $\rho(a)$.

<a id="prop-6-4"></a>**Proposition 6.4 (models are solutions).** $\mathrm{Models}(P,\eta)$ is exactly the set of solutions for $\eta$. No rank certificate is needed.

*Proof.* By Definition [4.11](04-denotational.md#def-4-11), $\rho\in\mathrm{Models}(P,\eta)$ iff $\rho|_{\mathrm{In}}=\eta$, $\rho\in\mathrm{AdmEnv}(P)$ and $\Phi_P(\rho)=\rho$. The operator $\Phi_P$ copies inputs (Definition [4.9](04-denotational.md#def-4-9)), so the equation $\Phi_P(\rho)=\rho$ says $\rho(a)=\mathrm{Collect}_P(\rho)(a)$ at every defined address $a$. Every occurrence lies in the fibre of its destination, so $\rho\in\mathrm{AdmEnv}(P)$ (Definition [4.4](04-denotational.md#def-4-4)) iff every $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined; and then $\mathrm{Collect}_P(\rho)(a)=c_a(\rho|_{\mathrm{Dep}(a)})$. $\square$

<a id="thm-6-5"></a>**Theorem 6.5 (recursion theorem).** Let $P$ have a rank certificate $r$ and let $\eta$ be an input. Define a set $\mathrm{Done}\subseteq\mathrm{Addr}_\Sigma$ and values $\rho^\ast(a)$ for $a\in \mathrm{Done}$ by recursion on $r$: an input address $a$ is in $\mathrm{Done}$ with $\rho^\ast(a)=\eta(a)$; a defined address $a$ is in $\mathrm{Done}$ when $\mathrm{Dep}(a)\subseteq \mathrm{Done}$ and $c_a(\rho^\ast|_{\mathrm{Dep}(a)})$ is defined, and then $\rho^\ast(a)$ is that value. Then:

1. if $\mathrm{Done}=\mathrm{Addr}_\Sigma$, then $\rho^\ast$ is a solution for $\eta$ and the only one, so $\mathrm{Models}(P,\eta)=\{\rho^\ast\}$;
2. if $\mathrm{Done}\ne\mathrm{Addr}_\Sigma$, there is no solution, so $\mathrm{Models}(P,\eta)=\varnothing$.

*Proof.* The recursion is legitimate because $b\in\mathrm{Dep}(a)$ implies $r(b)<r(a)$, so the values it needs are fixed before $\rho^\ast(a)$ is. Let $\rho$ be any solution. We show by induction on $r(a)$ that $a\in \mathrm{Done}$ and $\rho(a)=\rho^\ast(a)$. For an input address this is $\rho(a)=\eta(a)=\rho^\ast(a)$. For a defined address $a$, the induction hypothesis gives $\mathrm{Dep}(a)\subseteq \mathrm{Done}$ and $\rho=\rho^\ast$ on $\mathrm{Dep}(a)$. Since $\rho$ is a solution, $c_a(\rho|_{\mathrm{Dep}(a)})$ is defined and equals $\rho(a)$; the argument is the same store as for $\rho^\ast$, so $c_a(\rho^\ast|_{\mathrm{Dep}(a)})$ is defined, $a\in \mathrm{Done}$, and $\rho^\ast(a)=\rho(a)$. Hence a solution forces $\mathrm{Done}=\mathrm{Addr}_\Sigma$ and $\rho=\rho^\ast$, which gives part 2 and uniqueness in part 1. Conversely, if $\mathrm{Done}=\mathrm{Addr}_\Sigma$, then $\rho^\ast$ satisfies the defining equation at every defined address, so it is a solution. The identification with $\mathrm{Models}$ is Proposition [6.4](#prop-6-4). $\square$

<a id="rem-6-6"></a>**Remark 6.6 (what the theorem is, and is not).** (a) It is the finite case of the slogan "a well-founded coalgebra is recursive": the only property of $\mathrm{Dep}$ used is the rank, as in Proposition [0.26](00-prerequisites.md#prop-0-26)(a). No general result about recursive coalgebras is claimed. (b) It does not say a ranked program has a model: part 2 can happen, and a ranked program can fail (Theorem [5.28](05-operational.md#thm-5-28)). In fact $\mathrm{Done}=\mathrm{Addr}_\Sigma$ is the denotational counterpart of "a maximal run succeeds", and the theorem is Theorem [5.28](05-operational.md#thm-5-28) without the machine. (c) A rank certificate is needed. The programs of Example [5.36](05-operational.md#ex-5-36) have cycles, and they have no model, one model and many models.

For `Scorer` the recursion runs through the ranks of Chapter 5: $r=0$ on the eight input addresses, $r(Z,j)=1$, $r(Y,j)=2$ and $r(L,())=3$. On $\eta_1$ it computes $Z=(0,4)$, $Y=(0,4)$ and $L=\log 4$, so $\mathrm{Done}$ is everything and $\mathrm{Models}(\text{Scorer},\eta_1)$ is a single environment. On $\eta_0$ it computes $Z=(1,0)$ and $Y=(1,0)$, and then $c_{(L,())}$ is applied to $Y[1]=0$, where $\log$ is undefined. So $(L,())\notin \mathrm{Done}$ and $\mathrm{Models}(\text{Scorer},\eta_0)=\varnothing$, as in Chapter 4.

*Why this matters for an agentic coder.* "Compute in rank order" is not a scheduling heuristic. It is the construction in the proof of Theorem 6.5, and the proof shows why the answer does not depend on which order refining the rank you pick. An implementation that evaluates a recurrence in time order is correct for that reason, and for no other.

## 3. Folds

The simplest recurrences read only the previous slice. Their recursion is the one Chapter 0 already named: the unique map out of the initial algebra of $1\sqcup X$.

<a id="prop-6-7"></a>**Proposition 6.7 (the single-predecessor coalgebra).** Let $F(X)=1\sqcup X$ on $\mathbf{Set}$. The initial algebra $[0,\mathrm{succ}]:1\sqcup\mathbb{N}\to\mathbb{N}$ of Proposition [0.21](00-prerequisites.md#prop-0-21) is a bijection ([Lambek's lemma](00-prerequisites.md#lem-0-lambek), which we also check directly below), and its inverse
$$\gamma:\mathbb{N}\to1\sqcup\mathbb{N},\qquad\gamma(0)=\ast,\quad\gamma(n+1)=n,$$
is an $F$-coalgebra (Definition [0.22](00-prerequisites.md#def-0-22)). For an $F$-algebra $(A,\beta)$ with $\beta=[\beta_0,\beta_1]$, a function $h:\mathbb{N}\to A$ is an algebra morphism iff $h=\beta\circ F(h)\circ\gamma$, that is, iff $h(0)=\beta_0$ and $h(n+1)=\beta_1(h(n))$. In particular there is exactly one such $h$.

*Proof.* Every natural number is $0$ or a successor, and not both, and succ is injective, so $[0,\mathrm{succ}]$ is a bijection; $\gamma$ is its inverse. The morphism condition $h\circ[0,\mathrm{succ}]=\beta\circ F(h)$ is equivalent to $h=\beta\circ F(h)\circ\gamma$ by composing with $\gamma$, and componentwise it is the two displayed equations. These determine $h$ by induction on $n$. $\square$

Under the inclusion of $1\sqcup X$ into $\mathcal{P}_{\mathrm{fin}}(X)$ (send $\ast$ to $\varnothing$ and $x$ to $\{x\}$), $\gamma$ is the $\mathcal{P}_{\mathrm{fin}}$-coalgebra $n\mapsto\{n-1\}$ for $n>0$ and $0\mapsto\varnothing$. It is the "depends on the previous slice" coalgebra on the time axis.

<a id="thm-6-8"></a>**Theorem 6.8 (a single-read scan is a fold).** Let $(P,H)$ be a scan program with slice coordinate set $S$, let $A=K^S$, and let $\eta$ be an input. Suppose

1. every dependency of an address in slice $0$ lies in $\mathrm{In}$, and every dependency of an address in slice $l+1$ lies in $\mathrm{In}$ or in slice $l$;
2. the local rules are total and the same at every time: there are $\alpha_0\in A$ and a total $\alpha:A\to A$ such that, with the input part of the argument supplied by $\eta$, $c_{(H,(p,0))}=\alpha_0(p)$ and $c_{(H,(p,l+1))}$ applied to slice $l$ with value $h\in A$ is $\alpha(h)(p)$.

Let $h:\mathbb{N}\to A$ be the unique algebra morphism from $(\mathbb{N},[0,\mathrm{succ}])$ to $(A,[\alpha_0,\alpha])$ (Proposition [6.7](#prop-6-7)). Then $\rho^\ast(H,(p,l))=h(l)(p)$ for every $l\in[N+1]$ and $p\in S$, where $\rho^\ast$ is the recursion of Theorem [6.5](#thm-6-5).

*Proof.* By induction on $l$, following the recursion that defines $\rho^\ast$. In slice $0$ the dependencies are inputs, whose values are $\eta$, so $\rho^\ast(H,(p,0))=\alpha_0(p)=h(0)(p)$. If slice $l$ of $\rho^\ast$ is $h(l)$, then the dependencies of slice $l+1$ are inputs, with values $\eta$, and slice $l$, with value $h(l)$; totality of $\alpha$ puts slice $l+1$ in $\mathrm{Done}$ and gives $\rho^\ast(H,(p,l+1))=\alpha(h(l))(p)=h(l+1)(p)$. $\square$

<a id="ex-6-9"></a>**Example 6.9 (Example 1.5 is a fold).** Take $d=1$, so $A=K^{[1]}\cong\mathbb{R}$, with $\alpha_0=X+Z$ and $\alpha(h)=X+F(h)$. With $X[0]=2$, $Z[0]=3$, $F(h)=2h$ the fold gives $h(0)=5$, $h(1)=2+2\cdot5=12$ and $h(2)=2+2\cdot12=26$, so $H=(5,12,26)$, as in Chapter 1.

*Why this matters for an agentic coder.* A single-read recurrence needs state of one slice only: the fold carries $h(l)$ and nothing else. That is the semantic fact behind carrying one state tensor from step to step, and it is checkable from the dependency sets alone.

## 4. Windows and course-of-values recursion

Many recurrences read more than the previous slice. A causal attention head reads every earlier position; a three-tap filter reads three. The dependency structure on the time axis tells these apart. The statements are fixed and the extent $N$ of the time axis varies; a bound counts as a bound only if it does not depend on $N$.

<a id="def-6-10"></a>**Definition 6.10 (read set and read depth).** Let $(P,H)$ be a scan program and $Q$ a tensor with a time axis: $Q=H$ for the recurrence itself, or another tensor (an attention output, say) that reads $H$ as a cache. The *read set* of slice $l$ of $Q$ is $R(l)=\{m\mid\text{some address of slice }m\text{ of }H\text{ is a dependency of an address of slice }l\text{ of }Q\}$. For $Q=H$ every $m<l$ by Definition [6.1](#def-6-1); for $Q\ne H$ we only have $m\le l$, because a cache written at step $l$ may be read at step $l$. The reading is

- *single* if $R(l)\subseteq\{l-1\}$ for all $l$ and all $N$ (here $Q=H$);
- a *window* of width $w$ if $R(l)\subseteq\{m\mid l-w\le m\le l\}$ for all $l$ and all $N$, with $w$ independent of $N$ (single is $w=1$ with $Q=H$);
- *course-of-values* otherwise: no width independent of $N$ bounds it, as when $R(l)$ is every slice that exists so far.

The classification applies to scan programs, that is, to one time axis with consecutive indices. For $Q=H$ these read sets are the transitions of a $\mathcal{P}_{\mathrm{fin}}$-coalgebra on $[N+1]$, and sending an address of $H$ to its time coordinate is a lax morphism from the part of $\mathrm{Dep}$ inside $H$ into it (Definition [5.25](05-operational.md#def-5-25)). The single and window cases are the coalgebras $l\mapsto\{l-1\}$ and $l\mapsto\{l-w,\dots,l-1\}$; the general case is $(\mathbb{N},\mathrm{pred})$ with $\mathrm{pred}(n)=[n]$, the target of the measure in Remark [5.23](05-operational.md#rem-5-23).

<a id="ex-6-11"></a>**Example 6.11 (a prefix sum reads everything earlier).** With a guard (Example [1.4](01-tensor-logic.md#ex-1-4)) on the time index:

```text
C[l] = X[l]               # l in [N+1]
C[l] = C[m] where m < l   # l in [N+1], m in [N+1]
```

The second statement contracts $m$ over all earlier slices, so $R(l)=[l]$ for every $N$ and the read depth is course-of-values. With $N=3$ and $X=(1,1,1,1)$, $C_l=X_l+\sum_{m<l}C_m$ gives $C=(1,2,4,8)$. A causal attention head has the same shape with $Q$ the attention output and $H$ the key and value caches: position $l$ reads positions $m\le l$, so $R(l)=[l+1]$.

<a id="ex-6-12"></a>**Example 6.12 (a window of two).**

```text
W[l]   = X[l]     # l in [4]
W[l+1] = W[l]     # l in [3]
W[l+2] = W[l]     # l in [2]
```

Here $R(l)\subseteq\{l-2,l-1\}$ for every $N$, so the read depth is a window with $w=2$. With $X=(1,1,1,1)$ the recurrence $W_l=X_l+W_{l-1}+W_{l-2}$ (terms with a negative index are absent) gives $W=(1,2,4,7)$. Compare Example [6.11](#ex-6-11), which agrees up to $l=2$ and then diverges: the window forgets $W_0$ at $l=3$.

The recursion theorem is stated for finite programs. For the time axis alone, the course-of-values case is the instance for the coalgebra $(\mathbb{N},\mathrm{pred})$.

<a id="prop-6-13"></a>**Proposition 6.13 (course-of-values recursion).** Let $g_n:K^{[n]}\to K$ be a function for each $n\in\mathbb{N}$. There is exactly one $f:\mathbb{N}\to K$ with $f(n)=g_n(f|_{[n]})$ for all $n$.

*Proof.* The coalgebra $(\mathbb{N},\mathrm{pred})$ is well-founded, by the measure $\mu(n)=n$ (Proposition [0.26](00-prerequisites.md#prop-0-26)(a)). For each $N$, restrict to the finite coalgebra on $[N+1]$ with local rules $g_n$ and apply the argument of Theorem [6.5](#thm-6-5), which uses only the coalgebra, the local rules and a rank, here $r(n)=n$; all rules are total, so $\mathrm{Done}=[N+1]$ and there is exactly one solution $f_N$. By uniqueness $f_{N+1}$ restricts to $f_N$, so the $f_N$ fit together into a unique $f$. $\square$

This is *course-of-values recursion* (in the recursion-scheme literature, a histomorphism): the value at $n$ may use the whole history below it. Proposition [6.7](#prop-6-7) is the case where $g_n$ looks only at $f(n-1)$. The fold, the window and the full history are three sizes of the same scheme, and Theorem [6.5](#thm-6-5) is the single statement behind all of them.

*Why this matters for an agentic coder.* The read depth says how much history an implementation must keep. A fold keeps one slice, a window of width $w$ keeps $w$ slices, and a course-of-values recurrence such as attention keeps the whole history (a KV cache). Choosing a bounded buffer for a program whose read depth is unbounded is a semantic error, not an optimization.

## 5. Iteration, and when it is safe

Chapter 0 warned that taking all fixed points involves no order and no iteration from a starting point ([Chapter 0, Section 7](00-prerequisites.md#7-equalizers-and-fixed-points)), and Chapter 4 showed why: $\Phi_P$ is not an endomap, so "iterate $\Phi_P$" is not even well typed (Example [4.10](04-denotational.md#ex-4-10)). For a ranked program the recursion of Theorem [6.5](#thm-6-5) gives a case where iteration is safe, and says how long it takes.

Let $\Lambda(a)=0$ for an input address and $\Lambda(a)=1+\max\{\Lambda(b)\mid b\in\mathrm{Dep}(a)\}$ for a defined address, with the maximum of the empty set $0$. Let $\Lambda=\max_a \Lambda(a)$, the number of defined addresses in the longest dependency chain. A rank certificate gives $r(a)\ge \Lambda(a)-1$ (a defined address with no dependencies has $\Lambda=1$ and may have $r=0$), so $\Lambda\le\max r+1$.

<a id="thm-6-14"></a>**Theorem 6.14 (iteration reaches the model in $\Lambda$ steps).** Let $P$ have a rank certificate, let $\eta$ be an input, and let $\rho_0\in\mathrm{AdmEnv}(P)$ extend $\eta$. Put $\rho_{k+1}=\Phi_P(\rho_k)$, which is defined while $\rho_k\in\mathrm{AdmEnv}(P)$. If $\rho_0,\dots,\rho_{\Lambda-1}\in\mathrm{AdmEnv}(P)$, then $\mathrm{Models}(P,\eta)=\{\rho_\Lambda\}$. In particular $\rho_\Lambda$ does not depend on $\rho_0$.

*Proof.* Let $\mathrm{Done}$ and $\rho^\ast$ be as in Theorem [6.5](#thm-6-5). We show by induction on $k\le \Lambda$ that every address $a$ with $\Lambda(a)\le k$ is in $\mathrm{Done}$ and has $\rho_k(a)=\rho^\ast(a)$. For $k=0$ these are the input addresses, where $\rho_0(a)=\eta(a)=\rho^\ast(a)$. For the step, take $a$ with $\Lambda(a)\le k+1$. If $a$ is an input, $\Phi_P$ copies it. If $a$ is defined, every $b\in\mathrm{Dep}(a)$ has $\Lambda(b)\le k$, so by the hypothesis $b\in \mathrm{Done}$ and $\rho_k=\rho^\ast$ on $\mathrm{Dep}(a)$. Since $\rho_k\in\mathrm{AdmEnv}(P)$, the rule $c_a$ is defined on $\rho_k|_{\mathrm{Dep}(a)}=\rho^\ast|_{\mathrm{Dep}(a)}$, so $a\in \mathrm{Done}$, and $\rho_{k+1}(a)=c_a(\rho_k|_{\mathrm{Dep}(a)})=\rho^\ast(a)$. At $k=\Lambda$ every address is covered, so $\mathrm{Done}=\mathrm{Addr}_\Sigma$ and $\rho_\Lambda=\rho^\ast$, and Theorem [6.5](#thm-6-5)(1) gives $\mathrm{Models}(P,\eta)=\{\rho^\ast\}$. $\square$

**Nothing is claimed when an iterate leaves $\mathrm{AdmEnv}(P)$.** A bad starting point can make a body undefined even though a model exists, so leaving $\mathrm{AdmEnv}(P)$ says nothing about models.

<a id="ex-6-15"></a>**Example 6.15 (iteration on Example 1.5, and where it fails).** (a) Take $d=1$, $N=2$, $X[0]=2$, $Z[0]=3$, $F(h)=2h$. The addresses $H_0,H_1,H_2$ form the longest chain of defined addresses, so $\Lambda=3$. From the zero start, the history $\rho_k|_H$ is
$$k=0:\ (0,0,0),\qquad k=1:\ (5,2,2),\qquad k=2:\ (5,12,6),\qquad k=3:\ (5,12,26).$$
Two applications are not enough, three are: $\Lambda-1$ steps can leave the last slice wrong, as here. (b) Without a rank certificate, iteration does not find the models of Example [5.36](05-operational.md#ex-5-36). For $T=X+2T$ with $X=3$ the rule is $t\mapsto3+2t$: from $0$ it gives $0,3,9,21,\dots$ and never settles, and only the start $-3$, which is the model, is stationary. For $T=T$ every start is stationary, because every real is a model. For $T=T+1$ the iterates $0,1,2,3,\dots$ never settle, because there is no model. (c) An iterate can leave $\mathrm{AdmEnv}(P)$ although a model exists. Replace $F$ by $F(h)=2h$ for $h\ne2$ and undefined at $h=2$. The model is still $(5,12,26)$, since $F$ is evaluated only at $5$ and $12$. The zero start is admissible and $\rho_1|_H=(5,2,2)$, but $\rho_1\notin\mathrm{AdmEnv}(P)$ because the step at slice $2$ evaluates $F(2)$, so $\rho_2=\Phi_P(\rho_1)$ is not defined and Theorem [6.14](#thm-6-14) says nothing.

<a id="rem-6-16"></a>**Remark 6.16 (against Chapter 0's warning, and with it).** The theorem does not contradict "no iteration from a starting point". The semantics is still the set of all fixed points; iteration is a *consequence* of uniqueness for ranked programs, not a definition. What the rank certificate buys is that $\Phi_P^\Lambda$ forgets its start, so one run from any admissible start finds the unique model, when the iterates stay admissible. Without a rank, Example [6.15](#ex-6-15)(b) shows all three behaviours: no model, one, and many.

*Why this matters for an agentic coder.* "Repeat until nothing changes" is a correct implementation of a recurrence only for a ranked program, and only if each iterate stays admissible. The count $\Lambda$ is known in advance from the dependency sets: no convergence test is needed, and passes beyond $\Lambda$ change nothing.

## 6. Five routes, one answer

<a id="ex-6-17"></a>**Example 6.17 (Example 1.5 by every route).** For $d=1$, $N=2$, $X[0]=2$, $Z[0]=3$ and $F(h)=2h$ the following all give $H=(5,12,26)$.

| Route | Statement | Result |
| --- | --- | --- |
| Recursion over the dependency coalgebra | Theorem [6.5](#thm-6-5), rank order $r(H,(0,l))=l+1$ | $(5,12,26)$ |
| Fold over the initial algebra | Theorem [6.8](#thm-6-8), Example [6.9](#ex-6-9) | $(5,12,26)$ |
| Iteration of $\Phi_P$ from the zero start | Theorem [6.14](#thm-6-14), $k=\Lambda=3$, Example [6.15](#ex-6-15)(a) | $(5,12,26)$ |
| The unique model | Proposition [6.4](#prop-6-4), Proposition [4.12](04-denotational.md#prop-4-12) | $\mathrm{Models}=\{\rho^\ast\}$ with $H=(5,12,26)$ |
| The machine | Example [5.35](05-operational.md#ex-5-35): six CONTRIBUTE and three PUBLISH steps, the measure $\mu$ running from $9$ to $0$ | $H[0,0]=5$, $H[0,1]=12$, $H[0,2]=26$ |

They agree because Proposition [6.4](#prop-6-4) identifies models with solutions, Theorem [6.5](#thm-6-5) says the solution is unique and is the recursion, the fold and the iteration are instances of it (Theorems [6.8](#thm-6-8) and [6.14](#thm-6-14)), and Theorem [5.28](05-operational.md#thm-5-28) says every maximal run of the machine returns it.

## 7. Partiality

Chapter 3 made bodies partial, as partial functions $\mathbf{Pfn}=\mathrm{Kl}(\mathrm{Option})$ (Definition [0.15](00-prerequisites.md#def-0-15), Proposition [0.16](00-prerequisites.md#prop-0-16)). In the recursion this shows up as $a\notin \mathrm{Done}$.

<a id="prop-6-18"></a>**Proposition 6.18 (an undefined address makes every reader of it undefined).** In the recursion of Theorem [6.5](#thm-6-5), if $a\notin \mathrm{Done}$ and $a\in\mathrm{Dep}(a')$ then $a'\notin \mathrm{Done}$. Consequently, in a scan program, once an address of slice $l$ is outside $\mathrm{Done}$, every address that reads it is outside $\mathrm{Done}$, no later slice is computed from "the slice without it", and $\mathrm{Models}(P,\eta)=\varnothing$.

*Proof.* A defined address enters $\mathrm{Done}$ only when $\mathrm{Dep}(a')\subseteq \mathrm{Done}$. The last claim is Theorem [6.5](#thm-6-5)(2). $\square$

This is strictness (CONVENTIONS fact 4) at the level of slices: a tabulation over a slice is undefined when one component is (strict pairing, Definition [3.5](03-partiality.md#def-3-5), and `sequence`, Proposition [3.9](03-partiality.md#prop-3-9)). The recursion has no way to skip an undefined slice.

<a id="ex-6-19"></a>**Example 6.19 (a step that fails).** Take $d=1$, $N=2$, $X[0]=2$, $Z[0]=3$ and $F(h)=1/(h-5)$, undefined at $h=5$. Then $H_0=5$, and the step at slice $1$ evaluates $F(5)$, which is undefined. So $(H,(0,1))\notin \mathrm{Done}$, hence $(H,(0,2))\notin \mathrm{Done}$ by Proposition [6.18](#prop-6-18), and $\mathrm{Models}(P,\eta)=\varnothing$. Slice $2$ is not computed from slice $0$.

*Why this matters for an agentic coder.* A scan that hits one undefined step has no result, not a result with a gap. An implementation that "keeps going" past an undefined slice, or fills it with a default, is not implementing this semantics.

## 8. Why this matters for an agentic coder

- **The time loop is correct because of the rank, not because of text order.** Running slices $0,1,\dots,N$ in order is a valid schedule because every read of $H$ goes strictly back in time (Definition [6.1](#def-6-1)). Reordering statements in the source does not change the meaning; adding a read of the current or a later slice of $H$ by $H$ leaves the scan programs, and whether a rank certificate survives must be checked again. Without one, Proposition [6.4](#prop-6-4) still says what the models are, but Theorem [6.5](#thm-6-5) no longer gives uniqueness. With one, uniqueness holds but existence still does not (Remark [6.6](#rem-6-6)(b)).
- **The read sets say which slices must be kept.** A window of width $w$ reads only the last $w$ slices, so the semantics does not need more than a buffer of $w$ slices of $H$ (and in general no fewer). This is sound only because the width does not depend on $N$; for a course-of-values recurrence, such as an attention head reading its key and value caches, the whole history is read. Whether a given implementation can drop slices is a separate argument (Chapter 8).
- **Do not claim "iterate until stable" for unranked programs.** Theorem [6.14](#thm-6-14) needs a rank certificate and admissible iterates. Without a rank, Example [6.15](#ex-6-15)(b) shows programs with no model (the iteration never settles), with one model (it settles only from the model itself) and with many (every start is stationary).
- **An undefined step is a failure of the whole scan.** Proposition [6.18](#prop-6-18): never default it, skip it, or continue to later slices.

**Where this is used in the course.** [Chapter 8](08-outlook.md) takes the recursion of this chapter as what a compiled scan must refine: the compiled form carries state from one step to the next, and the section on [compiled scans](08-outlook.md#compiled-scans) treats this chapter's meaning as the specification that the compiled form refines. [Chapter 5](05-operational.md#ex-5-35) is the machine-level view of the same example: Example [5.35](05-operational.md#ex-5-35) is the run that Example [6.17](#ex-6-17) checks against the recursion.

## 9. What this chapter did not do

- **No compiled scans.** What a compiled scan guarantees, and what evidence supports it, is the subject of Chapter 8. This chapter fixes only the meaning that compilation refines.
- **No multi-axis or strided scans.** There is one time axis and unit steps. A scan over several axes or with a stride has a different dependency shape; it is an extension, not a consequence of Theorem [6.5](#thm-6-5).
- **No unranked recurrences.** Without a rank certificate the recursion is not defined; Chapter 4 and Example [6.15](#ex-6-15)(b) are all this course says about them.
- **No general recursive coalgebras.** Theorem [6.5](#thm-6-5) is about finite well-founded $\mathcal{P}_{\mathrm{fin}}$-coalgebras with a rank. The categorical notion of a recursive coalgebra, and the generalization of folds to arbitrary functors, is not developed.
- **No Lean proof of the recursion theorem.** The only Lean touchpoint is the rank certificate, `RankCertificate` in `Ranks.lean` (`leanncd/LeanNCD/Semantics/`), and the progress theorems built on it in `Progress.lean`. Theorems [6.5](#thm-6-5), [6.8](#thm-6-8) and [6.14](#thm-6-14) are paper proofs.

## Exercises

1. **A small fold.** For $d=1$, $N=3$, $X=1$, $Z=0$ and $F(h)=h+1$ (so $H_0=X+Z$ and $H_{l+1}=X+F(H_l)$), compute $H$ by the fold of Example [6.9](#ex-6-9). Compute $\Lambda$ and check that Theorem [6.14](#thm-6-14) gives $H$ after exactly $\Lambda$ applications of $\Phi_P$ from the zero start.

2. **Read depth.** Classify the read depth (single, window, or course-of-values; Definition [6.10](#def-6-10)) of (a) a causal attention recurrence in which position $l$ reads the keys and values of every position $m<l$, and (b) a recurrence $H_l$ that reads $H_{l-1}$, $H_{l-2}$ and $H_{l-3}$. In each case say how many slices a faithful implementation must retain.

3. **No model, one model, many models.** Adapt Example [6.15](#ex-6-15)(b): give a program with no rank certificate that has (a) no model, (b) exactly one model, (c) more than one model. For each, say which hypothesis of Theorem [6.5](#thm-6-5) fails and what $\Phi_P$ does to the zero start.

4. **The zero start can be wrong after $\Lambda-1$ steps.** Choose a scan program and an input and compute $\rho_k|_H$ for $k=0,\dots,\Lambda$ from the zero start, showing $\rho_{\Lambda-1}\ne\rho_\Lambda$. Then change the program so that an iterate leaves $\mathrm{AdmEnv}(P)$ (as in Example [6.15](#ex-6-15)(c)) and say what Theorem [6.14](#thm-6-14) still says.

5. $^\ast$ **Course-of-values from the recursion theorem.** Prove Proposition [6.13](#prop-6-13) in detail from Theorem [6.5](#thm-6-5): construct the finite coalgebras on $[N+1]$, check the rank and local rules, and prove the restriction maps $f_{N+1}\mapsto f_N$ are compatible. Explain why $g_n$ being total matters.

6. $^\ast$ **A body with a pole.** Let $F(h)=1/(h-c)$ in Example [6.2](#ex-6-2) with $d=1$, $N$ arbitrary and $X=2$, $Z=3$. For which $c\in\mathbb{Q}$ is $\mathrm{Models}(P,\eta)$ empty? Use Proposition [6.18](#prop-6-18) to show that the answer is determined by whether some $H_l=c$ with $l<N$ (the first such slice is where the model is lost), and say what a compiled implementation that returned a finite value at the later slices would have to be doing.
