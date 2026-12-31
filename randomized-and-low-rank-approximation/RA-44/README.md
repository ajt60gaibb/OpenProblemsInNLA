# RA-44 — Sparse one-sided embeddings between different norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Subspace embeddings  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Sparsifying heavy-tailed projections risks losing the uniform lower bound even when the chosen residual is well controlled. The two unequal quantifiers arise naturally in distributed regression.

## Problem statement

Fix $`1< q< p<2`$. Does an oblivious matrix $`T`$ with $`\widetilde O(d\,\mathop{\mathrm{poly}}\nolimits(1/\varepsilon))`$ rows and $`\widetilde O(\mathop{\mathrm{poly}}\nolimits(1/\varepsilon))`$ nonzeros per column exist such that for each $`d`$-space $`U\subseteq\mathbb R^n`$ and fixed $`u\in U`$, with probability $`0.9`$, $`\|Tv\|_q\ge(1-\varepsilon)\|v\|_p`$ for all $`v\in U`$ and $`\|Tu\|_q\le(1+\varepsilon)\|u\|_p`$?

## Relevance

Such a transform could remove a dimension factor from the cost of distributed regression.

## References and status check

Li, Lin & Woodruff (2023), p. 3 and Lemma 5.1. [arXiv 2307.05117](https://arxiv.org/abs/2307.05117).

**Editorial formulation.** Dense stable random variables suffice. The column budget formalizes the authors’ sparse embedding question. The dilation guarantee is only for one preassigned vector.

## Solution claim — 2026-12-31

[Issue #538](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/538) by `magna2645` reports the following result and discloses AI assistance.

The answer is negative. For fixed $`1 < q < p < 2`$ and $`0 < \varepsilon < 1`$, the worst-case column sparsity is at least $`\Omega(d^\alpha)`$ for some $`\alpha=\alpha(p,q,\varepsilon)>0`$. This holds for $`n=d`$ and $`U=\mathbb R^d`$, with no restriction on the number of output rows.

Suppose each column has at most $`s\ge 1`$ nonzeros. Choose disjoint groups $`I_j`$ of input coordinates, independently of the matrix, with

```math
t_j=|I_j|=(2s+1)^{j-1},\qquad 1\le j\le L.
```

We will get a contradiction if these groups fit in $`d`$ coordinates, for a constant $`L`$ chosen below.

**Rows first reached by a group.** Fix any $`T`$ satisfying $`\|Tz\|_q\ge(1-\varepsilon)\|z\|_p`$ for every $`z`$. Let $`J_j`$ be the rows touched by columns in $`I_j`$, let $`H_j`$ be the union of all earlier $`J_i`$, and put $`K_j=J_j\setminus H_j`$. The $`K_j`$ are disjoint. Since $`|H_j|\le s\sum_{i < j} t_i=(t_j-1)/2`$, the orthogonal projector $`P_j`$ onto the kernel of $`T_{H_j,I_j}`$ has rank at least $`t_j/2`$. An input supported on $`I_j`$ with entries $`P_jz`$ has output supported on $`K_j`$. Thus

```math
\|T_{K_j,I_j}P_jz\|_q\ge(1-\varepsilon)\|P_jz\|_p .
```

**One test vector independent of the embedding.** Set $`u_{I_j}=t_j^{-1/p}g_j`$ for independent standard Gaussian vectors $`g_j`$, and put zero elsewhere. Given $`P_jg_j`$, all the other contributions to $`(Tu)_{K_j}`$ have conditional mean zero, including that of $`(I-P_j)g_j`$. Jensen's inequality gives

```math
\mathbb E\|(Tu)_{K_j}\|_q^q\ge t_j^{-q/p}(1-\varepsilon)^q\mathbb E\|P_jg_j\|_p^q .
```

With $`a=\sqrt{2/\pi}`$ we have $`\mathbb E\|P_jg_j\|_1=a\sum_i\sqrt{(P_j)_{ii}}\ge a\,\mathrm{tr}(P_j)\ge at_j/2`$. Using $`\|z\|_p\ge t_j^{1/p-1}\|z\|_1`$ and Jensen again, the last display is at least $`c=((1-\varepsilon)a/2)^q`$. Summing over the disjoint rows gives

```math
X=\|Tu\|_q^q,\qquad \mathbb E X\ge cL,\qquad \mathbb E\|u\|_p^p\le L .
```

For a standard Gaussian scalar $`G`$, write $`m(b)=\mathbb E|G|^b`$. Convexity of $`\log m`$ implies $`m(2b)/m(b)^2`$ is increasing for $`b>0`$ by differentiation. Hence $`m(2q)/m(q)^2\le 3`$. Applying the $`L^2`$ triangle inequality to the terms $`|(Tu)_i|^q`$ gives $`\mathbb E X^2\le 3(\mathbb E X)^2`$, regardless of dependence. Paley–Zygmund and Markov yield

```math
\Pr(X\ge cL/10)\ge 0.27,\qquad \Pr(\|u\|_p^p>20L)\le 0.05 .
```

Choose $`L\ge 2`$ so that $`cL/10>(1+\varepsilon)^q(20L)^{q/p}`$, possible since $`q/p < 1`$. For each such $`T`$ the dilation bound fails with probability at least $`0.22`$ over $`u`$.

Finally the uniform lower bound must hold with probability at least $`0.9`$ over $`T`$. Drawing $`u`$ independently therefore gives dilation failure with probability at least $`0.9\cdot 0.22>0.1`$. But the failure probability for each fixed $`u`$ is at most $`0.1`$, so its average must be as well. Thus $`d < \sum_j t_j\le L(2s+1)^{L-1}`$, proving the claim with $`\alpha=1/(L-1)`$.
