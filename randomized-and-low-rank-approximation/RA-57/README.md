# RA-57 — The Ramanujan lower bound for weighted clique sparsifiers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Allowing both edge weights and vertex degrees to vary removes the symmetry of regular expander bounds. A sharp obstruction would establish a universal accuracy limit for the simplest dense Laplacian.

## Problem statement

For fixed integer $`d`$, let $`e_d(n)`$ be the least relative Loewner error in approximating $`L_{K_n}`$ by a nonnegatively weighted graph on the same vertices with at most $`nd/2`$ edges. Is

```math
\liminf_{d\to\infty}\sqrt d\,\liminf_{n\to\infty} e_d(n)\ge2?
```

## Relevance

This asks whether unequal degrees and weights can beat the leading error of regular expanders.

## References and status check

Chen, Shi & Trevisan (2021 version), Conj. 1, after Srivastava & Trevisan. [*Cut Sparsification of the Clique Beyond the Ramanujan Bound: A Separation of Cut Versus Spectral Sparsification*](https://arxiv.org/abs/2008.05648).

**Editorial formulation.** There are results under extra restrictions. A smaller error for indicator vectors alone is possible and is the focus of the paper. The formulation takes the large-size limit first.

The lower bound is known for sparsifiers whose girth grows with graph order. The missing case permits many short cycles as well as unrestricted weights, as discussed in §1 of the cited paper.

## Solution claim — 2026-12-31

[Issue #522](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/522) by `magna2645` reports the following result and discloses AI assistance.

The bound holds without a girth or regularity assumption. The key is to discard a few vertices so that nearly all walk mass joins points at the full walk distance.

Suppose the bound fails. For some fixed $`0< c<2`$ and arbitrarily large $`d`$, there are arbitrarily large $`n`$ with a graph of error at most $`\eta=c/\sqrt d`$. Choose one such $`n>d^d`$ for each of these $`d`$. Take limits along this sequence with the positive integer $`k`$ fixed.

Let $`L`$ be the graph Laplacian and $`J=\mathbf1\mathbf1^\top/n`$. The relative Loewner bound against $`n(I-J)`$ gives

```math
M=I-L/n=J+E,\qquad \|E\|_2\le\eta,\qquad E\mathbf1=0.
```

Put $`A=M-\mathrm{diag}(M)`$, with the diagonal regarded as a matrix. Then $`A`$ is symmetric and entrywise nonnegative. With $`\alpha=\eta+1/n`$ and $`u=1+\alpha`$, its row sums are in $`[1-\alpha,u]`$ and $`\|A-J\|_2\le2\alpha`$. Write $`r_i`$ for the number of positive entries in row $`i`$ of $`A`$, so $`\sum_i r_i\le nd`$.

**1. Distances between endpoints.** Give each walk $`\pi=(i_0,\ldots,i_k)`$ on positive edges mass $`w(\pi)=n^{-1}\prod_{s=0}^{k-1}A_{i_s i_{s+1}}`$.

The total mass of these walks lies between $`(1-\alpha)^k`$ and $`u^k`$. By symmetry, the mass at any vertex $`i`$ at time $`s`$ is $`\frac1n(A^s\mathbf1)_i(A^{k-s}\mathbf1)_i\le u^k/n`$.

Keep $`U=\{i:r_i\le D\}`$, where $`D=d^{1+1/(2k)}`$. There are at most $`nd/D`$ discarded vertices, so walks visiting any of them have mass at most $`(k+1)u^k d/D=o(1)`$. Subscripts $`U`$ below denote principal submatrices of the original matrices. Distances are in the induced support graph on $`U`$.

Since $`A_U=(A-J)_U+J_U`$ and $`J_U`$ is positive semidefinite of rank at most one, all but at most one of the eigenvalues of $`A_U`$ lie in $`[-2\alpha,2\alpha]`$ by interlacing. The exceptional eigenvalue has magnitude at most $`u`$. There are at most $`nkD^{k-1}`$ ordered pairs at distance less than $`k`$. Cauchy–Schwarz therefore bounds the mass of walks staying in $`U`$ and ending at distance less than $`k`$ by

```math
\frac{\sqrt{nkD^{k-1}}}{n}\|A_U^k\|_F
\le \sqrt{kD^{k-1}}\left(\frac{u^k}{\sqrt n}+(2\alpha)^k\right)=o(1),
```

since $`D^{k-1}d^{-k}=d^{-(k+1)/(2k)}`$. Thus the set $`\mathcal P`$ of walks staying in $`U`$ with endpoints at distance exactly $`k`$ has mass $`W=1+o(1)`$.

**2. Using the average degree.** On $`\mathcal P`$ compare $`p=w/W`$ with simple random walk started uniformly on the original support graph,

```math
q(\pi)=\frac1n\prod_{s=0}^{k-1}r_{i_s}^{-1}.
```

We have $`\sum_{\mathcal P}q\le1`$ and, by the time marginal bound, $`\mathbb E_p r_{i_s}\le u^k d/W`$. Jensen's inequality gives

```math
\log\sum_{\mathcal P}p^2
\ge \mathbb E_p\log p
\ge \mathbb E_p\log q
\ge -\log n-k\log(u^k d/W).
```

Here we used $`\mathbb E_p\log(q/p)\le\log\sum_{\mathcal P}q`$. Consequently $`n\sum_{\mathcal P} w^2\ge \frac{W^{k+2}}{u^{k^2}d^k}`$.

**3. The constant.** Take the monic polynomial $`P(x)=2(\eta/2)^k T_k(x/\eta)`$, where $`T_k`$ is the Chebyshev polynomial of the first kind. At distance $`k`$ all lower powers vanish, and no diagonal step can occur in a walk of length $`k`$. Hence

```math
P(M_U)_{ij}=(A_U^k)_{ij}
=n\sum_{\pi\in\mathcal P:\ i_0=i,\ i_k=j}w(\pi)
\qquad (\mathrm{dist}_U(i,j)=k).
```

Since the walk masses are nonnegative, squaring each sum gives at least the sum of the squares. For the upper bound, $`M_U=J_U+E_U`$ has at most one eigenvalue outside $`[-\eta,\eta]`$, and $`\|M_U\|_2\le1`$. On $`[-1,1]`$ the polynomial is bounded uniformly in $`0<\eta\le1`$ for fixed $`k`$, since expansion of $`T_k`$ leaves only nonnegative powers of $`\eta`$. Thus

```math
\frac{W^{k+2}}{u^{k^2}d^k}
\le n\sum_{\mathcal P}w^2
\le \frac1n\|P(M_U)\|_F^2
\le 4(\eta/2)^{2k}+O_k(1/n).
```

Multiply by $`d^k`$ and pass to the limit. This gives $`1\le4(c/2)^{2k}`$ for every fixed $`k`$, a contradiction for sufficiently large $`k`$.
