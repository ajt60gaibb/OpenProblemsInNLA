# MI-42 — An exact finite formula for the graph Ky Fan gap

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every nonsquare integer $`k\ge2`$, determine

```math
\frac{1+\sqrt k}{2}-\lim_{n\to\infty}n^{-1}\max_A\sum_{j=1}^k s_j(A),
```

over zero-diagonal symmetric binary $`n\times n`$ matrices, with singular values decreasing.

**Source.** Lin (2026), Problem 7.1 and Prop. 2.8, sharp-gap specialization. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

## Proposed solution

Here is a finite formula that determines the gap as a real algebraic number for each $`k`$. The support bound is very large. Write $`S_k`$ for the sum of the first $`k`$ singular values, padding with zeros, and set

```math
d=1+k+\binom{k+1}{2},\qquad N=\binom{2d}{d}-1.
```

The answer is

```math
\frac{1+\sqrt{k}}2-
\max_{\substack{H=H^\top\in\{0,1\}^{N\times N}\\ v\ge0,\ v^\top v=1}}
 S_k(D_v H D_v),\qquad D_v=\mathrm{diag}(v).
```

The diagonal of $`H`$ is free. The [earlier strict-gap result](https://the-omega-institute.github.io/trureturing-mdbook/Problems/nikiforov-2015-ky-fan-asymptotic-gap.html) addresses positivity. The point here is a bound on the order needed to compute the value.

**Weighted formulation.** A simple graph gives such a weighted matrix of its own order with $`v_i=1/\sqrt n`$. Conversely, for any fixed finite $`H`$ and weights $`w_i=v_i^2`$, duplicate vertex $`i`$ into $`n_i`$ vertices with $`\sum n_i=n`$ and $`n_i/n\to w_i`$. Fill each block with $`H_{ij}`$. After division by $`n`$, restriction to normalized block indicators gives precisely the weighted matrix with weights $`n_i/n`$, and the orthogonal complement is killed. Erasing the diagonal changes $`S_k`$ by at most $`k/n`$. It remains to bound the support needed in the weighted problem.

**Compression.** Delete zero weights. For support larger than $`N`$, take orthonormal eigenvectors for the $`k`$ largest absolute eigenvalues as the columns of $`Q`$, with signs recorded in a diagonal matrix $`J`$ (either sign at zero). Write row $`i`$ as $`\sqrt{w_i}x_i^\top`$. Then

```math
\sum_iw_ix_ix_i^\top=I,\qquad
S_k(D_vHD_v)=\sum_{ij} w_iw_j H_{ij}x_i^\top Jx_j
\le E(w)=\sum_{ij}w_iw_j[x_i^\top Jx_j]_+ .
```

Conversely, for any weights retaining that second moment, take the binary mask of positive pairings. The corresponding trace against $`QJQ^\top`$, with $`Q`$ rebuilt from the new weights, equals $`E(w)`$ and is at most the Ky Fan sum by the trace inequality.

Color distinct pairs according as $`x_i^\top Jx_j>0`$ or not. Since the two-color Ramsey number $`R(d+1,d+1)\le\binom{2d}{d}`$ by the usual neighborhood recursion, there is a monochromatic set $`C`$ of size $`d+1`$. On $`C`$ choose a nonzero vector $`h`$ satisfying

```math
\sum h_i=0,\qquad\sum h_ix_i=0,\qquad\sum h_ix_ix_i^\top=0 .
```

There are at most $`d`$ linear constraints. Extend by zero and vary $`w(t)=w+th`$ over the closed interval of nonnegative weights. Both endpoints reduce the support. Terms outside $`C\times C`$ are affine in $`t`$. In the positive color the internal contribution is

```math
z^\top Jz+\sum_{i\in C}w_i(t)^2[-x_i^\top Jx_i]_+,\qquad
z=\sum_{i\in C}w_ix_i .
```

In the other color it is $`\sum_{i\in C}w_i(t)^2[x_i^\top Jx_i]_+`$. Both are convex, so at one endpoint $`E`$ does not decrease. Iterate, return to a binary mask and pad to $`N`$. Compactness now gives a maximum. The duplication argument realizes it in the limit.

**Exact evaluation.** Replace the Ky Fan sum by the maximum of $`\mathrm{tr}(JQ^\top D_vHD_vQ)`$ over $`Q^\top Q=I_k`$ and diagonal signs $`J`$. The constraints, including $`H_{ij}^2=H_{ij}`$, are polynomial. Eliminate the variables over the reals while retaining the value of the trace. The largest feasible endpoint is a real algebraic number specified by univariate root isolation. This uses only $`k`$ as input.
