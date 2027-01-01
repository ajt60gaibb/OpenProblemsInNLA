# RA-27 — A Gaussian mean projector bound independent of conditioning

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Relative control in nearly invisible singular directions requires sharp tail estimates even when the leading spectrum is benign. Such control would simplify the analysis of randomized projectors and iterative solvers.

## Problem statement

For a full column rank real $`A`$ let $`P_j`$ project onto the row space of $`G_j A`$ with $`G_j`$ a standard Gaussian matrix of $`j`$ rows, $`P_0=0`$. Put $`r=\|A\|_F^2/\|A\|_2^2`$, $`\gamma=k/\mathbb E\|A(I-P_{k-1})\|_F^2`$ and $`M=\gamma A^\top A(I+\gamma A^\top A)^{-1}`$. If $`r\ge Ck`$, must

```math
(1-c/\sqrt r)M\preceq\mathbb E P_k\preceq(1+c/\sqrt r)M
```

hold for absolute $`C,c`$ regardless of $`\kappa_2(A)`$?

## Relevance

This asks whether Gaussian range sketches have predictable behavior even on arbitrarily weak singular directions.

## References and status check

Dereziński & Rebrova (2023 version), Thm. 3.8 and concluding conjecture. [*Sharp Analysis of Sketch-and-Project Methods via a Connection to Randomized Singular Value Decomposition*](https://arxiv.org/abs/2208.09585).

**Editorial formulation.** The full-spectrum theorem additionally requires $`r`$ to dominate $`\log\kappa_2(A)`$. The Gaussian minimum-eigenvalue estimate in Thm. 3.1 is one-sided. This is a specific Gaussian version of the proposed relaxation.

The existing two-sided result covers the regime where the stable rank also dominates the logarithm of the condition number. The issue is uniformity as the smallest singular value tends to zero.

## Solution claim — 2026-12-31

[Issue #539](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/539) by `magna2645` reports the following result and discloses AI assistance.

For $`k\ge 1`$ and $`r\ge 8k`$, the following bounds hold for the matrix $`M`$ in the question.

```math
(1-3/r)M\preceq\mathbb E P_k\preceq(1+8/r)M .
```

The key is a size-biased chi-square identity that keeps the small eigenvalue outside the expectation.

Normalize $`\|A\|_2=1`$, which leaves both sides unchanged. In the right singular basis write $`A^\top A=\Lambda=\mathrm{diag}(\lambda_i)`$, so $`0 < \lambda_i\le 1`$ and $`\sum_i\lambda_i=r`$. The sketched matrix in this basis has independent columns $`\sqrt{\lambda_i}g_i`$ with standard Gaussian $`g_i`$. Column sign symmetry makes $`\mathbb E P_k`$ diagonal. Put

```math
\mu=\mathbb E\,\mathrm{tr}(\Lambda(I-P_{k-1})),\qquad
M_{ii}=\frac{k\lambda_i}{\mu+k\lambda_i}.
```

In particular $`r-k+1\le\mu\le r`$.

**Deleting a column.** Fix $`i`$, abbreviate $`\lambda=\lambda_i`$, and let $`W=\sum_{j\ne i}\lambda_jg_jg_j^\top`$ for the sketch with $`k`$ rows. This is invertible almost surely since there are at least $`8k`$ columns before deletion. By the rank-one inverse formula

```math
(P_k)_{ii}=\frac{\lambda g_i^\top W^{-1}g_i}{1+\lambda g_i^\top W^{-1}g_i}.
```

Independence and orthogonal invariance give $`g_i^\top W^{-1}g_i`$ the law of $`X/R`$, where $`X\sim\chi_k^2`$ is independent of $`R=1/(W^{-1})_{11}`$. Write $`\Lambda_-`$ for the diagonal matrix with coordinate $`i`$ deleted. Let $`P_-`$ project onto the span of the last $`k-1`$ rows after deletion. The Schur complement of the lower right block of $`W`$ gives

```math
R=z^\top\Lambda_-^{1/2}(I-P_-)\Lambda_-^{1/2}z,\qquad
\tau=\mathbb E[R\mid P_-]=\mathrm{tr}(\Lambda_-(I-P_-))
```

with $`z`$ standard Gaussian independent of $`P_-`$, taking $`P_-=0`$ for $`k=1`$. Multiplying the density of $`X`$ by $`x/k`$ gives the density of $`X'\sim\chi^2_{k+2}`$. Taking $`X'`$ independent of the sketch, we obtain

```math
\mathbb E(P_k)_{ii}=k\lambda\,\mathbb E[(R+\lambda X')^{-1}].
```

**Controlling the trace.** Restore the deleted coordinate to the last $`k-1`$ rows to obtain a coupled $`P_{k-1}`$. Adjoining $`e_i`$ to their span gives exactly the orthogonal sum of the zero-padded range of $`P_-`$ and the line through $`e_i`$. This increases the projected trace against $`\Lambda`$ by at most one. Thus

```math
\tau\ge r-k,\qquad \mu-1\le\mathbb E\tau\le\mu .
```

Resampling any one of the $`k-1`$ rows changes $`\tau`$ by at most one, since each possible row adds a weighted trace in $`[0,1]`$ to the common span. Efron–Stein gives $`\mathrm{Var}(\tau)\le(k-1)/2`$.

**Bounding the reciprocal.** Put $`a=\mu+k\lambda\ge 7r/8`$. Jensen gives $`\mathbb E[(R+\lambda X')^{-1}]\ge 1/(a+2)\ge (1-3/r)/a`$.

For the upper bound, the eigenvalues $`b_j`$ of the quadratic form for $`R`$ lie in $`[0,1]`$ and sum to $`\tau`$. By concavity, $`\log(1+2tb)\ge b\log(1+2t)`$ for $`0\le b\le 1`$ and $`t\ge 0`$. Hence

```math
\begin{aligned}
\mathbb E[e^{-t(R+\lambda X')}\mid P_-]
&=\prod_j(1+2tb_j)^{-1/2}(1+2t\lambda)^{-(k+2)/2}\\
&\le (1+2t)^{-(\tau+(k+2)\lambda)/2}.
\end{aligned}
```

Integrating over $`t\ge 0`$ bounds the conditional reciprocal mean by $`1/h`$, where $`h=\tau+(k+2)\lambda-2\ge r/2`$ and $`\bar h=\mathbb E h\ge a-3`$. Expanding exactly,

```math
\frac1h=\frac1{\bar h}-\frac{h-\bar h}{\bar h^2}+\frac{(h-\bar h)^2}{h\bar h^2}.
```

Taking expectations and using the variance bound yields

```math
a\,\mathbb E[1/h]\le\frac a{\bar h}\left(1+\frac{k-1}{r\bar h}\right)
\le(1+6/r)(1+1/(4r))\le 1+8/r .
```

Multiplying the two reciprocal estimates by $`k\lambda`$ proves the asserted comparison in every coordinate.
