# RA-26 — Best prescribed-pattern approximation in operator norm

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** The spectral residual couples rows that can be fitted independently under a Frobenius objective. Query bounds would quantify the cost of seeking uniform accuracy over possible right-hand sides.

## Problem statement

Fix $`0<\varepsilon<1`$. For masks on real $`n\times n`$ matrices with at most $`s`$ allowed positions per row, determine up to logarithms the worst number of adaptive forward products $`Ax`$ needed to output a supported $`B`$ satisfying

```math
\|A-B\|_2\le(1+\varepsilon)\min_{C\text{ supported}}\|A-C\|_2
```

with probability $`0.9`$ for each $`A`$.

## Relevance

The optimal coefficients need not equal the corresponding entries of $`A`$. This affects preconditioner design.

## References and status check

Amsel et al. (2024), §6, second question. [*Fixed-sparsity matrix approximation from matrix-vector products*](https://arxiv.org/abs/2402.09379).

**Editorial formulation.** The source addresses Frobenius error. The more recent pattern-dependent bounds in [arXiv 2606.12179](https://arxiv.org/abs/2606.12179) use two-sided queries and Frobenius loss. The minimax formulation makes the spectral question precise.

## Solution claim — 2026-12-31

[Issue #537](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/537) by `magna2645` reports the following result and discloses AI assistance.

For each fixed $`0 < \varepsilon < 1`$ the worst-case query complexity is $`\Theta_\varepsilon(n)`$ for every $`s\ge 1`$. The lower bound holds for rank-one inputs and a diagonal mask. The restriction to forward products matters here.

For the upper bound, query all coordinate vectors and minimize the spectral residual on the given support. The minimum is attained since the sublevel sets are compact. For $`s=0`$ one can simply return zero.

**A successful fit estimates a hidden sign vector.** Put $`t=1-\varepsilon`$, $`\sigma=t/64`$ and $`u=\mathbf 1/\sqrt n`$. Let $`x`$ have independent uniform entries in $`\{\pm 1/\sqrt n\}`$ and let $`g`$ be an independent standard Gaussian vector. Draw a single input

```math
v=x+\sigma g/\sqrt n,\qquad A=uv^\top .
```

All products are exact. In particular, the same $`g`$ is used throughout.

For the orthogonal diagonal matrix $`D=\sqrt n\,\mathrm{diag}(x)`$ we have $`ux^\top=uu^\top D`$, so $`\|ux^\top-D/2\|_2=1/2`$. On the event $`\|g\|\le 4\sqrt n`$, of probability at least $`15/16`$, the optimal diagonal fit thus has error at most $`1/2+4\sigma`$. Whenever the algorithm also succeeds, $`\widehat x=B^\top u`$ satisfies

```math
\|x-\widehat x\|\le 4\sigma+(1+\varepsilon)(1/2+4\sigma)
\le 1-t/4=:r.
```

This happens with probability at least $`0.9-1/16>0.8`$.

For any fixed $`y`$, the event $`\|x-y\|\le r`$ requires $`y\ne 0`$ and

```math
x^\top y/\|y\|\ge (1+\|y\|^2-r^2)/(2\|y\|)\ge\sqrt{1-r^2}\ge\sqrt{t/4}.
```

By Hoeffding's inequality its probability is at most $`\exp(-nt/8)`$. This bound also holds under the product of the marginals of $`x`$ and $`\widehat x`$. Applying data processing for relative entropy to the indicator of success gives, in nats,

```math
I(x;\widehat x)\ge 0.8\,nt/8-\log 2.
```

**Information in the products.** Each product reveals just a linear measurement of $`v`$. We can orthogonalize the queries against previous directions, since the subtracted measurements are already known. Normalize and pad with unused directions if necessary to obtain $`q\le n`$ orthonormal directions $`a_i`$. Write $`Y_i=a_i^\top v`$ and let $`P_i`$ consist of the random seed and all earlier responses.

Conditional on $`x,P_i`$, the direction $`a_i`$ is fixed and $`Y_i`$ is Gaussian with mean $`a_i^\top x`$ and variance $`\sigma^2/n`$. Indeed, given $`x`$, each response fixes one more coordinate of $`g`$ and leaves a standard Gaussian on the remaining orthogonal complement, inductively. The Gaussian entropy bound and Jensen's inequality therefore give

```math
\begin{aligned}
I(x;\widehat x)&\le\sum_{i=1}^q I(x;Y_i\mid P_i)\\
&\le \frac12\sum_{i=1}^q\log\left(1+\frac n{\sigma^2}\mathbb E[(a_i^\top x)^2]\right)\\
&\le\frac q2\log\left(1+\frac n{q\sigma^2}\right).
\end{aligned}
```

The last step uses $`\sum_i(a_i^\top x)^2\le 1`$ on every run. For fixed $`t>0`$ this upper bound is $`o(n)`$ along any subsequence with $`q/n\to 0`$, contradicting the lower bound. A transpose product would reveal $`v=A^\top u`$ immediately.
