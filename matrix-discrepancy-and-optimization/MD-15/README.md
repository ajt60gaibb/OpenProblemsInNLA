# MD-15 — Is inverse-square accuracy necessary for Random Osborne?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix balancing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A slow family must keep the aggregate row imbalance high through many random local corrections. A matching lower bound would identify the accuracy cost inherent in this balancing algorithm.

## Problem statement

For an irreducible zero-diagonal nonnegative $`n\times n`$ input with ratio of largest to smallest positive entry at most $`n^{O(1)}`$, start at the input and independently pick a uniform index at each step. Balance its row and column sums by diagonal similarity. Are there families with $`\epsilon\to0`$, $`n=\mathop{\mathrm{poly}}\nolimits(1/\epsilon)`$ requiring $`\Omega(n/\epsilon^2)`$ expected updates until $`\|A\mathbf1-A^T\mathbf1\|_1\le\epsilon\sum_{ij}A_{ij}`$?

## Relevance

It would identify a worst-case obstruction to high-accuracy balancing even without an extreme initial range of entries.

## References and status check

Altschuler and Parrilo (2020), §9 question 1, accuracy dependence for independent uniform updates. [*Near-linear convergence of the Random Osborne algorithm for Matrix Balancing*](https://arxiv.org/abs/2004.02837).

**Editorial formulation.** Their update bound is $`O(n\epsilon^{-1}\min\{D,\epsilon^{-1}\}\log n)`$ under this weight restriction, so a lower-bound family must have large directed diameter $`D`$.

## Solution claim — 2026-12-31

[Issue #531](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/531) by `magna2645` gives this AI-assisted proof.

Take $`n=4h`$ and $`\varepsilon=1/(4n)`$. On a directed cycle with indices modulo $`n`$ starting at zero, let the edge $`i\to i+1`$ have weight $`w_i=2`$ for $`0\le i<2h`$ and $`1/2`$ otherwise. Balancing averages adjacent logs $`u_i=\log_2 w_i`$, preserving their zero sum and $`|u_i|\le1`$. At any finite stopping time $`T`$, cyclic variation gives $`2(\max w_i-\min w_i)\le\varepsilon\sum_i w_i\le1/2`$. The geometric mean is one, so $`3/4\le w_i\le5/4`$ and $`|u_i|<1/2`$.

Put $`f_i=\max(0,\min(i+1,2h-i))`$, $`F=\sum_i f_i u_i`$ and $`E=\sum_i u_i^2`$. Then $`F_T\le F_0/2`$ and $`F_0=h(h+1)`$. Averaging $`a,b`$ drops $`E`$ by $`(a-b)^2/2`$ and changes $`F`$ by at most $`|a-b|/2`$ since adjacent $`f_i`$ differ by at most one. Cauchy–Schwarz gives

```math
n^4/1024\le(F_0/2)^2\le T\sum_{j< T}|\Delta F_j|^2\le T E_0/2=Tn/2.
```

Hence every update order requires $`T\ge n^3/512=n/(8192\varepsilon^2)`$, so the same lower bound holds in expectation. For the related max-balancing example see [Schulman and Sinclair, §1](https://arxiv.org/pdf/1504.03026#page=2).
