# MD-15 — Is inverse-square accuracy necessary for Random Osborne?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix balancing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A slow family must keep the aggregate row imbalance high through many random local corrections. A matching lower bound would identify the accuracy cost inherent in this balancing algorithm.

## Problem statement

For an irreducible zero-diagonal nonnegative $`n\times n`$ input with ratio of largest to smallest positive entry at most $`n^{O(1)}`$, start at the input and independently pick a uniform index at each step. Balance its row and column sums by diagonal similarity. Are there families with $`\epsilon\to0`$, $`n=\mathop{\mathrm{poly}}\nolimits(1/\epsilon)`$ requiring $`\Omega(n/\epsilon^2)`$ expected updates until $`\|A\mathbf1-A^T\mathbf1\|_1\le\epsilon\sum_{ij}A_{ij}`$?

## Relevance

It would identify a worst-case obstruction to high-accuracy balancing even without an extreme initial range of entries.

## References and status check

Altschuler and Parrilo (2020), §9 question 1, accuracy dependence for independent uniform updates. [*Near-linear convergence of the Random Osborne algorithm for Matrix Balancing*](https://arxiv.org/abs/2004.02837).

**Editorial formulation.** Their update bound is $`O(n\epsilon^{-1}\min\{D,\epsilon^{-1}\}\log n)`$ under this weight restriction, so a lower-bound family must have large directed diameter $`D`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
