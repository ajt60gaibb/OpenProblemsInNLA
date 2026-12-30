# MI-38 — A two-sided Ky Fan bound for a generalized commutator

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Commutators  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The difficult regime requires tracking the interaction of two independent singular bases while discarding all but the leading two singular values. A sharp estimate would refine a common bound for bilinear matrix maps.

## Problem statement

Write $`h(X)=(s_1(X)^2+s_2(X)^2)^{1/2}`$ for the Euclidean norm of the largest two singular values. For complex square matrices of order at least two, is $`\|XZY-YZX\|_F\le h(Z)h(X)\|Y\|_F`$?

## Relevance

The conjecture would control this matrix map using just two singular values of each coefficient. MI-13 instead involves an operator norm and a different factor.

## References and status check

Suzuki (2026), Conjecture 5.1. [arXiv 2611.28196v1](https://arxiv.org/abs/2611.28196v1).

Suzuki proves the version using $`\|X\|_F`$ and explains the cases $`\mathrm{rank}(X)\le2`$ or tied top singular values of $`X`$ or $`Z`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
