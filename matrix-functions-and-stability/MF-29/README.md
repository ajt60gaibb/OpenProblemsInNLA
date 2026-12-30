# MF-29 — Stable updates of the smallest singular vector in AAA

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Rational approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Each support selection deletes a row as it adds a column, and small singular gaps make vector updates delicate. A stable update would remove a dominant cost of adaptive rational fitting.

## Problem statement

For $`m\ge2n`$ complex samples with distinct nodes $`(z_i,f_i)`$ and successively chosen support sets $`S_k`$ of size $`k=1,\ldots,n`$, form $`L_k=[(f_i-f_j)/(z_i-z_j)]_{i\notin S_k,j\in S_k}`$. Can all successive smallest right singular vectors be computed in $`O(mn^2)`$ operations, each for $`L_k+\Delta_k`$ with $`\|\Delta_k\|_2\le\mathrm{poly}(m,n)u\|L_k\|_2`$ at unit roundoff $`u`$, when supports arrive adaptively?

## Relevance

This would accelerate the dominant least-squares step in constructing rational filters while retaining the precision needed to resolve small singular values.

**Possible first step.** Each new AAA support point removes a row and adds a column. The row deletion is the delicate part of a stable update.

## References and status check

Nakatsukasa & Trefethen (2026), p. 587, closing question 1 on §2, normwise formulation. [DOI 10.1017/S0962492925100263](https://doi.org/10.1017/S0962492925100263).

**Editorial formulation.** The authors ask for stable cubic linear algebra. Recomputing all dense singular value decompositions costs $`O(mn^3)`$. This formulation makes the roundoff requirement explicit. Preprint at [arXiv 2510.16237](https://arxiv.org/abs/2510.16237).

The literature check through 30 December 2026 found no complete resolution of the stated target.
