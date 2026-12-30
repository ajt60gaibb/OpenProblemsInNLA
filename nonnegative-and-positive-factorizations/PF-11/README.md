# PF-11 — Minimum PSD lift of the permutahedron

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** High-rank vertex factors can carry many incidences in a small ambient space. Bounding that freedom would quantify the savings from semidefinite formulations of sorting problems.

## Problem statement

Determine the asymptotic real PSD rank of a facet–vertex slack matrix of

```math
\Pi_n=\mathop{\mathrm{conv}}\nolimits\{(\pi(1),\ldots,\pi(n)):\pi\in S_n\}.
```

Can it be $`o(n\log n)`$? PSD rank minimizes the common size of PSD matrices whose trace products give the entries.

## Relevance

This tests whether matrix-valued factors compress the sorting polytope beyond standard linear lifts.

## References and status check

Bhardwaj (2026), §8, P1. [*Rank-sensitive vertex bounds for semidefinite lifts*](https://arxiv.org/abs/2610.04498).

Bounds reported are $`n+\log_3 n-O(1)`$ and $`O(n\log n)`$. Bounded vertex-factor ranks already force the larger order.

The literature check through 30 December 2026 found no complete resolution of the stated target.
