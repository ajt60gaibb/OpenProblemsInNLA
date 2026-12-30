# MD-18 — Are typical feasible matrix signings isolated?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Counting feasible pairs can put excessive weight on atypical samples with many solutions. Understanding a uniformly selected solution would reveal whether local sign searches can move between feasible states.

## Problem statement

Take $`N=\lfloor\tau d^2\rfloor`$ independent real GOE matrices $`A_i`$ of order $`d`$ with off-diagonal variance $`1/d`$. Fix $`0<\kappa<2`$ and $`\tau`$ for which

```math
\mathcal S=\{\sigma\in\{\pm1\}^N:\|\sum_i\sigma_iA_i\|_2\le\kappa\sqrt N\}
```

is nonempty with high probability. For a uniform draw from $`\mathcal S`$ after sampling the matrices, is the nearest other feasible signing at Hamming distance at least $`c(\tau,\kappa)N`$ with high probability for some $`c>0`$?

## Relevance

This tests whether local sign updates can explore typical good cancellations and clarifies the difference between a random feasible solution and those found algorithmically.

## References and status check

Maillard (2024), Open Question 1.3, isolation formulation. [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

**Editorial formulation.** Bounds on stable algorithms in the small-margin regime concern a class of procedures. They do not settle the geometry around a uniformly sampled solution. [arXiv 2610.01591](https://arxiv.org/abs/2610.01591)

The literature check through 30 December 2026 found no complete resolution of the stated target.
