# TR-51 — Noise amplification in Koszul–Young decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Numerical stability  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Small noise can rotate an intermediate nullspace and then destabilize factor extraction. A single polynomial error bound through both stages would give a robustness guarantee for overcomplete recovery.

## Problem statement

For fixed $`0<\delta<1`$ and $`r=\lfloor(2-\delta)n\rfloor`$, set $`T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i`$ with all vectors independent and uniform on the real unit sphere in dimension $`n`$. Can a thresholded version of Algorithm 1, given $`r`$ and $`T+E`$, achieve maximum matched summand error $`\le n^C\|E\|_F`$ uniformly for $`\|E\|_F\le n^{-2C}`$ with high probability for some $`C=C(\delta)`$ in polynomial time?

## Relevance

A rank calculation with exact subspace intersections is fragile. This asks whether singular-value thresholding can make the entire extraction stable.

## References and status check

Kothari, Moitra and Wein (2024), §1.2, Algorithm 1 and Theorem 2.8, spherical stress test. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

**Editorial formulation.** Their generic exact proof uses rank-one recovery inside a subspace. A robust rejection test for subspaces without planted factors does not give the needed recovery estimate.

The error is measured in Frobenius norm on individual rank-one tensors after a common matching. The model must permit exact recovery at zero noise, for example through exact linear algebra primitives.

The literature check through 30 December 2026 found no complete resolution of the stated target.
