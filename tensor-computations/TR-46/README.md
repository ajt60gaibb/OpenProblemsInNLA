# TR-46 — Length of a nuclear-norm-minimizing decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A shortest exact representation can have excessive total weight. A sharper bound on the size of a norm-attaining representation would control the cost of storing optimal tensor certificates.

## Problem statement

Determine the asymptotic order, as $`n`$ grows, of the maximum over real $`n\times n\times n`$ tensors of the fewest unit rank-one terms needed in a weighted decomposition whose sum of absolute weights equals the projective nuclear norm.

## Relevance

This bounds the length of optimality certificates for convex tensor regularization.

## References and status check

Friedland (2025), §6(5) and (2.35), cubic-format refinement. [*Tensors, entanglement, separability, and their complexity*](https://arxiv.org/abs/2509.21639).

**Editorial formulation.** Ordinary CP rank gives a quadratic lower bound by dimension counting. Convex geometry gives a cubic upper bound. Nuclear optimality adds a constraint to CP decomposition.

The literature check through 30 December 2026 found no complete resolution of the stated target.
