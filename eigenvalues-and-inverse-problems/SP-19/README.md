# SP-19 — An a priori guarantee for MRRR

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The shifts used to refine clusters depend on intermediate representations. An input test predicting their success would make the cost and accuracy of selected tridiagonal eigenpairs predictable.

## Problem statement

Give verifiable input conditions on a real symmetric tridiagonal $`T`$ under which a specified floating-point multiple relatively robust representations algorithm computes $`k`$ requested eigenpairs in $`O(nk)`$ operations with $`O(nu\|T\|_2)`$ residuals and $`O(nu)`$ pairwise loss of orthogonality, including spectra with tight clusters.

## Relevance

It would move crucial checks on representations and cluster splitting ahead of the computation.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 3.7. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

**Editorial formulation.** This version specifies the accuracy and cost targets. Willems–Lang give conditional guarantees. The workshop highlights assumptions that can presently be tested only during execution.

The literature check through 30 December 2026 found no complete resolution of the stated target.
