# IE-29 — A linear-cost algebraic multigrid cycle

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A uniformly effective hierarchy has to control both spectral deterioration and fill over all coarse levels. Removing even a logarithmic cost per cycle would matter for large elliptic systems with many right-hand sides.

## Problem statement

For every polynomially bounded symmetric diagonally dominant M-matrix $`M`$ with a strictly dominant row in each connected component, can algebraic multigrid construct a symmetric $`Z`$ in $`\widetilde O(m)`$ work such that $`cM^{-1}\preceq Z\preceq CM^{-1}`$ and each application costs $`O(m)`$, where $`m=\mathrm{nnz}(M)`$ and $`0< c< C`$ are universal? Here polynomial bounds mean that some fixed $`a>0`$ satisfies $`|M_{ij}|\le n^a`$ and $`n^a M_{ij}\in\mathbb Z`$ for all entries of every matrix of order $`n`$ in the family.

## Relevance

A one-time setup would suffice for arbitrarily many right-hand sides with a bounded iteration count.

**Possible first step.** Focus on the sum of the nonzero counts across levels. A fast setup alone leaves the cost of repeated cycles unresolved.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.3. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The setup can include logarithmic factors. The target is strict linear work on every subsequent application. Definition 2.2 specifies the polynomial bounds.

The literature check through 30 December 2026 found no complete resolution of the stated target.
