# IE-33 — Bit complexity with a cluster and large outliers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Deflation can move high precision into the dense part of a computation. Separating that precision cost from the low-dimensional work would connect fast linear algebra to realizable bit costs.

## Problem statement

Given a nonsingular real $`n\times n`$ matrix $`A`$ directly with $`\sigma_{k+1}/\sigma_n\le K`$, can one solve $`Ax=b`$ in $`\widetilde O(k^\omega+n^2K)`$ bit operations on a word RAM for logarithmic-bit data, polynomial conditioning and inverse-polynomial relative accuracy?

## Relevance

It asks whether a gain from low effective rank survives finite precision.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.9. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The August update reports progress for explicit normal-equation factors and bounded $`K`$. The general $`mn`$ bit bound in [arXiv 2609.38101](https://arxiv.org/abs/2609.38101) need not attain this target. [KE-01](../../linear-systems-and-elimination/KE-01/README.md) asks for arithmetic cost proportional to sparsity.

The literature check through 30 December 2026 found no complete resolution of the stated target.
