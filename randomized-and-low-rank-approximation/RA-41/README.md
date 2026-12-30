# RA-41 — The transition to exponentially accurate row sparsification

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Subspace embeddings  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** At exponential accuracy, discretizing directions in the rank-dimensional space can cost as much as sampling rows directly. The transition is critical for high-precision subspace embeddings.

## Problem statement

Fix a non-even real $`p>2`$ and $`\varepsilon=e^{-r}`$. Determine to constant factors the worst minimum number of nonnegative weights $`w_i\ne0`$ needed on the original rows of a real rank-$`r`$ matrix $`A`$ to preserve $`\sum_i w_i|a_i^\top x|^p=(1\pm\varepsilon)\|Ax\|_p^p`$ for every $`x`$.

## Relevance

This identifies the rank factor where high-accuracy quadrature and randomized row sampling meet.

## References and status check

Song & Zhang (2026), Thms. 1.1–1.6 and transition discussion. [arXiv 2611.40559](https://arxiv.org/abs/2611.40559).

The authors isolate the missing rank dependence when $`\log(2/\varepsilon)`$ is comparable to $`r`$. Their very-high-accuracy equivalence assumes a larger order, at least $`C_p r\log(2r)`$. This is a norm embedding by row reweighting. [RA-05](../../randomized-and-low-rank-approximation/RA-05/README.md) addresses distances to subspaces.

The literature check through 30 December 2026 found no complete resolution of the stated target.
