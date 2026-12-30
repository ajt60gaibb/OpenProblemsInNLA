# MI-52 — The logarithmic gap in sparse spectral certificates

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sparse matrix norms  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Maximization over principal submatrices involves correlated choices of rows and columns. Recovering even the logarithmic gain would bring worst-case sparse PCA certificates to a proposed computational threshold.

## Problem statement

Fix $`0<\delta<1/2`$ and $`k=\lceil p^{1/2-\delta}\rceil`$. Can a polynomial-time algorithm approximate $`\max_{|S|\le k}\|M_{S,S}\|_2`$ for every rational symmetric $`p\times p`$ matrix within $`O_\delta(\sqrt{k/\log(ep/k)})`$ multiplicative distortion?

## Relevance

On PSD matrices this is the sparse PCA objective. A better certificate would help bound restricted singular values.

## References and status check

Tang, Han and Zhang (2026), §3, Remark 3 and §5, upper-bound target. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

The deterministic certificate loses $`\sqrt k`$. The planted-clique reduction excludes smaller factors under the authors’ computational assumptions.

The literature check through 30 December 2026 found no complete resolution of the stated target.
