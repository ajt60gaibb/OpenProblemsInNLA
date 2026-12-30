# RA-36 — Exact measurement cost for the nuclear norm

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix sketches  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Saving even a logarithmic factor requires controlling the collective contribution of many small singular values. A sharp bound would quantify how compressible a basic convex relaxation of rank really is.

## Problem statement

For fixed $`0<\varepsilon<1`$, determine up to constant factors the smallest dimension of a random oblivious real linear map from $`\mathbb R^{n\times n}`$ whose output lets a decoder estimate $`\|A\|_*`$ within $`1\pm\varepsilon`$ with probability $`2/3`$ for each fixed $`A`$.

## Relevance

This quantifies the compression possible for a common rank surrogate.

## References and status check

L. F. Yang (2026), Thm. 1.1 and concluding discussion. [arXiv 2608.22247](https://arxiv.org/abs/2608.22247).

The preprint bounds the dimension between $`n^2/(\log n)^{A_\varepsilon}`$ and $`O_\varepsilon(n^2(\log\log n)^2/\log n)`$. The logarithmic gap is meaningful even with exact real measurements.

The literature check through 30 December 2026 found no complete resolution of the stated target.
