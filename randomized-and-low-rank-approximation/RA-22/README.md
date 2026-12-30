# RA-22 — Is randomized SVD optimal given both sampled matrices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The second pass reveals exact correlations with the first pass. Quantifying the information still hidden in the orthogonal complement would determine the value of postprocessing in randomized low-rank approximation.

## Problem statement

Fix $`1\le q<\ell-1`$ and $`\ell< r\le\min(m,n)`$. For real rank-$`r`$ matrices $`A`$ of size $`m\times n`$, must every decoder returning $`\widehat A`$ from just an oblivious full-rank $`n\times\ell`$ sketch $`\Omega`$, $`A\Omega`$ and $`A^\top A\Omega`$ satisfy

```math
\sup_A\mathbb E\|A-\widehat A\|_F^2/\|A-A_q\|_F^2\ge\frac{r-\ell}{r-q}(1+\frac{q}{\ell-q-1}),
```

where $`A_q`$ is a best rank-$`q`$ approximation?

## Relevance

A positive answer would rule out any improvement from changing how the two passes over the matrix are combined.

**Possible first step.** Look for a least-favorable distribution over the singular vectors while keeping the singular values fixed. The decoder may use both sampled matrices.

## References and status check

Epperly & Webber (2026), Conjecture 7.1(b) and Theorems 3.2–3.3. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

The standard randomized SVD with an orthonormal random sketch attains this factor. The lower bound sought here allows arbitrary reconstruction. [RA-14](../../randomized-and-low-rank-approximation/RA-14/README.md) uses a spectral residual and a different query model.

The literature check through 30 December 2026 found no complete resolution of the stated target.
