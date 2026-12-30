# MD-16 — Sharp Gaussian signing threshold at fixed aspect ratio

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Exponentially many correlated sums compete at a fixed spectral threshold. Identifying the limiting optimum would connect matrix discrepancy with the extremes of random matrices.

## Problem statement

Let $`A_1,\ldots,A_N`$ be independent real GOE matrices of order $`d`$ with off-diagonal variance $`1/d`$ and diagonal variance $`2/d`$. For every fixed $`\tau>0`$ and $`N=\lfloor\tau d^2\rfloor`$, determine the limit in probability of

```math
\min_{\sigma\in\{\pm1\}^N}\|\sum_i\sigma_iA_i\|_2/\sqrt N
```

as $`d\to\infty`$.

## Relevance

The limiting value would quantify the cancellation achievable by scalar signs when the number of inputs matches the dimension of the symmetric matrix space.

## References and status check

Maillard (2024), Open Question 1.2, reiterated by Kızıldağ and Li (2026), footnote 2. [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

Small-margin asymptotics and bounds on stable or online algorithms leave the fixed-margin optimum unresolved. [arXiv 2610.01591](https://arxiv.org/abs/2610.01591)

The literature check through 30 December 2026 found no complete resolution of the stated target.
