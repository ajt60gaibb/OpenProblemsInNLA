# RA-31 — Spectral Toeplitz approximation from few entries

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An estimator must identify the leading frequency content even when the residual has small operator norm and large total energy. This would extend sublinear spectral computation to stationary covariance models.

## Problem statement

Given entry queries to a real PSD Toeplitz $`n\times n`$ matrix $`T`$, can $`\mathop{\mathrm{poly}}\nolimits(k,\log(n/\delta))`$ queries recover a symmetric Toeplitz $`B`$ of rank $`\widetilde O(k\log(2/\delta))`$ with

```math
\|T-B\|_2\le\mathop{\mathrm{polylog}}\nolimits(n)\sigma_{k+1}(T)+\delta\|T\|_F
```

with probability $`0.9`$, for $`1\le k< n`$ and $`0<\delta<1/2`$?

## Relevance

This asks whether one can learn the structure that controls the first omitted singular value.

## References and status check

Kapralov et al. (2022), Thm. 5 and §5, Question 3. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

**Editorial formulation.** The spectral bound is existential. The sublinear algorithm at [arXiv 2404.13757](https://arxiv.org/abs/2404.13757) controls a Frobenius tail, which can be much larger.

The literature check through 30 December 2026 found no complete resolution of the stated target.
