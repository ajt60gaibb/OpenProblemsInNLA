# FR-22 — How sparse can an injective window ambiguity function be?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A smallest support has to arise from an autocorrelation and still separate every pair of signals. This compatibility constraint is central to designing sparse time-frequency measurements.

## Problem statement

For $`g,f\in\mathbb C^d`$ define

```math
V_g f(a,b)=\sum_{j\in\mathbb Z_d}f_j\bar g_{j-a}e^{-2\pi i b j/d}.
```

Determine $`\min_g|\mathrm{supp}(V_gg)|`$ among windows for which $`|V_g f|`$ determines every $`f`$ up to a global phase.

## Relevance

This measures how many Fourier coefficients of diagonals of a rank-one lift must survive a structured measurement.

## References and status check

Bartusel (2026), closing problems, and Allain et al. (2025), Question 8.1. [arXiv 2605.31507](https://arxiv.org/abs/2605.31507).

Sufficient support patterns are available, including large prescribed holes. A pattern that suffices for uniqueness need not occur as the exact support of a window. [DOI 10.1007/s43670-025-00117-0](https://doi.org/10.1007/s43670-025-00117-0)

The literature check through 30 December 2026 found no complete resolution of the stated target.
