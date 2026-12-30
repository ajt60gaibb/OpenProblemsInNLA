# SP-70 — How many characteristic polynomials fit in an integer box?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Counting coefficient vectors overestimates the possibilities unless one can realize them by small integer matrices. The exponent would quantify the diversity of exact spectral data under a height bound.

## Problem statement

For fixed $`n`$, determine the sharp exponent in $`H`$ of the number of distinct characteristic polynomials of integer matrices with $`\max_{ij}|a_{ij}|\le H`$ as $`H\to\infty`$. In particular, is the coefficient-counting exponent $`n(n+1)/2`$ attainable?

## Relevance

The number of possible spectra bounds the information needed to encode exact spectral output.

## References and status check

Abrams et al. (2022), §6, question 2. [*On Eigenvalue Gaps of Integer Matrices*](https://arxiv.org/abs/2212.07032).

**Editorial formulation.** The 2025 revision [arXiv 2310.09052](https://arxiv.org/abs/2310.09052) improves lower bounds using irreducible characteristic polynomials. Counting matrices with irreducible polynomials is a different statistic.

The literature check through 30 December 2026 found no complete resolution of the stated target.
