# SP-70 — How many characteristic polynomials fit in an integer box?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2026-12-30

**Rating rationale:** Counting coefficient vectors overestimates the possibilities unless one can realize them by small integer matrices. The exponent would quantify the diversity of exact spectral data under a height bound.

## Problem statement

For fixed $`n`$, determine the sharp exponent in $`H`$ of the number of distinct characteristic polynomials of integer matrices with $`\max_{ij}|a_{ij}|\le H`$ as $`H\to\infty`$. In particular, is the coefficient-counting exponent $`n(n+1)/2`$ attainable?

## Relevance

The number of possible spectra bounds the information needed to encode exact spectral output.

## References and status check

Abrams et al. (2022), §6, question 2. [*On Eigenvalue Gaps of Integer Matrices*](https://arxiv.org/abs/2212.07032).

**Editorial formulation.** The 2025 revision [arXiv 2310.09052](https://arxiv.org/abs/2310.09052) improves lower bounds using irreducible characteristic polynomials. Counting matrices with irreducible polynomials is a different statistic.

## Solution claim — 2026-12-30

Luca Blanchi's December preprint, Theorem 1 and the paragraph following
it, claim that for every fixed $`n`$ and $`\varepsilon>0`$, at most
$`O_{n,\varepsilon}(H^{n(n-1)/2+\varepsilon})`$ integer matrices in the
box with entry bound $`H`$ can share any one characteristic
polynomial. The bound is uniform over the polynomial.
[Preprint, Theorem 1](https://hexagonmath.org/pdf/2612.02606v1).

The box contains $`(2\lfloor H\rfloor+1)^{n^2}`$ matrices. Dividing this
count by the claimed multiplicity bound gives at least
$`\Omega_{n,\varepsilon}(H^{n(n+1)/2-\varepsilon})`$ distinct characteristic
polynomials. The coefficient of $`x^{n-j}`$ is a signed sum of principal
$`j\times j`$ minors and has magnitude $`O_n(H^j)`$. Counting the possible
integer coefficients gives the upper bound $`O_n(H^{n(n+1)/2})`$.
Together these yield the proposed sharp exponent $`n(n+1)/2`$, subject
to the claimed uniform bound. The proof of that bound awaits independent
review.
