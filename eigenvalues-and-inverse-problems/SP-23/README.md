# SP-23 — Wishart perturbations for definite pencils

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix pencils  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The entries of a Wishart perturbation share random factors and the noise is constrained to a cone. A separation estimate would support randomized splitting that preserves definiteness.

## Problem statement

For Hermitian $`A,B`$ of norm at most one with Crawford number $`\gamma=\min_{\|x\|=1}|x^*(A+iB)x|>0`$, assume the closest numerical-range point lies in the first quadrant. Do independent normalized complex Wishart perturbations of scale $`\delta`$ to both coefficients yield, with high probability, separated generalized eigenvalues in disjoint pseudospectral components at a tolerance polynomial in $`\delta\gamma/n`$?

## Relevance

Positive perturbations can preserve the definiteness margin needed by a divide-and-conquer eigensolver.

## References and status check

Demmel, Dumitriu & Schneider (2025), §3 before Remark 3.14, §6 item 1. [*Structured Divide-and-Conquer for the Definite Generalized Eigenvalue Problem*](https://arxiv.org/abs/2505.21917).

The authors prove splitting for Gaussian unitary and continuous diagonal noise. The Wishart case is explicitly left open. Here one may use $`GG^*/n`$ for square standard complex Gaussian $`G`$ and $`0<\delta<1`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For independent square complex Wishart perturbations of scale $`0<\delta<1`$, the note proposes separation at tolerance at least $`c(\delta\gamma/n)^{14}`$ with probability at least $`1-3/(10n)`$. Conditioning on all but the orthogonal residual of one Gaussian row leaves an exponential random variable in a single diagonal entry. Spectral averaging and interlacing then bound the chance that two eigenangles land in the same short interval, and the first-quadrant hypothesis preserves the definiteness margin.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
