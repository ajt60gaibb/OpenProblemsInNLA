# RA-32 — Structure preservation without Toeplitz positivity

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured low rank  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Signed Fourier weights can cancel before the truncation step, making the compression error difficult to relate to the singular tail. This controls the scope of Toeplitz compression outside covariance models.

## Problem statement

For $`1\le k\le n`$ and every real symmetric Toeplitz matrix $`T`$ of order $`n`$, including indefinite matrices, does there exist a real symmetric Toeplitz $`B`$ of rank $`\widetilde O(k\log(2/\delta)/\varepsilon)`$ with $`\|T-B\|_F\le(1+\varepsilon)\|T-T_k\|_F+\delta\|T\|_F`$ for $`0<\delta,\varepsilon<1/2`$, where $`T_k`$ is the ordinary truncated SVD?

## Relevance

The issue is cancellation among signed frequency components in structured compression.

## References and status check

Kapralov et al. (2022), §5, Question 4, modeled on Thm. 2. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

**Editorial formulation.** The positive case uses nonnegative spectral weights. The separated, bounded-amplitude results of [arXiv 2511.17239](https://arxiv.org/abs/2511.17239) cover restricted signed models. The target here retains the additive allowance.

The PSD result covers a full subclass. The general question includes matrices with both positive and negative eigenvalues and no frequency separation.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed construction reverses the columns to form a Hankel matrix, selects Fourier bands on dyadic rectangles and averages smoothly along antidiagonals. Approximating the resulting amplitudes by exponential sums gives a proposed rank bound of $`O((k/\varepsilon)\log^3(2n)\log(2n/\delta))`$ with the stated additive allowance. The construction permits both signs of the eigenvalues and requires no frequency separation.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
