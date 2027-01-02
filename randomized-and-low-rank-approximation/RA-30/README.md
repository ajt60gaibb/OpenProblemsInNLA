# RA-30 — Removing the additive term for PSD Toeplitz matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Approximate frequency localization incurs an absolute error that can dwarf the discarded singular values. Removing it at a uniform rank cost would strengthen structured low-rank approximation for covariance matrices.

## Problem statement

For every $`1\le k\le n`$ and $`0<\varepsilon<1/2`$, does every real PSD Toeplitz $`T`$ of order $`n`$ admit a symmetric Toeplitz $`B`$ of rank $`\widetilde O(k/\varepsilon)`$ satisfying $`\|T-B\|_F\le(1+\varepsilon)\|T-T_k\|_F`$, with logarithmic factors depending only on $`n,k,1/\varepsilon`$ and $`T_k`$ the unconstrained truncated SVD?

## Relevance

A positive result would give a relative structure-preserving bound uniform over tiny spectral tails.

## References and status check

Kapralov et al. (2022), Thm. 2 and §5, Question 1. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

**Editorial formulation.** The known existence result adds $`\delta\|T\|_F`$ and uses a rank depending on $`\log(1/\delta)`$. [arXiv 2511.17239](https://arxiv.org/abs/2511.17239) assumes a separated Fourier model.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed positive semidefinite Toeplitz fit has rank $`O((k/\varepsilon)\log^2(2n/\varepsilon))`$ and purely relative Frobenius error. Positivity bounds the mass discarded from light frequency bins in terms of the singular value tail. The argument uses Fourier concentration to control the total width of retained clusters and matches angular moments within each cluster to compress even very large spectral weights.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
