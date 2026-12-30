# RA-28 — Adaptive deterministic estimation of the top singular value

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A deterministic adversary must keep different possible leading singular values consistent with the entire sequence of observations. The gap measures the benefit of adaptivity in entry sampling.

## Problem statement

For $`n^{-1/4}<\varepsilon<1/4`$ and arbitrary $`A\in[-1,1]^{n\times n}`$, determine up to logarithms the worst number of adaptively chosen entries a deterministic algorithm must inspect to estimate $`\sigma_1(A)`$ within $`\varepsilon\max\{n,\|A\|_*\}`$.

## Relevance

This asks whether feedback can replace a much denser fixed sampling pattern.

## References and status check

Bhattacharjee et al. (2024 version), Thms. 6–7. [*Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra*](https://arxiv.org/abs/2305.05826).

**Editorial formulation.** The adaptive lower bound is $`\Omega(n/\varepsilon^2)`$. The nonadaptive complexity is $`\widetilde\Theta(n/\varepsilon^4)`$. Randomized eigenvalue estimates do not resolve the deterministic oracle problem.

The literature check through 30 December 2026 found no complete resolution of the stated target.
