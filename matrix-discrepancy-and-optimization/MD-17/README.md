# MD-17 — Can a signing algorithm reproduce the constrained spectral density?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Controlling eigenvalues near both boundaries while shaping the full spectral law is stronger than reducing the radius. This would test the distributional fidelity of discrepancy algorithms.

## Problem statement

For independent normalized GOE matrices $`A_i`$ of order $`d`$ with off-diagonal variance $`1/d`$, can a polynomial-time algorithm, for some fixed $`0<\kappa<2`$ and $`N=\lfloor\tau d^2\rfloor`$ with $`\tau`$ finite and positive, produce signs such that $`Y=N^{-1/2}\sum_i\sigma_iA_i`$ has norm at most $`\kappa+o(1)`$ and empirical law converging in probability to density $`(4+\kappa^2-2x^2)/(4\pi\sqrt{\kappa^2-x^2})`$ on $`(-\kappa,\kappa)`$?

## Relevance

Rounding can achieve a small spectral radius while producing the wrong distribution within the spectral interval. This asks for simultaneous control of the edge and the bulk.

## References and status check

Chen and El Alaoui (2026), §3, “Producing a typical spectrum” and Maillard (2024), Theorem 2.2. [*Free-Probabilistic State Evolution and Random Matrix Discrepancy*](https://arxiv.org/abs/2609.11836).

Their message-passing construction yields a compressed semicircle. The requested density instead describes one GOE draw conditioned on a small norm. [arXiv 2410.17887](https://arxiv.org/abs/2410.17887)

The literature check through 30 December 2026 found no complete resolution of the stated target.
