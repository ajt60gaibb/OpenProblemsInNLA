# SP-54 — How accurately can a dense symbol be recovered through low-rank contamination?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Symbol recovery  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A low-rank perturbation can affect every observed entry, complicating identification of the slowly varying coefficients. Sharp rates would set accuracy benchmarks for extracting nonlocal operator symbols from data.

## Problem statement

Fix $`\alpha>0`$. Let $`a(x,t)=\sum_{k\in\mathbb Z}a_k(x)e^{ikt}`$ with $`\|a_k\|_{C^1[0,1]}\le(1+|k|)^{-1-\alpha}`$. Given the full matrix $`A_{ij}=a_{i-j}(i/n)+R_{ij}`$, $`1\le i,j\le n`$, where $`\mathrm{rank}(R)\le r=o(n)`$ and its norm is unrestricted, determine the minimax $`L^2([0,1]\times[-\pi,\pi])`$ error for recovering $`a`$ as a function of $`n,r,\alpha`$.

## Relevance

This would specify the resolution of automatic symbol estimation for a dense nonlocal discretization when a few global modes are unknown.

## References and status check

Sarathkumar and Serra-Capizzano (2024), §5, and Serra-Capizzano (2025), RP 2–3, editorial minimax formulation. [paper](https://www.sciencedirect.com/science/article/pii/S0024379524001149).

**Editorial formulation.** The authors seek procedures for dense nonlocal matrices. A perturbation of sublinear rank is invisible to the limiting singular-value law, leaving finite-size recovery accuracy unspecified. [arXiv 2509.19544](https://arxiv.org/abs/2509.19544)

The literature check through 30 December 2026 found no complete resolution of the stated target.
