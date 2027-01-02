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

## Research note — 1 January 2027

The proposed deterministic minimax rate is $`n^{-1}+((r+1)/n)^{1/2+\min(\alpha,1)}`$ up to constants depending on $`\alpha`$. The upper bound estimates the diameter of all consistent symbols via the rank of their sampled differences, using a maximal inequality at $`\alpha=1`$. Matching examples exploit invisible Fourier coefficients and low-rank Toeplitz samples. This is an information bound allowing arbitrary recovery maps.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
