# RA-71 — Quantum local queries for spectral density

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral estimation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A classical output has to summarize the entire spectrum using only local coherent queries. The optimal error exponent would quantify the advantage available for very large graph spectra.

## Problem statement

Given coherent degree and indexed-neighbor oracles to a simple unweighted graph, determine up to logarithms the worst-case query complexity over all graph sizes to output a classical probability measure within Wasserstein-1 distance $`\varepsilon`$ of the normalized adjacency matrix’s empirical eigenvalue distribution with probability $`2/3`$.

## Relevance

The output approximates a spectrum even when reading the graph would be prohibitive.

## References and status check

R.-H. Li, Liao & Yang (2026), Thms. 2–3 and conclusion. [arXiv 2608.22769](https://arxiv.org/abs/2608.22769).

Quantum exponents lie between $`4/3`$ and $`3`$ in inverse accuracy. The paper reports matching exponential dependence for classical local access.

The literature check through 30 December 2026 found no complete resolution of the stated target.
