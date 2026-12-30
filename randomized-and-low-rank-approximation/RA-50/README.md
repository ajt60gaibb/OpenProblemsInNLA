# RA-50 — Deterministic sparsification in almost-linear time for every density

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The dense algorithm spends too much time on graphs of intermediate density, where retaining every edge is also too expensive. A uniform deterministic bound would benefit graph algorithms and sparse linear solvers.

## Problem statement

For a positively weighted $`n`$-vertex, $`m`$-edge graph with polynomial weight ratio, can one deterministically find a reweighted subgraph with $`\widetilde O(n/\varepsilon^2)`$ edges preserving all Laplacian quadratic forms within $`1\pm\varepsilon`$ in $`m^{1+o(1)}\mathop{\mathrm{poly}}\nolimits(1/\varepsilon)`$ time for $`0<\varepsilon<1/2`$?

## Relevance

This would remove randomness from a basic preconditioner construction for sparse graphs.

## References and status check

Li & Vaughn (2026), abstract and running time, following Lau et al. (2024), conclusion. [*Deterministic Spectral Sparsification in Almost-Linear Time for Dense Graphs*](https://arxiv.org/abs/2608.13910).

**Editorial formulation.** An additive term of order $`n^2`$ times logarithms and accuracy factors covers dense graphs. The earlier algorithmic question appears in [arXiv 2408.06146](https://arxiv.org/abs/2408.06146). The target specifies an almost-linear interpretation.

The literature check through 30 December 2026 found no complete resolution of the stated target.
