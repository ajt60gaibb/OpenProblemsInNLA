# RA-55 — Optimal support in randomized logarithmic space

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Eliminating the final logarithm in support may require coordinating many edge choices without retaining the partial sparsifier. This tests how far low-memory implementations can match unrestricted spectral algorithms.

## Problem statement

For simple undirected graphs on $`n`$ vertices and $`0<\varepsilon<1/2`$ with logarithmic-bit encoding, can a randomized algorithm using $`\widetilde O(\log n)`$ work bits and a write-only output produce a $`1\pm\varepsilon`$ Laplacian sparsifier with $`O(n/\varepsilon^2)`$ edges with probability at least $`2/3`$?

## Relevance

Support optimality and auxiliary memory constrain different parts of an implementation.

## References and status check

Doron et al. (2020), discussion of optimal sparsity. [*Spectral Sparsification via Bounded-Independence Sampling*](https://arxiv.org/abs/2002.11237).

**Editorial formulation.** Effective-resistance sampling incurs an extra logarithm in support. The catalytic model of [arXiv 2608.21594](https://arxiv.org/abs/2608.21594) also retains this logarithm and permits additional restored memory.

The literature check through 30 December 2026 found no complete resolution of the stated target.
