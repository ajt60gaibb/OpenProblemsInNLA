# RA-49 — Optimal Cayley sparsifiers beyond abelian groups

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A generator controls an entire family of edges, and noncommuting translations obstruct scalar Fourier arguments. Resolving the support bound would determine how cheaply one can preserve symmetry during Laplacian compression.

## Problem statement

For every finite group $`G`$ with symmetric generating set $`S`$, can one retain $`O(\varepsilon^{-2}\log |G|)`$ generators from $`S`$ with nonnegative symmetric weights so that the resulting undirected Cayley Laplacian approximates the original within $`1\pm\varepsilon`$ in Loewner order, for $`0<\varepsilon<1`$?

## Relevance

Each retained generator represents an entire structured matrix of edges.

## References and status check

Hsieh et al. (2025), p. 12 before §2.3. [*Sparsifying Cayley Graphs on Every Group*](https://arxiv.org/abs/2508.08078).

Polylogarithmic support is known for all groups. The optimal logarithmic bound in [arXiv 2607.08261](https://arxiv.org/abs/2607.08261) covers abelian groups. The residual case is nonabelian.

The literature check through 30 December 2026 found no complete resolution of the stated target.
