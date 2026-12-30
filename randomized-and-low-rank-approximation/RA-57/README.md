# RA-57 — The Ramanujan lower bound for weighted clique sparsifiers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Allowing both edge weights and vertex degrees to vary removes the symmetry of regular expander bounds. A sharp obstruction would establish a universal accuracy limit for the simplest dense Laplacian.

## Problem statement

For fixed integer $`d`$, let $`e_d(n)`$ be the least relative Loewner error in approximating $`L_{K_n}`$ by a nonnegatively weighted graph on the same vertices with at most $`nd/2`$ edges. Is

```math
\liminf_{d\to\infty}\sqrt d\,\liminf_{n\to\infty} e_d(n)\ge2?
```

## Relevance

This asks whether unequal degrees and weights can beat the leading error of regular expanders.

## References and status check

Chen, Shi & Trevisan (2021 version), Conj. 1, after Srivastava & Trevisan. [*Cut Sparsification of the Clique Beyond the Ramanujan Bound: A Separation of Cut Versus Spectral Sparsification*](https://arxiv.org/abs/2008.05648).

**Editorial formulation.** There are results under extra restrictions. A smaller error for indicator vectors alone is possible and is the focus of the paper. The formulation takes the large-size limit first.

The lower bound is known for sparsifiers whose girth grows with graph order. The missing case permits many short cycles as well as unrestricted weights, as discussed in §1 of the cited paper.

The literature check through 30 December 2026 found no complete resolution of the stated target.
