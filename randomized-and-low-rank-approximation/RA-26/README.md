# RA-26 — Best prescribed-pattern approximation in operator norm

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The spectral residual couples rows that can be fitted independently under a Frobenius objective. Query bounds would quantify the cost of seeking uniform accuracy over possible right-hand sides.

## Problem statement

Fix $`0<\varepsilon<1`$. For masks on real $`n\times n`$ matrices with at most $`s`$ allowed positions per row, determine up to logarithms the worst number of adaptive forward products $`Ax`$ needed to output a supported $`B`$ satisfying

```math
\|A-B\|_2\le(1+\varepsilon)\min_{C\text{ supported}}\|A-C\|_2
```

with probability $`0.9`$ for each $`A`$.

## Relevance

The optimal coefficients need not equal the corresponding entries of $`A`$. This affects preconditioner design.

## References and status check

Amsel et al. (2024), §6, second question. [*Fixed-sparsity matrix approximation from matrix-vector products*](https://arxiv.org/abs/2402.09379).

**Editorial formulation.** The source addresses Frobenius error. The more recent pattern-dependent bounds in [arXiv 2606.12179](https://arxiv.org/abs/2606.12179) use two-sided queries and Frobenius loss. The minimax formulation makes the spectral question precise.

The literature check through 30 December 2026 found no complete resolution of the stated target.
