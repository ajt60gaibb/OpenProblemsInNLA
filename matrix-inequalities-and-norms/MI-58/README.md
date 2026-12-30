# MI-58 — Normalized sparse rectangle sums

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sparse matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Choosing the two supports independently permits strong cancellations in the signed entries. A sharper guarantee would improve detection of small, dense rectangular submatrices under worst-case noise.

## Problem statement

Fix $`0<\delta<1/2`$ and $`k=\lceil p^{1/2-\delta}\rceil`$. Given rational $`p\times p`$ input $`M`$, is there a polynomial-time $`O_\delta(\sqrt{k/\log(ep/k)})`$-factor approximation to

```math
\max_{1\le|R|,|C|\le k}|\mathbf1_R^TM\mathbf1_C|/\sqrt{|R||C|}?
```

## Relevance

It bounds localized block aggregates with independent row and column supports.

## References and status check

Tang, Han and Zhang (2026), (19) and §5, upper-bound target. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

The cited deterministic guarantee is $`\sqrt{k}`$ and the lower scale assumes planted-clique hardness. Independent normalized indicators are essential here.

The literature check through 30 December 2026 found no complete resolution of the stated target.
