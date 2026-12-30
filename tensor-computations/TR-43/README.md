# TR-43 — Worst-case tensor cut norm approximation

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor norms  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The subset choices in different modes interact, while a matrix flattening discards their product structure. Matching the proposed scale would quantify the cost of finding large tensor subarrays.

## Problem statement

For fixed $`d\ge3`$ and a rational side-$`p`$ tensor, can one estimate

```math
p^{-d/2}\max_{I_1,\ldots,I_d\subseteq[p]}|\sum_{i_j\in I_j}T_{i_1\ldots i_d}|
```

within distortion $`p^{(d-2)/4}(\log p)^{O_d(1)}`$ in polynomial time?

## Relevance

This estimates the strongest rectangular signal when modes select unrelated subsets.

## References and status check

Tang, Han and Zhang (2026), (26) and §5, target up to logs. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

A spiked-tensor argument gives a conditional lower bound up to logarithms. The optimization uses indicators in independent modes.

The literature check through 30 December 2026 found no complete resolution of the stated target.
