# AC-19 — Ordinary border rank of the permanent

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor border rank  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Degenerating sums of simple tensors can evade lower bounds for exact decompositions. Excluding such savings would separate intrinsic complexity from the effect of taking limits for a basic symmetric tensor.

## Problem statement

For

```math
P_n=\sum_{\pi\in S_n}e_{\pi(1)}\otimes\cdots\otimes e_{\pi(n)}
```

over $`\mathbb C`$, is its ordinary Segre border rank $`2^{n-1}`$ for all $`n\ge6`$?

## Relevance

It tests whether limiting decompositions using unrelated row factors can beat the optimal exact multilinear algorithm.

## References and status check

Han (2026), §4.2, and Han–Song Question 4.2. [arXiv 2609.09141](https://arxiv.org/abs/2609.09141).

Ordinary rank is addressed by [Hexagon 2611.01113v1](https://hexagonmath.org/pdf/2611.01113v1) and border rank at five by [Hexagon 2611.01116v1](https://hexagonmath.org/pdf/2611.01116v1). Symmetric border rank is a different invariant.

The literature check through 30 December 2026 found no complete resolution of the stated target.
