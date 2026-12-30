# PF-18 — The Werner endpoint as a rank-two matrix inequality

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Partial traces  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The alternating sum couples many reduced matrices, and low rank need not survive a partial trace. The inequality bears on the distillability of entanglement across arbitrarily many copies.

## Problem statement

For all $`d\ge3`$, $`k\ge4`$ and complex matrices $`C`$ of rank at most two acting on $`(\mathbb C^d)^{\otimes k}`$, is

```math
\sum_{J\subseteq\{1,\ldots,k\}}(-1/2)^{|J|}\|\mathrm{Tr}_J C\|_F^2\ge0?
```

Here the partial trace removes the factors in $`J`$.

## Relevance

This tests positivity of an explicit indefinite quadratic form on low-rank matrices without assuming normality.

## References and status check

Tomar (2026), Thm. 2.1 and §10. [*Undistillability of Werner states from three, four and five copies*](https://hexagonmath.org/pdf/2611.00464v1).

The endpoint is reported through three copies. A later four-copy result covers coincident two-dimensional range supports of $`C`$ and $`C^*`$. [paper](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf)

The literature check through 30 December 2026 found no complete resolution of the stated target.
