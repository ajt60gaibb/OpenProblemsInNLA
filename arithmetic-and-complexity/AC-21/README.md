# AC-21 — Do three groups suffice for every graph contraction?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Asymptotic tensor rank  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Merging sites discards the requirement of separate factors at each site. Equality would reduce asymptotic network rank to the better-studied complexity of multiplying rectangular matrices.

## Problem statement

For a finite graph with nonnegative weights $`w_e`$, attach $`\sum_{i=1}^{2^{\lfloor tw_e\rfloor}}e_i\otimes e_i`$ to each edge, tensor the edges and group at vertices. Over every field, does the limiting base-two logarithm of CP rank divided by $`t`$ equal its maximum after merging vertices into at most three blocks and dropping internal edges?

## Relevance

It asks whether all these tensor network costs are determined by rectangular matrix multiplication. A positive answer would imply the spectral cut bound.

## References and status check

Zhou, Problem 8.2, restated by Winters (2026), p. 1. [*A linear mixing bound for the asymptotic rank of graph tensors*](https://hexagonmath.org/pdf/2612.04669v1).

The mixing estimate leaves exactness open. Wang et al. report equality for cycles and supports on at most five vertices in [arXiv 2611.37796](https://arxiv.org/abs/2611.37796).

The literature check through 30 December 2026 found no complete resolution of the stated target.
