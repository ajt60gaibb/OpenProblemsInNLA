# TR-47 — Dimension loss in products of low-rank tensors

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Hadamard factorizations  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The expected count accounts for shared coordinate scalings but may miss further tangent-space intersections. A dimension formula would expose redundant parameters in multiplicative tensor models.

## Problem statement

Let $`X\subset\mathbb P^N`$ be any complex Segre–Veronese variety in monomial coordinates, and $`S_j`$ the closure of sums of $`r_j`$ points on its affine cone, projectivized. Is the dimension of the closure of entrywise products $`S_1\star\cdots\star S_m`$ always $`\min\{N,\sum_j\dim S_j-(m-1)\dim X\}`$?

## Relevance

This predicts the true number of parameters in products of low-rank partially symmetric factors.

## References and status check

Antolini, Montúfar and Oneto (2025), §5.1, Conjecture 1. [*Hadamard ranks of algebraic varieties*](https://arxiv.org/abs/2510.05231).

The paper proves broad nondefectivity results and supplies numerical tests for exceptional families including quadratic Veronese varieties. The formula uses actual secant dimensions.

The literature check through 30 December 2026 found no complete resolution of the stated target.
