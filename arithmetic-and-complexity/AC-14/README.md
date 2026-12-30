# AC-14 — Seventeen or eighteen general products for a block Gram matrix?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Fast matrix products  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A putative saving has to satisfy all the coupled off-diagonal block identities exactly. The remaining one-product gap matters because the base case recurs in every level of a fast Gram algorithm.

## Problem statement

Partition $`A`$ into $`4\times4`$ equal rectangular blocks. Compute $`AA^T`$ by real linear recombination of products $`LM^T`$ and their transposes, where $`L,M`$ are real linear combinations of input blocks. Allow any number of Gram products $`LL^T`$. Can 17 general products suffice exactly for all block shapes?

## Relevance

One more product saved would improve a primitive in least squares, covariance computation and optimization.

**Possible first step.** Normalize a rank-four coefficient to two standard skew blocks, as in the lower-bound proof. Search the reduced identity for the other sixteen products.

## References and status check

Yang & Jang (2026), v2, Definition 2.1, p. 8 and Corollary B.5. [*A Faster Algorithm and a Lower Bound for Computing Gram Matrices*](https://arxiv.org/abs/2612.24224).

Gram-18 uses eighteen general and fourteen Gram products. The lower bound is seventeen. By Corollary B.5, attaining it requires a rank-four skew-symmetric coefficient $`C_t`$ in the off-diagonal output identity (5).

The literature check through 30 December 2026 found no complete resolution of the stated target.
