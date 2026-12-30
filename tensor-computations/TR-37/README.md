# TR-37 — Can the cubic Comon gap grow without bound?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Symmetric tensors  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Copies of one counterexample need not preserve their rank gap under direct sum. The answer would distinguish a bounded overhead from a growing penalty for storing cubic tensors symmetrically.

## Problem statement

Does there exist an absolute $`C`$ such that real Waring rank minus real CP rank is at most $`C`$ for all real symmetric third-order tensors, independently of dimension?

## Relevance

This bounds the storage penalty for imposing full symmetry in a worst-case cubic decomposition.

**Possible first step.** Investigate direct sums of a known gap example. To amplify the gap one needs a lower bound on the symmetric rank of the sum.

## References and status check

Li (2026), Open Problem 7.1. [*Upper Bounds on the Comon Rank Gap of Real Symmetric Third-Order Tensors*](https://arxiv.org/abs/2610.14002).

Gaps of up to three are exhibited in [arXiv 2610.01660](https://arxiv.org/abs/2610.01660). An unbounded fourth-order gap in [arXiv 2611.13823](https://arxiv.org/abs/2611.13823) leaves the cubic case. The question uses exact ranks. [TR-10](../../tensor-computations/TR-10/README.md) concerns border rank.

The literature check through 30 December 2026 found no complete resolution of the stated target.
