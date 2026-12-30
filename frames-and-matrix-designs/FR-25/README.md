# FR-25 — Can a local maximum of entrywise one-norm fail to be flat?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Unitary optimization  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Necessary stationarity conditions must distinguish flat matrices from nonglobal critical points with degenerate curvature. The answer would clarify when local optimization can construct unitary designs reliably.

## Problem statement

If $`U`$ locally maximizes $`\sum_{ij}|U_{ij}|`$ on the complex unitary group $`U(n)`$, must $`|U_{ij}|=1/\sqrt n`$ hold throughout?

## Relevance

This would rule out suboptimal local maxima in a simple optimization method for finding complex Hadamard matrices.

## References and status check

Banica and Nechita (2017), p. 5, Almost Hadamard Conjecture. [*Almost Hadamard matrices with complex entries*](https://arxiv.org/abs/1702.02220).

**Editorial formulation.** Recent analysis and numerical tests in low orders still describe this as conjectural. [Hexagon 2611.00632v1](https://hexagonmath.org/pdf/2611.00632v1)

The literature check through 30 December 2026 found no complete resolution of the stated target.
