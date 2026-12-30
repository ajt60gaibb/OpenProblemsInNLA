# PF-06 — Attainment of the maximal cp-rank bound

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive factorizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A boundary point of the completely positive cone must force every nonnegative Gram representation to use all available columns. This would settle the sharp size of the representation along an infinite family.

## Problem statement

Let $`p_n`$ be the largest minimal column count of an entrywise nonnegative real $`B`$ representing a completely positive $`n\times n`$ matrix as $`BB^T`$. Does $`p_n=\binom n2`$ hold for arbitrarily large $`n`$?

## Relevance

This would determine whether the worst-case storage bound is attained in unbounded dimensions.

## References and status check

Lavi (2026), §7. [*A constant gap for the maximal cp-rank*](https://hexagonmath.org/pdf/2611.01023v1).

The preprint reports an upper bound of $`\binom n2`$ and computer-assisted lower bounds within three columns for $`n\ge14`$. This asks about infinitely many orders, distinct from [PF-04](../../nonnegative-and-positive-factorizations/PF-04/README.md).

The literature check through 30 December 2026 found no complete resolution of the stated target.
