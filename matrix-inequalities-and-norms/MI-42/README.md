# MI-42 — Sharp asymptotic Ky Fan gaps for nonsquare truncations

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Proving a positive deficit does not identify a family attaining the best possible deficit. Exact constants would sharpen the extremal theory of leading singular values for graph matrices.

## Problem statement

For every nonsquare integer $`k\ge2`$, determine

```math
\frac{1+\sqrt k}{2}-\lim_{n\to\infty}n^{-1}\max_A\sum_{j=1}^k s_j(A),
```

over zero-diagonal symmetric binary $`n\times n`$ matrices, with singular values decreasing.

## Relevance

The gap quantifies a structural loss in extremal leading singular mass caused by discrete entries and symmetry.

## References and status check

Lin (2026), Problem 7.1 and Prop. 2.8, sharp-gap specialization. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

**Editorial formulation.** A formalization reports strict positivity for all nonsquare $`k`$ and explicitly leaves optimal values open. [paper](https://the-omega-institute.github.io/trureturing-mdbook/Problems/nikiforov-2015-ky-fan-asymptotic-gap.html)

The literature check through 30 December 2026 found no complete resolution of the stated target.
