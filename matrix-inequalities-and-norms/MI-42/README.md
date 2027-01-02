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

## Research note — 1 January 2027

The note proposes a finite optimization over weighted symmetric binary matrices of order $`\binom{2d}{d}-1`$, where $`d=1+k+\binom{k+1}{2}`$. A support reduction uses a monochromatic set to vary the weights while preserving the eigenvector constraints. Vertex duplication recovers the graph limit, and real quantifier elimination would give the gap as an algebraic number for each fixed $`k`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
