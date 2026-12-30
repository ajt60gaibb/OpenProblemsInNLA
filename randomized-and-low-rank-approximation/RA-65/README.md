# RA-65 — Fixed-parameter completion near a chordal pattern

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Distance matrices  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A few unknown fill entries can impose coupled algebraic conditions in many cliques. A uniform polynomial exponent would extend tractable distance completion to a natural family of nearly chordal patterns.

## Problem statement

Given partial rational squared distances with specified-entry graph $`G`$, target dimension $`d`$ and binary input length $`N`$, can exact realizability in $`\mathbb R^d`$ be decided in $`f(d,k)N^{O(1)}`$ time, where $`k`$ is the minimum number of edges needed to make $`G`$ chordal?

## Relevance

It would quantify how far efficient exact matrix completion extends beyond chordal sparsity.

## References and status check

Fomin et al. (2026), Thm. 13 and §5. [*Algorithms for Euclidean Distance Matrix Completion: Exploiting Proximity to Triviality*](https://arxiv.org/abs/2603.19447).

The known polynomial exponent depends on fill-in. The separate results for bounded missing entries per row and for clique covers use different parameters.

Theorem 13 gives polynomial time for each fixed fill bound, including the chordal case. A common polynomial exponent independent of the fill bound and the dimension is still needed.

The literature check through 30 December 2026 found no complete resolution of the stated target.
