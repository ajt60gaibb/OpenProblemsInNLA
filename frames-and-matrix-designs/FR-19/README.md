# FR-19 — Do simplex-edge frames maximize the projection constant?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Projections  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The candidate has a highly symmetric Gram matrix, but a matching upper bound must cover projectors of arbitrarily large order without symmetry. This would settle two concrete projection constants.

## Problem statement

For $`m=6,8`$, let $`G`$ be the Gram matrix of the $`M=\binom{m+1}2`$ normalized edge midpoints of a centered regular simplex in $`\mathbb R^m`$, and $`P_0=mG/M`$. Is $`\sum_{ij}|P_{ij}|/N\le\sum_{ij}|(P_0)_{ij}|/M`$ for every real rank-$`m`$ orthogonal projector of every order $`N\ge m`$?

## Relevance

This identifies concrete optimal sign patterns for an extremal projector norm.

## References and status check

Deregowska and Lewandowska (2026), abstract, simplex-midpoint conjecture. [arXiv 2608.08695](https://arxiv.org/abs/2608.08695).

The midpoint construction gives the lower bound and numerical evidence. The unweighted supremum formula used here is also given in [arXiv 2603.29280](https://arxiv.org/abs/2603.29280)

The literature check through 30 December 2026 found no complete resolution of the stated target.
