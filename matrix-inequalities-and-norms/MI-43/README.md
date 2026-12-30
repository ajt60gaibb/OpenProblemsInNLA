# MI-43 — When is a balanced multipartite adjacency matrix extremal?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The optimizer can change as the exponent shifts mass toward the largest singular value. A full classification would locate the transition away from balanced block structure.

## Problem statement

For each fixed $`k\ge4`$, determine all $`1\le p<2`$ for which the balanced complete $`k`$-partite graph uniquely maximizes $`(\sum_{i=1}^k s_i(A)^p)^{1/p}`$ over simple graphs of every sufficiently large order, up to relabeling. Here $`A`$ is the adjacency matrix.

## Relevance

This asks when an extremal matrix has a prescribed rank and block pattern under a change of norm.

## References and status check

Lin (2026), Problem 7.2. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

The author proves the exponent $`\log((k-1)(k-2)/2)/\log(k-1)`$ works. Complete graphs obstruct exponents near two.

The literature check through 30 December 2026 found no complete resolution of the stated target.
