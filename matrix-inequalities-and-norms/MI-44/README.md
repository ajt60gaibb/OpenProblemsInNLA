# MI-44 — Smallest truncated Schatten norm under connectivity

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Connectivity limits how much spectral mass can be moved out of the leading terms. A classification must handle changes in both truncation and exponent across the family of graph adjacency matrices.

## Problem statement

For $`p\ge1`$ and $`2\le k< n`$, determine the minimum of $`(\sum_{i=1}^k s_i(A)^p)^{1/p}`$ and the minimizing matrices among connected simple graph adjacency matrices of order $`n`$, with $`s_i`$ decreasing.

## Relevance

Connectivity excludes the zero matrix and forces a nontrivial lower bound on leading singular mass.

## References and status check

Lin (2026), Problem 7.5. [*Extremal Ky Fan p-k norms of graphs*](https://arxiv.org/abs/2611.26648).

The star minimizes some full-spectrum norms. At fixed $`k`$ a path has bounded objective while the star’s grows as $`\sqrt n`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
