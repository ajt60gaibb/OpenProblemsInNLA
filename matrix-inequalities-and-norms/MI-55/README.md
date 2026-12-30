# MI-55 — How many disjoint-rectangle patterns produce a norm interval?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A small number of layers restricts the possible overlap patterns. Determining the first count that permits a continuum of norms would measure this restriction sharply.

## Problem statement

A basic mask is a union of rectangles $`X_i\times Y_i`$ with the row sets pairwise disjoint and the column sets pairwise disjoint. Find the least $`L`$ for which countable binary masks that are signed sums of $`L`$ basic masks have Schur multiplier norms containing an interval of positive length on $`B(\ell^2)`$.

## Relevance

This ties the combinatorial simplicity of an entry-selection rule to the range of possible operator norms.

## References and status check

Levene (2026), Question 6.4. [arXiv 2611.08419](https://arxiv.org/abs/2611.08419).

The paper narrows $`L`$ to two through five. A single nonzero basic mask has norm one and the tree-based construction uses five.

The literature check through 30 December 2026 found no complete resolution of the stated target.
