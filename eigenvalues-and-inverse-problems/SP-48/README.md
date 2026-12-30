# SP-48 — Does a Ramanujan base admit a two-sided signing?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral signing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The original adjacency spectrum constrains closed walks, while signing must control both ends of a new spectrum simultaneously. This is a test of whether optimal spectral expansion can survive graph doubling.

## Problem statement

For every connected nonbipartite simple $`d`$-regular graph with $`d\ge3`$ and all adjacency eigenvalues except $`d`$ in $`[-2\sqrt{d-1},2\sqrt{d-1}]`$, can each edge be signed symmetrically so that the resulting adjacency matrix has spectral norm at most $`2\sqrt{d-1}`$?

## Relevance

This would preserve optimal nontrivial spectral bounds in a two-lift of any such base.

## References and status check

Song (2026), §8, question 4, following Xu. [*Bilu–Linial signing counterexamples of arbitrary girth in every degree*](https://hexagonmath.org/pdf/2612.01064v1).

Unrestricted regular graphs can fail the bound even at arbitrarily large fixed girth. The bipartite Ramanujan case has a constructive solution. [arXiv 2609.23855](https://arxiv.org/abs/2609.23855)

The literature check through 30 December 2026 found no complete resolution of the stated target.
