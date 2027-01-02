# PF-20 — Generic extension complexity of hypersimplices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Nonnegative rank  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Openness alone permits a separate full-dimensional region of lower rank. Density would make the size of a nonnegative factorization predictable for generic deformations of this structured polytope.

## Problem statement

Fix $`n\ge6`$ and $`3\le k\le n-3`$. In the real realization space of polytopes with the face lattice of $`\{x\in[0,1]^n:\sum_i x_i=k\}`$, is the locus where the facet–vertex slack matrix has nonnegative rank $`2n`$ dense and open?

## Relevance

It tests the stability of the minimum inner dimension in exact nonnegative factorization under geometric perturbation.

## References and status check

Grande, Padrol and Sanyal (2016), Conjecture 2. [*Extension complexity and realization spaces of hypersimplices*](https://arxiv.org/abs/1601.02416).

**Editorial formulation.** The authors prove openness and nonemptiness, and density at $`k=2`$ and its dual parameter by complementation. The remaining density statement ranges over deformed realizations.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed conclusion is that every realization in the stated range has nonnegative rank $`2n`$. The key case is $`k=3`$, where a factorization with too few terms would force a rank deficit in one family of facet rows. The argument studies the principal triples of their slack forms to exclude that deficit, then uses facet restriction, complementation and induction starting from Grande, Padrol and Sanyal’s bound for $`\Delta_{6,3}`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
