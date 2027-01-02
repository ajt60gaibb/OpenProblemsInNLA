# MI-37 — The projective-plane bound under a total sparsity budget

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Determinants  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A bound using only the total entry count must account for irregular row degrees where the known auxiliary estimate fails. This would extend sharp determinant bounds for sparse binary designs.

## Problem statement

For integers $`r\ge15`$ and $`n\ge1`$, let $`v=r^2-r+1`$. Must every binary $`n\times n`$ matrix with at most $`rn`$ ones satisfy $`|\det A|\le [r(r-1)^{(v-1)/2}]^{n/v}`$?

## Relevance

This would bound the largest volume attainable with a prescribed storage budget, without assuming equal row degrees.

## References and status check

Tripodo (2026), Cor. 2 and Remark 7, extension to larger sparsity budgets. [*Projective-plane determinant bounds for sparse binary matrices*](https://hexagonmath.org/pdf/2610.00457v2).

**Editorial formulation.** The preprint proves the bound for $`3\le r\le14`$ and identifies why its auxiliary inequality fails at 15. Projective planes give sharp examples when available.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed extension of Tripodo’s determinant bound allows nonuniform row and column degrees. Normalizing both sets of degrees gives two local spectral moment estimates. A scalar convexity argument controls the cost of reversing the normalization, yielding a proposed bound in terms of mean degree $`R\ge14`$ and hence the stated integer budgets $`r\ge15`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
