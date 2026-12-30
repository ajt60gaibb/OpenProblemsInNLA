# MD-20 — Can a worst-case sign mask always be nonsingular?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Outside Hadamard orders, the extremal multiplier norm need not correspond to a determinant maximizer. A nonsingular extremizer would connect spectral amplification with the rank structure of the worst masks.

## Problem statement

For $`n\times n`$ real sign matrices $`S`$ define $`r_n=\max_S\max_{\|X\|_2=1}\|S\circ X\|_2`$ with real $`X`$ and spectral norm. For every $`n`$ does some invertible $`S`$ attain $`r_n`$?

## Relevance

This seeks algebraic structure in the masks that cause maximum spectral-norm growth under entrywise sign changes.

## References and status check

Holbrook, Johnston and Schoch (2022), §8, first question. [*Real Schur norms and Hadamard matrices*](https://arxiv.org/abs/2206.02863).

**Editorial formulation.** Maximizing determinant is insufficient already in order seven. Hadamard orders have nonsingular maximizers.

The literature check through 30 December 2026 found no complete resolution of the stated target.
