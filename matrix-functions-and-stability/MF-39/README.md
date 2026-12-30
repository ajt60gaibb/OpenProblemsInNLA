# MF-39 — Variation diminishing at the level of density

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Total positivity  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Coefficients far outside a sampling interval can affect zeros inside it. A uniform density estimate would extend oscillation control for totally positive sampling operators to infinite data.

## Problem statement

Let $`g`$ be a strictly positive Pólya frequency function, $`c`$ a bounded real two-sided sequence, and $`f(x)=\sum_{k\in\mathbb Z}c_k g(x-k)`$ nonzero with isolated zeros. Is the upper Beurling density of its distinct real zeros at most that of the indices where the next nonzero coefficient has the opposite sign?

## Relevance

This would connect a local determinant property of sampling matrices to the asymptotic number of oscillations in their outputs.

## References and status check

Gröchenig (2026), Problem 4.12, upper-density version with isolated zeros. [DOI 10.1007/s44146-026-00264-3](https://doi.org/10.1007/s44146-026-00264-3).

The article establishes equality for certain regularly spaced alternating coefficients. A bound by one for selected kernels does not track lower densities of sign changes.

For either discrete set $`S`$, the upper density is $`\limsup_{R\to\infty}\sup_{x\in\mathbb R}\#(S\cap[x,x+R])/R`$. For sign changes count the index of the first nonzero member of each consecutive opposite-sign pair in the nonzero subsequence.

The literature check through 30 December 2026 found no complete resolution of the stated target.
