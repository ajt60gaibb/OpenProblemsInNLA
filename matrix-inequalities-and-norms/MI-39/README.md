# MI-39 — The equal-weight Ruskai–Audenaert decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The equal weights and identical marginal constraint obstruct ordinary rank reduction by convex interpolation. This affects structured matrix decompositions and the representation of quantum channels.

## Problem statement

Given $`P\succeq0`$ on $`\mathbb C^m\otimes\mathbb C^n`$ with $`\mathrm{Tr}_2 P=I_m`$, is $`P`$ always the average of $`n`$ positive semidefinite matrices of rank at most $`m`$, each with second partial trace $`I_m`$?

## Relevance

This asks for a rank-optimal low-rank decomposition preserving a matrix-valued marginal in every summand.

## References and status check

Kumar and Wolf (2026), Conjecture 1, strong form. [*The Ruskai-Audenaert conjecture & equipartitions of positive operators*](https://arxiv.org/abs/2607.23066).

The strong version holds for $`m=2`$ and several structured classes. The authors obtain the unequal-weight version for $`m=n=3`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
