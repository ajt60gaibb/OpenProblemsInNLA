# PF-12 — A universal vertex bound for PSD lifts

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The dimension and ranks of the factors can vary together. A bound uniform in both would provide a general lower-bound method for the size of semidefinite programs.

## Problem statement

Is there a universal $`C`$ such that any polytope whose slack matrix factors as $`\mathop{\mathrm{tr}}\nolimits(B_iC_j)`$ with real $`r\times r`$ PSD factors has at most $`2^{Cr}`$ vertices?

## Relevance

This would turn vertex counts into dimension-independent lower bounds for semidefinite representations, including the permutahedron.

## References and status check

Bhardwaj (2026), §8, P2. [*Rank-sensitive vertex bounds for semidefinite lifts*](https://arxiv.org/abs/2610.04498).

The sharper $`2^{r-1}`$ bound fails by a 140-vertex cube section with a size-eight lift. Current general estimates allow a larger exponent.

The literature check through 30 December 2026 found no complete resolution of the stated target.
