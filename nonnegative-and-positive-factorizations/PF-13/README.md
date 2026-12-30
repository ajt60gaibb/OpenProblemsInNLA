# PF-13 — Can a size-four PSD lift have nine polygon vertices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The remaining vertex counts still admit continuous families of configurations. Deciding their feasibility would locate a sharp threshold for small planar semidefinite lifts.

## Problem statement

Does any convex polygon with at least nine vertices have a slack matrix $`M_{ij}=\mathop{\mathrm{tr}}\nolimits(B_iC_j)`$ with real $`4\times4`$ PSD factors?

## Relevance

This finite problem tests how the geometry of planar projections constrains the ranks and incidences of Gram factors.

## References and status check

Bhardwaj (2026), §8, P3. [*Rank-sensitive vertex bounds for semidefinite lifts*](https://arxiv.org/abs/2610.04498).

Constructions reach eight, and a universal size-four bound leaves only nine through twelve vertices to check. This finite cutoff is stronger here than an asymptotic growth estimate.

The literature check through 30 December 2026 found no complete resolution of the stated target.
