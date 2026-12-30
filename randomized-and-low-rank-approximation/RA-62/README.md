# RA-62 — Unique skew-symmetric completion from redundant local rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The differential detects infinitesimal ambiguity but can miss a second isolated completion. An affirmative result would turn redundant observations into a practical uniqueness test for alternating forms.

## Problem statement

Fix $`d\ge1`$ and a simple graph $`G`$ on $`n\ge2d+1`$ vertices. Suppose that after deleting any vertex, the edge rows with blocks $`(p_v,-p_u)`$ at $`u,v`$ for generic $`2d`$-vectors have the same rank as on the complete remaining graph. Do the observed edges then uniquely determine every generic real skew-symmetric rank-$`2d`$ matrix among skew matrices of rank at most $`2d`$?

## Relevance

This turns local Jacobian rank tests into a global identifiability criterion.

## References and status check

Garamvölgyi et al. (2025), Prop. 8.4 and Conj. 8.5. [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

The paper proves the interpretation through alternating products. Parallel arguments for real Gram matrices use different symmetry. The size restriction excludes vacuous tiny patterns.

The literature check through 30 December 2026 found no complete resolution of the stated target.
