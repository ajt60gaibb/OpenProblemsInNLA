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

## Research note — 1 January 2027

The proposed proof derives generic uniqueness among skew-symmetric completions of rank at most $`2d`$ from the deletion tests. After deleting vertex $`i`$, maximal Jacobian rank makes every competing submatrix algebraic over the observations that omit $`i`$. Independence of the omitted vector then yields local changes of basis on its neighbors, which the original kernel equations force to agree globally.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
