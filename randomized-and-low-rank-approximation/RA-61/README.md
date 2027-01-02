# RA-61 — Does high connectivity bound generic symmetric and skew rank deficiency?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Connectivity controls graph separation, while the two rank tests measure algebraic dependencies between observations. A uniform bound for both signs would limit ambiguity in two classes of structured completion.

## Problem statement

For each $`d`$, is there a constant $`k_d`$ such that for every $`k_d`$-vertex-connected simple graph on $`n`$ vertices both edge-row matrices with blocks $`(p_v,\pm p_u)`$ in columns $`(u,v)`$ for each edge $`u< v`$ have rank at least $`dn-d^2`$ for generic $`p_u\in\mathbb R^d`$?

## Relevance

This would bound the number of unconstrained degrees of freedom from the observation graph alone.

## References and status check

Garamvölgyi et al. (2025), Conj. 8.1. [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

Bipartite graphs explain why a larger rank is impossible in general. The spanning bipartite route still has a size-dependent connectivity hypothesis in [arXiv 2609.23262](https://arxiv.org/abs/2609.23262).

As explained in §8.1, Theorem 1.3 suffices if the graph contains a sufficiently connected spanning bipartite subgraph. The threshold sought here depends only on $`d`$ for arbitrary graphs.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed threshold $`k_d=2d^2`$ would give rank at least $`dn-d^2`$ for both signs. For sign $`\tau`$ the proof groups local maps into pairs under $`A\mapsto-\tau A^\top`$, applies the agreement lemma from RA-60 at shared vertices and counts the remaining independent constraints in a random vertex order. For $`d=1`$ a spanning tree already suffices.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
