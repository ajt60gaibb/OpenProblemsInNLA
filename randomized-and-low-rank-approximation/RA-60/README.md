# RA-60 — Sharp vertex connectivity for bipartite observation matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Connectivity must force independence among rows that reuse the same vector at many vertices. A sharp threshold would certify local identifiability of rectangular low-rank factors directly from the observation pattern.

## Problem statement

For integers $`a,b\ge1`$, take any $`2ab`$-vertex-connected bipartite graph with parts $`X,Y`$. Form one row per edge $`xy`$ with a generic $`b`$-vector $`q_y`$ in block $`x`$, a generic $`a`$-vector $`p_x`$ in block $`y`$ and zeros elsewhere. Must the rank be $`b|X|+a|Y|-ab`$?

## Relevance

When $`a=b`$, this is full generic rank for the differential of low-rank matrix observation.

## References and status check

Garamvölgyi et al. (2025), Conj. 8.3. [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

Theorem 8.2 establishes some threshold. In the equal case the proved sufficient order is cubic and the proposed order quadratic. The paper describes obstructions below the proposed threshold.

The end of §8.2 also records that the proposed threshold holds when $`\min(a,b)=1`$. The unresolved range includes both parameters greater than one.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed proof gives rank $`b|X|+a|Y|-ab`$ by showing that one $`a\times b`$ matrix parametrizes the entire kernel. An agreement lemma counts independent constraints on linear maps that coincide at shared generic vectors. A random ordering then bounds the remaining degrees of freedom using the $`2ab`$ boundary vertices required by connectivity.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
