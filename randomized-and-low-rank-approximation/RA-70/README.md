# RA-70 — Rank dependence of quantum hypergraph sparsification

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Large hyperedges introduce information costs absent for ordinary graphs. A matching lower bound would distinguish the cost of selecting edges from the cost of inspecting their incidences.

## Problem statement

In the weighted edge-incidence oracle and QRAM model, is $`\widetilde\Omega(r\sqrt{mn}/\varepsilon)`$ worst-case quantum time necessary to produce a spectral sparsifier with $`\widetilde O(n/\varepsilon^2)`$ edges and success $`2/3`$ for $`n`$ vertices, $`m`$ hyperedges, maximum size $`r`$, and $`\sqrt{n/m}\le\varepsilon\le1/\sqrt r`$? Preserve $`\sum_e w_e\max_{u,v\in e}(x_u-x_v)^2`$ for all $`x`$ within $`1\pm\varepsilon`$.

## Relevance

It would determine whether reading all vertices in a selected hyperedge is a fundamental cost.

## References and status check

Liu et al. (2025), Thm. 4.1 and §6, second question. [*Quantum Speedup for Hypergraph Sparsification*](https://arxiv.org/abs/2505.01763).

The upper bound matches the graph lower bound for bounded rank. The support improvement in [arXiv 2607.09074](https://arxiv.org/abs/2607.09074) concerns existence, leaving the quantum time question.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For $`n`$ a sufficiently large power of four, $`m=n^3`$, $`r=n/2`$ and $`\varepsilon=n^{-1/2}`$, the note proposes $`\widetilde O(n^3)`$ worst-case quantum time, below the conjectured $`\widetilde\Omega(n^{7/2})`$. The algorithm combines recursive sampling with effective resistance estimates and searches one endpoint position at a time. This challenges a uniform lower bound under the oracle convention that a padded endpoint list can be queried and uncomputed at unit cost per call.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
