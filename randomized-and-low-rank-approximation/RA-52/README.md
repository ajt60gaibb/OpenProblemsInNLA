# RA-52 — All edge effective resistances without an expansion promise

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Graph Laplacians  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A slowly mixing graph can contain edge resistances controlled by several scales of connectivity. Uniform estimates would improve a basic primitive for Laplacian solvers, random spanning trees and graph sampling.

## Problem statement

Fix $`0<\varepsilon<1`$. Given a connected positively weighted undirected graph with $`m`$ edges and Laplacian $`L`$, can a randomized algorithm estimate every $`b_e^\top L^\dagger b_e`$ simultaneously to relative error $`\varepsilon`$ with high probability in $`\widetilde O(m/\varepsilon)`$ time, where $`b_e`$ is the signed edge incidence vector?

## Relevance

These diagonal quantities determine leverage-score sampling and edge importance.

## References and status check

Dwaraknath, Karmarkar & Sidford (2023), concluding paragraph, p. 26. [*Towards Optimal Effective Resistance Estimation*](https://arxiv.org/abs/2306.14820).

**Editorial formulation.** The paper attains this time on expanders. Fast estimation for selected pairs or bounds containing a mixing-time factor do not yield the stated worst-case guarantee.

The expander result treats graphs with rapid mixing. The issue is avoiding dependence on a possibly small spectral gap.

The literature check through 30 December 2026 found no complete resolution of the stated target.
