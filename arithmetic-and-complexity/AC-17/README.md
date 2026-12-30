# AC-17 — A semidefinite bound on graph tensor rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Asymptotic tensor rank  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A vector relaxation of a cut has to bound tensor powers over arbitrary fields. Such a link would let convex optimization certify the complexity of whole families of graph contractions.

## Problem statement

For each finite simple graph $`G`$, form $`T_G`$ by putting $`\sum_{i=1}^2 e_i\otimes e_i`$ on each edge and grouping factors at each vertex. Over every field, is

```math
\log_2\widetilde R(T_G)\le\max_{\|u_i\|=1}\frac12\sum_{ij\in E}(1-u_i^Tu_j)
```

for real unit vectors, where $`\widetilde R`$ denotes asymptotic CP rank under grouped powers?

## Relevance

A computable semidefinite relaxation would bound the cost of repeated tensor contractions.

## References and status check

Zhou, restated by Tomar (2026), Remark 8.19 and §10.2. [*Euclidean prices for tensors and graphs*](https://aixiv.online/pdf/2612.01066v7).

Small graphs support the bound under the spectral hypotheses in the paper. A subsequent conditional mixing estimate addresses expanders without proving the SDP inequality. [Hexagon 2612.04669v1](https://hexagonmath.org/pdf/2612.04669v1)

For bipartite graphs a bipartition flattening has rank $`2^{|E|}`$, equal to the elementary expansion bound. Assigning opposite unit vectors on the two sides attains the SDP value $`|E|`$. This leaves graphs with odd cycles.

The literature check through 30 December 2026 found no complete resolution of the stated target.
