# IE-41 — Finding both diagonal scalings of a rectangular matrix

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Left weights change the geometry in which the right scaling is chosen. Handling the coupling at sparse multiplication cost would benefit rectangular least-squares preconditioners.

## Problem statement

Given a sparse real full-column-rank $`m\times n`$ matrix $`A`$, let $`\kappa_*=\inf_{L,R}\kappa_2(LAR)`$ over positive diagonal $`L,R`$. For fixed $`0<\varepsilon<1/2`$, can one find $`L,R`$ attaining at most $`(1+\varepsilon)\kappa_*`$ with probability $`0.9`$ in $`\widetilde O((m+\mathop{\mathrm{nnz}}\nolimits A)\mathop{\mathrm{poly}}\nolimits(\kappa_*))`$ arithmetic operations? Allow logarithms of $`\kappa_2(A)`$ and of the dynamic range of near-optimal scalings.

## Relevance

Joint row and column scaling preserves sparsity and can reduce conditioning more than either side alone.

## References and status check

Jambulapati et al. (2023), §1.1, footnote 3 and Thms. 1–2. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** The near-linear methods treat one set of weights at a time. The combined optimization admits a generic SDP approach in [arXiv 2209.00809](https://arxiv.org/abs/2209.00809). The runtime target formalizes the proposed extension to joint scaling.

The literature check through 30 December 2026 found no complete resolution of the stated target.
