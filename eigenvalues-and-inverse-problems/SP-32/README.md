# SP-32 — Distinct eigenvalues on complementary sparsity patterns

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The two complementary support patterns must be controlled together even though the edge weights can be chosen independently. A universal estimate would constrain spectral compression by sparsity.

## Problem statement

Write $`q(G)`$ for the minimum number of distinct eigenvalues of real symmetric matrices with unrestricted diagonal and off-diagonal support exactly $`G`$. Is $`q(G)+q(\overline G)\le n+2`$ for every $`n`$-vertex graph except $`P_4,P_5,\overline{P_5}`$ and the double star with two leaves at each center?

## Relevance

The number of distinct eigenvalues controls exact Krylov termination. SP-10 concerns rank, a different spectral invariant.

## References and status check

Levene, Oblak & Šmigoc (2018), Conjecture 1.2. [*A Nordhaus-Gaddum conjecture for the minimum number of distinct eigenvalues of a graph*](https://arxiv.org/abs/1807.06436).

**Editorial formulation.** Known for trees and further families. The two-eigenvalue theorem in [arXiv 2611.09111](https://arxiv.org/abs/2611.09111) covers sparse complements. It does not give the general sum bound. [SP-10](../../eigenvalues-and-inverse-problems/SP-10/README.md) minimizes rank. Here the objective counts distinct eigenvalues.

The literature check through 30 December 2026 found no complete resolution of the stated target.
