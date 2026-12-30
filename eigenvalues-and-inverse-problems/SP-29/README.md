# SP-29 — Sharp crowding of small singular values under shifts

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The small-ball exponent scales quadratically with the number of collapsing directions, leaving little room for dimension-dependent losses. Uniform estimates would strengthen smoothed analysis of rank and eigenvalue conditioning.

## Problem statement

Let $`M_{ij}`$ be independent real variables with densities bounded by $`K\sqrt n`$ and let $`A`$ be deterministic real of order $`n`$. With singular values decreasing, is

```math
\Pr[\sigma_{n-k+1}(A+M)\le k\varepsilon/n]\le(CK\varepsilon)^{k^2}
```

for all $`1\le k\le n`$ and $`\varepsilon>0`$ with universal $`C`$?

## Relevance

This controls the probability of a numerical nullspace of dimension at least $`k`$.

## References and status check

Banks et al. (2020), Conjecture 7.3. [*Overlaps, Eigenvalue Gaps, and Pseudospectrum under real Ginibre and Absolutely Continuous Perturbations*](https://arxiv.org/abs/2005.08930).

**Editorial formulation.** The source allows additional moment hypotheses. The fixed-$`k`$ estimates in [arXiv 2301.04981](https://arxiv.org/abs/2301.04981) have the key exponent, with losses or extra assumptions. Uniformity in $`k`$ is essential.

The literature check through 30 December 2026 found no complete resolution of the stated target.
