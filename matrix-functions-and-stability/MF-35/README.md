# MF-35 — Critical exponents of perfect sparsity patterns

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Entrywise powers  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Even small perfect graphs admit nonintegral thresholds. A structural rule would identify admissible nonlinear transformations of sparse covariance matrices.

## Problem statement

For a finite perfect graph $`G`$, determine from its graph structure the infimum of $`s\ge0`$ such that $`A^{\circ p}\succeq0`$ for every $`p>s`$ and every entrywise nonnegative positive semidefinite $`A`$ vanishing on the off-diagonal nonedges of $`G`$.

## Relevance

Such a rule would allow correlation shrinkage that exploits zeros while guaranteeing positive semidefiniteness.

## References and status check

Belton et al. (2020), §4.1, Problem 3. [DOI 10.1090/conm/743/14958](https://doi.org/10.1090/conm/743/14958).

**Editorial formulation.** Chordal and bipartite cases are known. The five-vertex house is perfect and has exponent $`3/2`$, ruling out the old clique-based formula. [arXiv 2612.09089](https://arxiv.org/abs/2612.09089)

The literature check through 30 December 2026 found no complete resolution of the stated target.
