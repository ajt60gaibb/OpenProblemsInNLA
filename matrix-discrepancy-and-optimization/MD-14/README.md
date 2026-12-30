# MD-14 — Near-linear work with reshuffled Osborne sweeps

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix balancing  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Reshuffling makes late updates depend on earlier imbalances within each sweep. A sharp work estimate would help choose between two inexpensive ways of scheduling sparse matrix balancing.

## Problem statement

Let $`K\ge0`$ be irreducible with zero diagonal, $`m`$ positive entries and $`\kappa=\sum_{ij}K_{ij}/\min_{K_{ij}>0}K_{ij}`$. Starting at $`K`$, equalize one row sum and the corresponding column sum by diagonal similarity at each step, visiting each index once in a fresh uniform permutation per sweep. Is $`\widetilde O(m\epsilon^{-2}\log\kappa)`$ expected work sufficient for $`\|A\mathbf1-A^T\mathbf1\|_1\le\epsilon\sum_{ij}A_{ij}`$?

## Relevance

This would justify a common way of guaranteeing that each row receives attention while retaining the sparsity cost of independent sampling.

## References and status check

Altschuler and Parrilo (2020), §9 question 2 and Theorem 6.1, reshuffling case. [*Near-linear convergence of the Random Osborne algorithm for Matrix Balancing*](https://arxiv.org/abs/2004.02837).

**Editorial formulation.** Independent uniform updates have the proposed bound. The proved bound for random reshuffling loses a factor of $`n`$ in the worst case. No matching sweep result surfaced.

The literature check through 30 December 2026 found no complete resolution of the stated target.
