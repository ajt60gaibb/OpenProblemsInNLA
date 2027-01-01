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

**Editorial formulation.** Independent uniform updates have the proposed bound. The original reshuffling analysis lost a factor of $`n`$ in the worst case. The subsequent sweep bound below addresses this loss.

The December 2026 literature check missed the result of Cai, Altschuler and Diakonikolas cited below.

## An edge count for shuffled Osborne sweeps

[Xufeng Cai, Jason M. Altschuler and Jelena Diakonikolas, Corollary 1, p. 15](https://arxiv.org/pdf/2503.16312v1#page=15) already give the requested result. They allow the permutation to change arbitrarily between sweeps and prove $`O(m\epsilon^{-1}\log\kappa\min\{\epsilon^{-1},d\})`$ arithmetic operations, with $`d`$ the directed graph diameter. Irreducibility supplies balanceability. In particular the bound holds for every sequence of reshuffles.

The note gives a short proof without the diameter refinement. Let $`M`$ and $`B`$ denote the entry sum and one-norm imbalance at the start of a sweep. Take $`r_i,c_i`$ immediately before visiting $`i`$ and set

```math
L=\sum_i|r_i-c_i|,\qquad T=\sum_i(r_i+c_i),\qquad
D=\sum_i(\sqrt{r_i}-\sqrt{c_i})^2.
```

Updating replaces both sums by $`\sqrt{r_ic_i}`$, so the sweep decreases $`M`$ by $`D`$ and changes entries by a total absolute amount $`L`$ counted update by update. Each edge is read at each endpoint. Its first reading equals its initial weight and its second differs only by the change at the first endpoint. Thus $`B\le2L`$ and $`T\le2M+L`$. Cauchy–Schwarz gives $`L^2\le2DT\le D(4M+2L)`$. If $`B>\epsilon M`$ and $`0<\epsilon\le2`$, then $`D/M>\epsilon^2/(16+4\epsilon)\ge\epsilon^2/24`$. The product around any positive directed cycle is invariant, so $`M`$ stays above the smallest initial positive entry. There are at most $`24\epsilon^{-2}\log\kappa`$ unsuccessful sweeps, each costing $`O(m)`$ using adjacency lists.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MD-14 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
