# SP-30 — The spectral boundary of monotone Markov matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Stochastic monotonicity links every row to its neighbors, constraining the attainable complex eigenvalues jointly. Extremal matrices would give tests for inverse spectral problems in ordered Markov chains.

## Problem statement

Describe the boundary of the set of individual eigenvalues of real $`n\times n`$ row-stochastic matrices whose row tail sums $`\sum_{j\ge t}a_{ij}`$ are nondecreasing in $`i`$ for every $`t`$, for arbitrary $`n\ge5`$. Give realizing matrices for the boundary.

## Relevance

The allowable complex eigenvalues restrict oscillatory modes of order-preserving chains.

## References and status check

Vagenende, Verbeken & Guerry (2025), Theorem 5.2 and conclusion. [*Eigenvalue regions and realising monotone stochastic matrices*](https://arxiv.org/abs/2502.01314).

Reduction to the unrestricted region in order $`n-1`$ gives an outer bound. The December paper [arXiv 2612.28469](https://arxiv.org/abs/2612.28469) settles order four, which is excluded here.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed construction writes monotone chains as mixtures of deterministic nondecreasing maps. Passing to first differences and fixing a complex eigenvector reduces radial maximization to a linear program with at most $`2(n-1)`$ active maps. Cylindrical algebraic decomposition then gives a finite, potentially expensive description by algebraic arcs and realizing mixtures, with a separate test for a possible segment on the negative real axis.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
