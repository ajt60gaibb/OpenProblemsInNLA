# IE-35 — How much growth can the best row ordering avoid?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An ordering must keep the multipliers small while controlling every successive Schur complement. The optimum would give a benchmark for any strategy restricted to row interchanges.

## Problem statement

For each nonsingular real $`A`$ minimize $`\max(\|L\|_{\max},\|U\|_{\max}/\|A\|_{\max})`$ over permutations $`P`$ admitting $`PA=LU`$ with unit lower $`L`$. Determine the order in $`n`$ of the supremum of that minimum.

## Relevance

This is the stability available without any column reordering, even with advance knowledge of the entire matrix.

## References and status check

Shah & Urschel (2026), §3, Theorems 3.1 and 3.4. [arXiv 2608.19189](https://arxiv.org/abs/2608.19189).

**Editorial formulation.** This version asks for a matching lower and upper bound. Volume pivoting gives a quadratic upper bound. Hadamard matrices force at least linear growth along a subsequence. Computing an exact optimizer is separately hard.

The literature check through 30 December 2026 found no complete resolution of the stated target.
