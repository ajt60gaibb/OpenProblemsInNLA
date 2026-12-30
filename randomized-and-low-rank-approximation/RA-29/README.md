# RA-29 — Deterministic reconstruction of a bounded PSD matrix

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Positive semidefiniteness links unseen entries through a common Gram representation, but continuous entries allow a much richer set of completions than binary data. Efficient deterministic recovery would inform the design of kernel approximations.

## Problem statement

Can deterministic adaptive entry queries to an arbitrary real positive semidefinite $`A\in[-1,1]^{n\times n}`$ produce any representation of $`\widetilde A`$ with $`\|A-\widetilde A\|_2\le\varepsilon n`$ using $`\widetilde O(n/\varepsilon)`$ entries for $`0<\varepsilon<1`$?

## Relevance

It tests whether positive semidefiniteness allows linear dependence on inverse accuracy without randomization.

## References and status check

Bhattacharjee et al. (2024 version), question following Thm. 10. [*Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra*](https://arxiv.org/abs/2305.05826).

**Editorial formulation.** The paper attains this scale for binary PSD inputs and proves a lower bound even for estimating the spectrum. A general deterministic reconstruction would be stronger than eigenvalue estimation alone.

The literature check through 30 December 2026 found no complete resolution of the stated target.
