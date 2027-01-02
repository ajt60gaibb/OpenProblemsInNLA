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

## Research note — 1 January 2027

The proposed deterministic construction merges lists of Gram vectors up a balanced tree, preserving a one-sided bound on each regularized covariance. A matrix exponential potential guarantees a small sublist at every merge, and a final Nyström projection uses $`O(n\log^3(2n)/\varepsilon)`$ entry queries in total. The bound concerns queries only, since selecting a sublist can involve exhaustive search.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
