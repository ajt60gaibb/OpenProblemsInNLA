# SP-51 — Does stochastic approximation give a complete random GLT symbol calculus?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Stochastic discretizations  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A product can amplify rare large singular values when passing to a stochastic limit. A complete calculus would give reusable symbol rules for discretizations with random coefficients.

## Problem statement

On a standard probability space, start from fixed-block generalized locally Toeplitz (GLT) sequences selected on finite measurable partitions, with deterministic GLT symbols on each part. Close their matrix–symbol pairs under stochastic approximation as in Definition 3 and joint convergence of symbols in measure. After identifying sequences whose empirical singular-value laws converge in probability to a point mass at zero, is the symbol map an isometric star-algebra isomorphism onto all jointly measurable matrix fields modulo null sets, when distance on the matrix side is $`\limsup_n\mathbb E[N_n^{-1}\sum_j\min(1,s_j(A_n-B_n))]`$ for order $`N_n`$, and on symbols it is the analogous integral with normalized phase-space measure?

## Relevance

An affirmative result would permit random coefficients and low-rank exceptional events to be propagated through products and adjoints in a single calculus.

## References and status check

Serra-Capizzano (2025), RP 1, Definition 3 and proposed Theorem 3, finite-partition construction. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

**Editorial formulation.** The paper proposes a stochastic transfer principle. Here the construction asks for simultaneous algebra operations and recovery of the full random symbol, which is stronger than recovering a scalar limiting law.

The literature check through 30 December 2026 found no complete resolution of the stated target.
