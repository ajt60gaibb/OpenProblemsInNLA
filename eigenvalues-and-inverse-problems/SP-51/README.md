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

## Research note — 1 January 2027

The proposed isometry uses $`\sum_j\min(1,s_j(X))=\min_{X=R+N}(\mathrm{rank}(R)+\|N\|_*)`$ to identify stochastic approximation with convergence in the stated distance. Refining finite probability partitions gives the distance identity from deterministic block GLT theory, and completion yields all jointly measurable fields on the same probability space. A singular-value truncation argument handles multiplication even for unbounded symbols.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
