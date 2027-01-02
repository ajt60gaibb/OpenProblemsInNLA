# MF-37 — Quantifying a Toeplitz starting guess for the Karcher iteration

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix means  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The nonlinear mean mixes jump contributions from several noncommuting symbols. A boundary coefficient would help predict the quality of a symbol-based initialization for matrix-mean iterations.

## Problem statement

For fixed $`k\ge3`$ and piecewise smooth uniformly positive definite Hermitian matrix symbols $`F_i`$ of fixed block size with finitely many jumps, put $`X_n=G(T_n(F_1),\ldots,T_n(F_k))`$ and $`Y_n=T_n(G(F_1,\ldots,F_k))`$, with $`G`$ the equal-weight Karcher mean applied pointwise to symbols. Does $`\|X_n-Y_n\|_F^2/\log n`$ have a finite limit determined solely by the one-sided jump data, and if so what is its formula?

## Relevance

A leading error term would quantify how much accuracy is available before the first large matrix iteration.

## References and status check

Ferri et al. (2026), §§1 and 6, quantitative starting-point problem, jump-symbol specialization. [arXiv 2611.27335](https://arxiv.org/abs/2611.27335).

**Editorial formulation.** The paper gives dimension-independent normalized Schatten estimates and a zero-distributed discrepancy. The proposed logarithmic scaling tests the finer boundary contribution for discontinuous symbols.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

At each jump $`a`$, let $`D_a(s)`$ be the Karcher mean of the linearly interpolated inputs minus the linear interpolation of the two endpoint means. The proposed limit is $`(2\pi^2)^{-1}\sum_a\int_0^1\|D_a(s)\|_F^2/[s(1-s)]\,ds`$. The argument localizes the Toeplitz product error at each jump and estimates the mean from its logarithmic residual without assuming that the blocks commute.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
