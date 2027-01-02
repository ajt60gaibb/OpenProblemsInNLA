# SP-18 — The correct loss for repeated inverse powers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Krylov methods  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Repetition of a pole couples successive approximation errors. A sharp comparison would tell users of inverse-power filters when a Lanczos approximation can lose many digits relative to a Krylov best fit.

## Problem statement

For integer $`q\ge2`$ and real SPD $`A`$ with $`\kappa_2(A)\le K`$, determine the sharp dependence on $`q,K`$ of the worst ratio of the $`k`$-step Lanczos error for $`A^{-q}b`$ to the best Euclidean error from $`\mathcal K_{k-q+1}(A,b)`$, over all $`k\ge q`$ and nonzero denominators.

## Relevance

It tests whether deterioration under repeated inverse application is truly exponential.

## References and status check

Amsel et al. (2023), Theorem 4, §§4.1 and 5. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

**Editorial formulation.** The exponential product estimate is far above observed losses. The Stieltjes result [arXiv 2608.07160](https://arxiv.org/abs/2608.07160) does not include general repeated poles.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed exact-arithmetic estimate bounds the ratio by $`1+\mathrm e\sqrt{K/q}`$ for every $`K>1`$ using nonnegative resolvent coefficients in a signed Lanczos basis. It predicts sharp order $`1+\sqrt{K/q}`$ for $`K\ge4`$ and exponential decay in $`q`$ for fixed $`1< K<4`$. The latter estimate reduces the worst case to relative polynomial approximation of $`\sum_{j=1}^q K^{j-1}x^{-j}`$ on $`[1,K]`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
