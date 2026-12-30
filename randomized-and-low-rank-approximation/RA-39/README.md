# RA-39 — Dense Schatten norms in one pass

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Streaming matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Lower bounds for real linear measurements do not automatically apply to arbitrary finite-state algorithms. Pinning down the memory cost would separate the effects of dense updates and finite precision in matrix streaming.

## Problem statement

For fixed $`p>2`$ and sufficiently small constant relative error, determine up to logarithms the worst-case bit space of a randomized one-pass algorithm estimating $`\|A\|_{S_p}`$ with success $`2/3`$ under polynomially many signed, polynomially bounded integer updates to entries of an unrestricted $`n\times n`$ matrix.

## Relevance

This separates finite-memory algorithms from dimension bounds for exact-real sketches.

## References and status check

Li & Woodruff (2016), p. 4 after Table 1. [*On Approximating Functions of the Singular Values in a Stream*](https://arxiv.org/abs/1604.08679).

**Editorial formulation.** The source gives a quadratic gap between sparse lower and dense upper space scales. The matching even-$`p`$ measurement results in [arXiv 2202.09797](https://arxiv.org/abs/2202.09797) explicitly distinguish the bit model. Recheck transfers from newer sketching lower bounds.

The literature check through 30 December 2026 found no complete resolution of the stated target.
