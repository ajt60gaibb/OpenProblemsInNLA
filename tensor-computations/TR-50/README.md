# TR-50 — Roundoff in decomposition by commuting extensions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Numerical stability  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Auxiliary eigenproblems may be much worse conditioned than the original decomposition. A precision bound in terms of the latter would make the stability guarantee useful to tensor software.

## Problem statement

Let $`T`$ be a generic real $`n\times n\times4`$ tensor of Frobenius norm one and rank $`n< r\le\lfloor4n/3\rfloor`$. Can Koiran’s commuting-extension algorithm recover its rank-one summands to maximum Frobenius error $`\epsilon`$ after matching, with success probability at least $`0.99`$, using polynomial work and $`\mathop{\mathrm{polylog}}\nolimits(n\kappa/\epsilon)`$ bits of precision? Here $`\kappa`$ is one plus the norm of the pseudoinverse of the differential of addition on the product of rank-one manifolds.

## Relevance

This tests whether the intrinsic conditioning controls accuracy lost in constructing and diagonalizing auxiliary matrices.

## References and status check

Koiran (2025 revision), §1.4 p. 8 and §5, intrinsic-condition target. [*An efficient uniqueness theorem for overcomplete tensor decomposition*](https://arxiv.org/abs/2404.07801).

**Editorial formulation.** The rational bit model and counting eigenvalue calls as primitives do not control real forward error. The complete symmetric case has a different condition measure and algorithm. [arXiv 2211.07407](https://arxiv.org/abs/2211.07407)

The literature check through 30 December 2026 found no complete resolution of the stated target.
