# TR-65 — Can marginal spectra distinguish multiplication from the unit tensor?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Even a separating functional for the reverse inclusion leaves this comparison undecided. The answer would delimit spectral obstructions to representing the matrix multiplication tensor by diagonal tensors.

## Problem statement

For complex tensors write $`\Delta`$ for the closed set of sorted mode-Gram spectra under invertible mode maps and normalization. With $`M_n`$ encoding $`n\times n`$ multiplication and $`U_r=\sum_{i=1}^r e_i^{\otimes3}`$, does $`\Delta(M_n)\subseteq\Delta(U_{n^2})`$ always hold?

## Relevance

Such inclusion would limit what singular spectra can prove about the cost of multiplication. Maximality of the unit tensor would suffice.

## References and status check

Van den Berg et al. (2025), discussion following Corollary 1.5. [*The moment polytope of matrix multiplication is not maximal*](https://arxiv.org/abs/2503.22633).

Theorem 1.4 separates the polytopes in the opposite direction. This asks specifically about multiplication spectra, a weaker test than maximality of the unit tensor. Equality of the entire unit-tensor polytope with the unrestricted one is sufficient but stronger.

For $`n=2`$ the reported maximality of the side-four unit tensor gives the inclusion. The general comparison remains.

The literature check through 30 December 2026 found no complete resolution of the stated target.
