# TR-42 — Worst-case spectral norm within the statistical lower scale

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor norms  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Cancellation among signed coefficients limits bounds based on entry magnitudes. A sharp certificate would connect worst-case tensor optimization with computational thresholds from statistics.

## Problem statement

For each fixed $`d\ge3`$, can a polynomial-time algorithm approximate $`\max_{\|x\|=1}|\langle T,x^{\otimes d}\rangle|`$ on every symmetric rational tensor of side $`p`$ within multiplicative distortion $`p^{(d-2)/4}(\log p)^{O_d(1)}`$?

## Relevance

This would close a polynomial gap in the quality of rank-one approximation certificates.

## References and status check

Tang, Han and Zhang (2026), §5 and Theorem 2, target up to logs. [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

The paper gives a conditional lower bound near this exponent. Nonnegative or random inputs leave general signed tensors untreated.

The literature check through 30 December 2026 found no complete resolution of the stated target.
