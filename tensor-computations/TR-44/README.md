# TR-44 — Detection below the asymmetric tensor spectral threshold

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Statistical tensors  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A small low-degree likelihood ratio limits only a restricted family of tests. Controlling all efficient tests would resolve a key assumption behind several computational lower bounds.

## Problem statement

Fix $`d\ge3`$, $`B>(d-2)/2`$. Can any uniform randomized polynomial-time test distinguish iid standard Gaussian noise in a side-$`p`$ tensor from noise plus $`p^{d/4}(\log p)^{-B}\bigotimes_{j=1}^d u_j`$, with both errors vanishing, for independent uniform sign vectors normalized to unit length?

## Relevance

This tests a hardness assumption behind tensor cut norm approximation.

## References and status check

Tang, Han and Zhang (2026), Conjecture 2 and (27)–(31). [*From Reverse Detection--Estimation Gaps to Computational Lower Bounds for Norm Approximation*](https://arxiv.org/abs/2604.00966).

Proposition 2 controls the low-degree likelihood ratio. Excluding all polynomial-time tests requires an additional argument.

The literature check through 30 December 2026 found no complete resolution of the stated target.
