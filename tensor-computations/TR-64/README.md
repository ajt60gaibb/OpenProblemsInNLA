# TR-64 — Detecting the null cone of a three-tensor

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor scaling  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An orbit can approach zero through highly ill-conditioned transformations. A polynomial bit bound for the decision problem would settle a central feasibility question in tensor scaling.

## Problem statement

Given a dense rational three-tensor $`T`$ of arbitrary dimensions, can one decide in deterministic polynomial bit time whether $`\inf_{A,B,C}\|(A\otimes B\otimes C)T\|_F=0`$ for complex determinant-one changes of basis?

## Relevance

The decision is the feasibility test behind scaling all three matricizations to uniform normalized Gram matrices.

## References and status check

Bürgisser et al. (2017), §8, three-mode formulation. [*Alternating minimization, scaling algorithms, and the null-cone problem from invariant theory*](https://arxiv.org/abs/1711.08039).

**Editorial formulation.** Approximate balancing with polynomial dependence on inverse accuracy does not decide the exact problem at exponentially small gaps. See [arXiv 2102.06652](https://arxiv.org/abs/2102.06652). Here one orbit is zero. This special case underlies the more general orbit-intersection problem.

The literature check through 30 December 2026 found no complete resolution of the stated target.
