# SP-60 — Which variable bands give exactly normal finite sections?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Exact normality requires cancellation in the interior and at each truncated boundary. Symbol-level tests would identify structured families amenable to unitary eigensolvers.

## Problem statement

Fix a bandwidth $`b`$ and complex analytic coefficient functions $`a_k`$ near $`[0,1]`$ for $`|k|\le b`$, taking all other $`a_k`$ zero. Give necessary and sufficient conditions directly on the functions, independent of $`n`$, for $`[a_{j-i}((i+j)/(2n))]_{i,j=0}^{n-1}`$ to be normal for every sufficiently large $`n`$.

## Relevance

A structural criterion would identify when eigenvalue perturbations can be controlled without estimating an eigenbasis for each mesh.

## References and status check

Bourget, Alvarez Loya and McMillen (2016), Problem 1, analytic banded case. [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084).

**Editorial formulation.** The symmetry $`a_{-k}=\overline{a_k}`$ gives the Hermitian case. Normality of the finite sections has boundary constraints that are absent from the scalar pointwise symbol.

The literature check through 30 December 2026 found no complete resolution of the stated target.
