# TR-55 — Efficient separation for a prescribed tensor’s spectra

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A weak feasibility oracle may need extreme accuracy near a facet. An explicit separating inequality would allow scaling routines to explain why the target spectra are unattainable.

## Problem statement

For rational nonzero $`T`$, let $`\Delta(T)`$ be the closure of the sorted mode-Gram spectra after arbitrary invertible complex mode transformations and Frobenius normalization. Given rational $`p`$, can one certify membership or output a rational strictly separating hyperplane in polynomial bit time?

## Relevance

A separating inequality identifies the obstruction to requested singular values and supports optimization of spectral functionals.

## References and status check

Bürgisser et al. (2018), §1.8, third bullet, exact formulation. [*Efficient algorithms for tensor scaling, quantum marginals and moment polytopes*](https://arxiv.org/abs/1804.04739).

**Editorial formulation.** Weak membership does not produce this separating certificate. The computation of explicit moment polytopes in [arXiv 2510.08336](https://arxiv.org/abs/2510.08336) has no general polynomial guarantee.

The literature check through 30 December 2026 found no complete resolution of the stated target.
