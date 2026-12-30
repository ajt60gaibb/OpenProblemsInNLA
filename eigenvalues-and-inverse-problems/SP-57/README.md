# SP-57 — Can small quaternion transform blocks eliminate boundary outliers in two dimensions?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A single transform must handle noncommuting stencil coefficients and two-dimensional boundary effects with bounded block sizes. A sharp obstruction would guide preconditioner design for quaternionic convolutions.

## Problem statement

For the $`n\times n`$ square grid, does there exist a fixed block size bound $`b`$ and quaternion unitary transforms $`U_n`$, independent of the stencil, such that every fixed finite Hermitian convolution stencil with quaternion coefficients and uniformly positive complex Fourier symbol has the following property? For its zero-boundary Toeplitz section $`A_n`$, form $`P_n`$ by retaining only prescribed diagonal blocks of $`U_n^*A_nU_n`$ of sizes at most $`b`$ and transforming back. For every $`\varepsilon>0`$, only $`O(1)`$ eigenvalues of $`P_n^{-1}A_n`$ lie outside $`[1-\varepsilon,1+\varepsilon]`$.

## Relevance

A fixed upper bound on the number of exceptions is stronger than convergence of the bulk spectrum and would support fast Krylov preconditioning.

## References and status check

Lailoune, Loi and Serra-Capizzano (2026), §6, topological-obstruction question, bounded-block formulation. [*Weyl distributions, spectral properties, and circulant approximation results for quaternion block multilevel Toeplitz matrix sequences*](https://arxiv.org/abs/2511.22422).

**Editorial formulation.** The authors construct circulant approximating classes. They identify the extension of multilevel impossibility results to quaternionic preconditioning as a further problem.

The literature check through 30 December 2026 found no complete resolution of the stated target.
