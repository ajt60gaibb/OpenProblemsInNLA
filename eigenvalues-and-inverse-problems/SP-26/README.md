# SP-26 — Bit complexity of forward diagonalization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Computing the inverse basis accurately can amplify errors across several close eigenvalues. The proposed bit cost would bring fast matrix arithmetic to forward eigenvector computation on exact data.

## Problem statement

Can one return $`D,V`$ approximating an exact normalized eigendecomposition of a diagonalizable $`n\times n`$ integer matrix with $`b`$-bit entries, with relative spectral-norm errors at most $`\varepsilon`$ in $`D,V,V^{-1}`$, using $`\widetilde O(n^{\omega+1}b+n^\omega\log(1/\varepsilon))`$ bit operations? Normalize the columns of the exact eigenvector matrix to unit Euclidean norm, and compare all three outputs to the same exact eigendecomposition.

## Relevance

This asks how much extra it costs to recover eigenvectors of the original matrix.

## References and status check

Srivastava (2023), Q1, equation (1) and Theorem 2.1. [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** A backward error bound allows the input to change. Resolving the tiny gaps of the exact input is the additional requirement here. See [arXiv 2109.13956](https://arxiv.org/abs/2109.13956).

The literature check through 30 December 2026 found no complete resolution of the stated target.
