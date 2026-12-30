# SP-47 — Can cycle balance predict eigenvalues of non-Hermitian block Toeplitz systems?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Cycle identities constrain the symbol pointwise, whereas symmetrization of the finite matrices must control nearly singular blocks. The result would extend spectral predictions to coupled non-Hermitian discretizations.

## Problem statement

Fix $`k`$ and real $`L^2[-\pi,\pi]`$ functions $`f_{ij}`$. Each off-diagonal $`f_{ij}`$ is zero or has $`T_n(f_{ij})`$ positive definite for every $`n`$, with $`T_n(f)=[\hat f_{r-s}]`$. On every index cycle assume the products of the $`f_{ij}`$ in both directions agree almost everywhere. Do the empirical eigenvalue measures of $`[T_n(f_{ij})]_{i,j=1}^k`$ converge to the average over uniform $`\theta`$ of the empirical eigenvalue measure of $`[f_{ij}(\theta)]`$?

## Relevance

This would reduce spectral prediction for large nonsymmetric coupled systems to small matrix eigenproblems at individual frequencies.

## References and status check

Adriani and Tento (2026), Conjecture 5.1. [*A note on the spectral distribution of non-Hermitian block matrices with Toeplitz blocks*](https://arxiv.org/abs/2604.03823).

The authors prove the block-tridiagonal case with bounded symbols and strictly positive essential lower bounds on adjacent off-diagonal symbols. Their proof uses uniform geometric-mean estimates. The repository’s [SP-14](../../eigenvalues-and-inverse-problems/SP-14/README.md) treats a scalar symbol.

The literature check through 30 December 2026 found no complete resolution of the stated target.
