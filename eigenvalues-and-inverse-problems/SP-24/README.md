# SP-24 — Minimum eigenvalue separation for symmetric integer matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Integer coefficients impose arithmetic restrictions on tiny gaps that interact with orthogonal diagonalization. Extremal gaps determine how many bits can be needed to isolate symmetric eigenvalues.

## Problem statement

Among real symmetric $`n\times n`$ integer matrices with $`|a_{ij}|\le 2^b`$ and at least two distinct eigenvalues, determine the largest possible $`-\log_2\min_{\lambda_i\ne\lambda_j}|\lambda_i-\lambda_j|`$ up to polylogarithmic factors. Is its growth linear or quadratic in $`n`$ for fixed $`b`$?

## Relevance

The answer controls how much precision is needed to distinguish exact eigenspaces.

## References and status check

Srivastava (2023), Q3 and equation (4). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The general quadratic exponent is essentially attained by nonsymmetric constructions in [arXiv 2212.07032](https://arxiv.org/abs/2212.07032). The survey gives only linear-exponent examples for the Hermitian problem.

The literature check through 30 December 2026 found no complete resolution of the stated target.
