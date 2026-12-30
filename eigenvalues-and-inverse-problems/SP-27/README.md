# SP-27 — The dimension cost in Davies’ perturbation bound

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A good perturbation has to control all eigenvector directions at once under a single norm budget. The dimension dependence affects backward-stable diagonalization of highly nonnormal matrices.

## Problem statement

Find the smallest order of $`c_n`$ such that every complex $`n\times n`$ contraction $`A`$ and $`0<\delta<1`$ admit $`B=VDV^{-1}`$ with $`D`$ diagonal, $`\|A-B\|_2\le\delta`$ and $`\kappa_2(V)\le c_n/\delta`$. Can $`c_n`$ be bounded uniformly?

## Relevance

A dimension-free answer would put an absolute price on regularizing a nonnormal eigenproblem.

## References and status check

Srivastava (2023), Q8 and equation (9). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The cited Gaussian bound gives $`4n^{3/2}`$. Polynomial conditioning plus efficient perturbation construction as in [IE-07](../../eigenvalues-and-inverse-problems/IE-07/README.md) has different quantifiers.

The literature check through 30 December 2026 found no complete resolution of the stated target.
