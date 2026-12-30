# SP-67 — Counting positive eigenvalues with a known gap

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A lower bound must exclude algorithms that use the same queries to locate the positive subspace and estimate its dimension. This bears on both numerical inertia estimation and matrix-function trace algorithms.

## Problem statement

Given an exact matvec oracle for a real symmetric $`n\times n`$ matrix with spectrum in $`[-1,-g]\cup[g,1]`$, $`0< g<1/2`$, is $`\Omega(1/(g\varepsilon))`$ work in matvecs necessary in the worst dimension to estimate the number of positive eigenvalues within a factor $`1\pm\varepsilon`$, $`0<\varepsilon<1/4`$, with probability $`2/3`$? Allow adaptive randomized algorithms.

## Relevance

This tests whether the costs of approximating a spectral projector and estimating its trace must multiply.

## References and status check

Dereziński, Epperly & Meyer (2026), closing questions, p. 12 and Thm. 2.4. [arXiv 2602.04842](https://arxiv.org/abs/2602.04842).

**Editorial formulation.** The theorem gives additive bounds. This is a concrete specialization of the proposed relative spectral-sum lower bound to the discontinuous projector function. It concerns arbitrary gapped inputs and a multiplicative count.

The literature check through 30 December 2026 found no complete resolution of the stated target.
