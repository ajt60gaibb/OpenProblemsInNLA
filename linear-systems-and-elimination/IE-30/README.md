# IE-30 — How far can one average the condition number?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A sharp threshold would identify how little spectral information a dense solver needs and connect the cost of solving to Schatten estimates. Lower bounds must cover algorithms that read the entire matrix.

## Problem statement

For general nonsingular real $`n\times n`$ matrices, find the infimum of $`p>0`$ allowing a solve of $`Ax=b`$ to inverse-polynomial relative residual in $`\widetilde O(n^2\bar\kappa_p)`$ real arithmetic operations, where $`\bar\kappa_p=(n^{-1}\sum_i(\sigma_i/\sigma_n)^p)^{1/p}`$ and $`\sigma_n`$ is smallest. Decide endpoint attainment.

## Relevance

A few large singular values can make the usual condition number a poor predictor of work.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.6. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The survey gives the dense guarantee for $`p>1/2`$ and a different sufficient exponent for positive semidefinite systems. [KE-01](../../linear-systems-and-elimination/KE-01/README.md) asks for a sparse outlier bound.

The literature check through 30 December 2026 found no complete resolution of the stated target.
