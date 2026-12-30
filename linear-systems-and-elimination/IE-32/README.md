# IE-32 — Solving a square Gaussian system faster than multiplication

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Exploiting the typical singular spectrum to beat every multiplication-based bound would have implications for the exponent of matrix multiplication itself.

## Problem statement

For an $`n\times n`$ standard real Gaussian matrix and an arbitrary right-hand side, can one attain inverse-polynomial relative residual with high probability at an arithmetic exponent strictly below the matrix multiplication exponent $`\omega`$?

## Relevance

This would separate a canonical average-case solve from general dense factorization.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.8. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The problem concerns direct access. Worst-case matvec lower bounds do not give a lower bound for this distribution. A strict exponent saving would also imply $`\omega>2`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
