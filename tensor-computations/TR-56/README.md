# TR-56 — Moment-map gap for a chain of matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor scaling  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The noncommuting changes of basis can destroy the obstruction seen for diagonal scalings. The gap determines how finely one must resolve a residual to detect instability in this family.

## Problem statement

Orient a path of $`d`$ vertices alternately, with $`d\to d-1`$, one complex $`n\times n`$ matrix per arrow and determinant-one basis changes at vertices. On nonzero tuples scaled to total squared Frobenius norm one, take the traceless part of the incoming minus outgoing Gram sum at each vertex. Is the smallest positive infimum of their combined Frobenius norm over normalized orbits at least $`1/\mathop{\mathrm{poly}}\nolimits(n,d)`$?

## Relevance

This tests whether ordinary scaling algorithms can detect unstable chains at moderate precision.

## References and status check

Franks and Reichenbach (2021), Problem 4.27. [*Barriers for recent methods in geodesic optimization*](https://arxiv.org/abs/2102.06652).

**Editorial formulation.** Theorem 4.25 gives an exponentially small gap for multiple arrows and an exponentially small diagonal weight margin for one arrow. The full group with one arrow is the remaining case.

The literature check through 30 December 2026 found no complete resolution of the stated target.
