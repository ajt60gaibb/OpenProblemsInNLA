# MI-57 — How large a block gives relative accuracy for a Schur norm?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A convergence rate must apply uniformly to symbols with widely different extremizing blocks. It would specify the matrix dimensions needed to approximate completely bounded multiplier norms.

## Problem statement

For $`1< p<\infty`$, $`p\ne2`$, let $`\nu_m(A)`$ be the induced Schatten-$`p`$ norm of $`[X_{ij}]\mapsto[a_{ij}X_{ij}]`$ with $`m\times m`$ blocks. Determine the sharp growth in $`n`$ and $`0<\varepsilon<1`$ of the least $`m`$ with $`\nu_m(A)\ge(1-\varepsilon)\sup_j\nu_j(A)`$ uniformly over complex order-$`n`$ symbols $`A`$.

## Relevance

This gives a stopping rule with certified tolerance even when no block size attains the limiting norm.

## References and status check

Arhancet (2026), Question 9.5. [Hexagon 2612.00960v1](https://hexagonmath.org/pdf/2612.00960v1).

Compactness gives finiteness. The separation examples give qualitative lower bounds without an explicit dependence on the requested tolerance. Exact attainment at a finite block size is a different question.

The literature check through 30 December 2026 found no complete resolution of the stated target.
