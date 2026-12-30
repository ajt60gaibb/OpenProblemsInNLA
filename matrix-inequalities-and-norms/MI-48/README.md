# MI-48 — Exact stabilization of block amplification

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A nearly optimal block size can diverge as the tolerance shrinks. A way of preventing that escape would give a stopping criterion for exact multiplier norm calculations.

## Problem statement

Fix $`1< p<\infty`$, $`p\ne2`$, and $`A=(a_{ij})\in\mathbb C^{n\times n}`$. Let $`\nu_m(A)`$ be the Schatten-$`p`$ induced norm of $`[X_{ij}]\mapsto[a_{ij}X_{ij}]`$ on $`m\times m`$ blocks. Must $`\sup_m\nu_m(A)`$ be attained at a finite $`m`$ for each $`A`$? Can the level depend only on $`n,p`$?

## Relevance

This asks if one exact finite optimization suffices to compute a multiplier’s completely bounded norm.

## References and status check

Arhancet (2026), Questions 9.1–9.2. [Hexagon 2612.00960v1](https://hexagonmath.org/pdf/2612.00960v1).

The construction rules out any polynomial universal bound in $`n`$. Compactness supplies uniform finite approximation for fixed sizes and tolerances.

The literature check through 30 December 2026 found no complete resolution of the stated target.
