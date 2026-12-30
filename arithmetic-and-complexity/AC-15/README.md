# AC-15 — Combining triangular and Gram recursion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Fast matrix products  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Triangular calls change both the arithmetic identities and the relative costs at later levels. Optimizing their interaction could lower the leading constant for structured dense multiplication.

## Problem statement

Can a fixed real $`4\times4`$ block scheme for $`AA^T`$ mixing full products $`XY^T`$, Gram calls $`XX^T`$, and upper-triangle calls $`\mathop{\mathrm{triu}}\nolimits(XY^T)`$ beat the asymptotic cost ratio $`18/35`$ relative to a general Strassen product? Use fixed linear combinations of blocks, recursively specified subroutines and exponent $`\log_2 7`$.

## Relevance

This optimizes the total cost including structured recursive calls. Minimizing the number of full products alone ignores that cost.

## References and status check

Yang & Jang (2026), v2, pp. 3, 8 and 16. [*A Faster Algorithm and a Lower Bound for Computing Gram Matrices*](https://arxiv.org/abs/2612.24224).

The pure Gram construction attains $`18/35`$. An earlier triangular scheme achieves $`22/37`$. The general-product lower bound does not settle the mixed recurrence.

The literature check through 30 December 2026 found no complete resolution of the stated target.
