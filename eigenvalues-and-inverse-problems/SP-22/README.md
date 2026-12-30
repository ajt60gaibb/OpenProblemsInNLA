# SP-22 — Roundoff in randomized pencil diagonalization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Local splitting errors can accumulate under repeated changes of coordinates on both sides of a pencil. A global bound would clarify the precision required by fast generalized eigensolvers.

## Problem statement

For $`\|A\|_2,\|B\|_2\le1`$, establish or refute the high-probability backward-error guarantee of the inverse-free RPD algorithm on arbitrary complex square pencils using $`\mathrm{polylog}(n/\varepsilon)`$ bits of precision and $`\widetilde O(n^\omega)`$ operations. Require a common pair of left and right factors for the two matrices with normwise errors at most $`\varepsilon`$. In particular, the output should represent $`(A+E,B+F)=(XD_1Y,XD_2Y)`$ with $`X,Y`$ nonsingular, $`D_1,D_2`$ diagonal, and $`\max(\|E\|_2,\|F\|_2)\le\varepsilon`$.

## Relevance

Inverting a nearly singular pencil coefficient can destroy the computational advantage of a fast generalized eigensolver.

## References and status check

Demmel, Dumitriu & Schneider (2023), §7 and Appendix B. [*Generalized Pseudospectral Shattering and Inverse-Free Matrix Pencil Diagonalization*](https://arxiv.org/abs/2306.03700).

**Editorial formulation.** Appendix B controls parts of the algorithm. A full analysis must propagate the subspace errors through every recursive split.

The literature check through 30 December 2026 found no complete resolution of the stated target.
