# IE-42 — How much worse can complete pivoting be on an orthogonal input?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Orthogonality restricts attainable Schur complements, and the comparison couples two different elimination paths. Sharp examples would clarify how representative orthogonal growth tests are.

## Problem statement

For $`\mathcal C\subseteq GL_n(\mathbb R)`$ put

```math
c_n(\mathcal C)=\sup_{A\in\mathcal C}[\rho_{\mathrm{complete}}(A)-\rho_{\mathrm{partial}}(A)].
```

Each $`\rho`$ divides the largest absolute intermediate entry including the input by $`\|A\|_{\max}`$ in exact elimination, with ties broken by the first eligible pivot in column-major order. Does $`c_n(O(n))\ge c\,c_n(GL_n(\mathbb R))`$ hold for an absolute $`c>0`$ and all sufficiently large $`n`$?

## Relevance

The comparison isolates the cost of changing pivot strategies on the same system from the effects of ill-conditioning.

## References and status check

Peca-Medlin (2024), §4.2.1, Table 3 and Fig. 4. [*Growth factors of orthogonal matrices and local behavior of Gaussian elimination with partial and complete pivoting*](https://arxiv.org/abs/2308.16146).

**Editorial formulation.** Numerical searches support comparable orders. The reverse difference has exponential growth and is better understood. [IE-05](../../linear-systems-and-elimination/IE-05/README.md) asks about partial pivoting alone. This formulation fixes a deterministic tie convention.

The literature check through 30 December 2026 found no complete resolution of the stated target.
