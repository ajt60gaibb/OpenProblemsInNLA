# IE-39 — Counting exceptional singular values for a space-time circulant preconditioner

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A limiting singular-value law loses the scale of the exceptional set. Recovering that scale would help assess how many modes require correction in fractional time-stepping solvers.

## Problem statement

Fix $`1<\alpha<2`$, $`0<\varepsilon<1`$, $`m=\lceil(n+1)^\alpha\rceil`$, $`\gamma=(n+1)^\alpha/m`$. Set $`g_k=(-1)^k\binom{\alpha}{k}`$ for $`k\ge0`$, zero otherwise. Let $`G=[g_{i-j+1}]_{i,j=1}^n`$, $`C`$ the circulant with first column $`(g_1,\ldots,g_{n-1},g_0)^T`$, and $`S_m`$ the lower shift. For $`A(H)=I_n\otimes(I_m-S_m)-\gamma H\otimes I_m`$, determine the sharp order in $`n`$ of the number of singular values of $`A(C)^{-1}A(G)`$ outside $`[1-\varepsilon,1+\varepsilon]`$.

## Relevance

A quantitative count measures the dimension missed by a bulk clustering result for this fast preconditioner.

## References and status check

Khan et al. (2026), Eq. (4.2), Theorem 4.3 and §7, constant coefficient backward Euler specialization. [*Structure-preserving preconditioning of discrete space-fractional diffusion equations with variable coefficient and θ-Method*](https://arxiv.org/abs/2603.15122).

**Editorial formulation.** The symbol implies $`o(nm)`$ exceptional singular values. The authors ask for quantitative outlier estimates. This formulation fixes unit time, unit space and balanced step sizes.

The literature check through 30 December 2026 found no complete resolution of the stated target.
