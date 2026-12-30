# AI-17 — How much can a coarse space save on a grid?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

In a distributed solve, a local inverse can use data from nearby grid points. A coarse solve can correct a few global modes. If both pieces were designed optimally, would random diffusion coefficients impose a detectable penalty? Comparing the first two terms separates the bulk cost from an effect of the boundary.

## Proposed problem

On an $`m^2`$ by $`m^2`$ grid let $`A`$ be the nearest-neighbor Dirichlet Laplacian with unit edge weights or with independent weights 1 and 2 of equal probability, including exterior edges. Let $`M=B+UU^T\succ0`$, where $`B\succeq0`$ vanishes beyond grid distance $`m`$ and $`\mathop{\mathrm{rank}}\nolimits U\le m`$. Put $`K_m=\inf_M\kappa_2(A^{1/2}MA^{1/2})`$. The conjecture for both cases is

```math
K_m=\frac{2m}{\pi}-\frac{4\sqrt m}{\pi^{3/2}}+o_{\mathbb P}(\sqrt m).
```

## What an answer would change

The infimum allows both pieces to depend on all conductances. A proof would set a target even for a code that learns its local stencils from the coefficient field. If only the leading constants agree, the first discrepancy would help identify the extra cost of resolving disorder at finite mesh sizes. This question prices conditioning, leaving setup and application costs separate.

## Evidence and obstacles

For unit edges, counting lattice modes gives $`\lambda_{m+1}=(4\pi/m^3)(1+2/\sqrt{\pi m}+o(m^{-1/2}))`$. A degree-$`m`$ polynomial inverse with Chebyshev residual on $`[\lambda_{m+1},8]`$, plus exact correction below it, gives the displayed two terms as an upper bound. The [modulation argument](uniform-grid.md) recovers the leading lower constant on the uniform grid. Ruling out better boundary stencils at the next order remains essential.

## A first test

Resolve the second coefficient on the unit grid. An order-$`\sqrt m`$ improvement over the polynomial construction using a modified boundary stencil would already disprove the proposed expansion.

## Related work

[Al Daas, Jolivet, Nataf and Tournier](https://arxiv.org/abs/2401.03915) control conditioning by selecting local eigenvectors for a Schwarz coarse space. Here the optimization covers all positive local stencils.

<!-- navigation -->
[← AI-16](../AI-16/README.md) · [All AI-generated conjectures](../README.md) · [AI-18 →](../AI-18/README.md)
<!-- /navigation -->
