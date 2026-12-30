# RA-37 — Does adaptivity help one-sided Schatten norm estimation?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Successive right probes can depend on the previously observed column space, frustrating lower bounds based on fixed measurements. The answer would quantify the cost of working with operators that lack an accessible adjoint.

## Problem statement

For fixed even $`p>4`$, does estimating $`\|A\|_{S_p}`$ to 10% relative error on every real $`n\times n`$ matrix with success probability $`2/3`$ require $`\Omega_p(n^{1-4/p})`$ adaptive queries $`x\mapsto Ax`$ without transpose access?

## Relevance

This tests whether feedback can substitute for an unavailable adjoint.

## References and status check

Halikias, Hochstenbach & Townsend (2026), Schatten norm discussion and conclusion. [*Transpose-free linear algebra*](https://arxiv.org/abs/2606.01335).

**Editorial formulation.** The exponent comes from nonadaptive two-sided linear sketches with one factor set to the identity. The paper proves an adaptive accuracy bound by reduction to rank one. This is a concrete version of its question about dimension dependence.

The literature check through 30 December 2026 found no complete resolution of the stated target.
