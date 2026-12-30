# IE-51 — Can a fixed window exploit a deltoid spectrum?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A short residual history must implicitly reproduce the polynomial behavior near three spectral cusps. An affirmative result would justify using a fixed storage budget for accelerating slow linear fixed points.

## Problem statement

Let $`\Gamma=\{(2z+z^{-2})/3:|z|=1\}`$. For real normal $`W`$ with spectrum on $`q\Gamma`$, $`0< q<1`$, run ordinary sliding-window Anderson acceleration on $`x=Wx+b`$, minimizing the norm of an affine combination of the last $`m+1`$ residuals before applying the fixed-point map. Do fixed $`m`$ and $`c>0`$ give $`\limsup_k\|r_k\|_2^{1/k}\le1-c\sqrt{1-q}`$ for every start and dimension as $`q\uparrow1`$?

## Relevance

The cusps allow rapid polynomial approximation. It is unclear whether residual minimization with limited history can exploit them.

## References and status check

Lerman & Zhang (2026), Thm. 6.5, (6.7) and Supplement S5. [*When Windowed Anderson Acceleration Converges Faster*](https://arxiv.org/abs/2610.30073).

A stationary three-step scheme achieves square-root acceleration on this region. Existing fixed-degree certificates give weaker estimates for ordinary Anderson acceleration. This version asks for the asymptotic factor.

The literature check through 30 December 2026 found no complete resolution of the stated target.
