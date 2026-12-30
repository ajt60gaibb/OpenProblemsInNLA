# MD-07 — A polynomial-time algorithm for sufficient linear complementarity

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Complementarity  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Known complexity estimates can depend badly on the geometry of a sufficient matrix. Removing that dependence would settle a broad tractability question for constrained optimization and equilibrium computation.

## Problem statement

Given rational $`M,q`$ with both $`B=M`$ and $`B=M^T`$ satisfying $`x_i(Bx)_i\le0`$ for all $`i`$ only if all products vanish, can one find $`z\ge0`$ with $`w=Mz+q\ge0`$, $`z^Tw=0`$, or certify nonexistence, in polynomial bit complexity?

## Relevance

This is the complexity boundary for a broad class of structured pivoting and interior-point problems.

## References and status check

E.-Nagy and Végh (2026), §7. [*Handicap reduction for linear complementarity problems*](https://arxiv.org/abs/2605.10701).

The optimized handicap parameter can still be arbitrarily large. Faster Newton steps improve its influence without providing a general polynomial bound. [arXiv 2611.07815](https://arxiv.org/abs/2611.07815)

The literature check through 30 December 2026 found no complete resolution of the stated target.
