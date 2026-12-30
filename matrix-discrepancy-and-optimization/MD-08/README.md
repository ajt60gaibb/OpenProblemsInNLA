# MD-08 — Is the optimal complementarity handicap hard to approximate?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A hardness reduction must survive optimization over every positive row scaling. The result would delimit what equilibration can achieve for path-following methods in complementarity problems.

## Problem statement

Let $`h(M)`$ be the least $`\kappa\ge0`$ such that $`x^TMx+4\kappa\sum_i\max(0,x_i(Mx)_i)\ge0`$ for all real $`x`$. On rational matrices with finite $`h(M)`$ set $`h_*=\inf_{D>0\ \mathrm{diagonal}}h(DM)`$. Is there a fixed $`c>1`$ for which distinguishing $`1+h_*\le t`$ from $`1+h_*\ge ct`$ for rational $`t\ge1`$ is NP-hard?

## Relevance

This asks whether one can estimate the best effect of diagonal preconditioning before solving a complementarity system.

## References and status check

E.-Nagy and Végh (2026), Definition 1.1 and §7, editorial gap formulation. [*Handicap reduction for linear complementarity problems*](https://arxiv.org/abs/2605.10701).

**Editorial formulation.** Hardness is known for the unscaled parameter. A family with exponential original handicap has optimized infimum zero, so that reduction needs more work.

The literature check through 30 December 2026 found no complete resolution of the stated target.
