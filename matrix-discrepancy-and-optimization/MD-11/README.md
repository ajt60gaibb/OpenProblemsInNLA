# MD-11 — A solver for mixed positive semidefinite constraints

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Controlling both extremal eigenvalues through normalized exponential gradients imposes stringent access and iteration constraints. A solution would connect scalable semidefinite optimization to preconditioner design.

## Problem statement

For nonzero PSD $`P_i`$ and PSD $`C_i`$ of orders at most $`d`$, $`i\le n`$, put $`P(w)=\sum_iw_iP_i`$, $`C(w)=\sum_iw_iC_i`$, and $`\rho=\max(1,\max_i\|C_i\|_2/\|P_i\|_2)`$. Find nonzero $`w\ge0`$ with $`\lambda_{\max}P(w)\le(1+\varepsilon)\lambda_{\min}C(w)`$ or certify infeasibility with multiplier one. Can this be done in $`\mathop{\mathrm{poly}}\nolimits(\log(2nd\rho),1/\varepsilon)`$ iterations, each using a constant number of vector operations and approximate normalized exponential gradients for $`P(w)`$ and $`-C(w)`$ with the tolerances and argument bounds of (44)?

## Relevance

A positive answer would accelerate several preconditioner constructions in which each constraint is a weighted sum of PSD matrices.

## References and status check

Jambulapati et al. (2023), Appendix D, Def. 3 and Assumption 1. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** The restriction on each iteration is essential. Footnote 9 flags a flaw in an earlier claim. Recent work at [arXiv 2611.30805](https://arxiv.org/abs/2611.30805) concerns linear constraints. Requiring a nonzero weight vector excludes the vacuous homogeneous solution.

The literature check through 30 December 2026 found no complete resolution of the stated target.
