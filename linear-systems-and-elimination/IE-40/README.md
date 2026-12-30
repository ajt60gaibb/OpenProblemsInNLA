# IE-40 — Can the cost of finding a diagonal preconditioner match the solve?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Finding a near-optimal scale involves a sequence of spectral tests on changing operators. Matching the solve cost could make automatic equilibration practical even for one right-hand side.

## Problem statement

Let $`K\in\mathbb R^{d\times d}`$ be SPD, let

```math
\kappa_*=\inf_{D\succ0\,\mathrm{diagonal}}\kappa_2(DKD)
```

and let $`T`$ be the cost of multiplying $`K`$ by a vector, at least $`d`$. For fixed $`0<\varepsilon<1/2`$, can a randomized algorithm with failure probability at most $`1/d`$ find such a $`D`$ with $`\kappa_2(DKD)\le(1+\varepsilon)\kappa_*`$ in $`\widetilde O(T\sqrt{\kappa_*})`$ time?

## Relevance

The target matches the cost of a preconditioned Krylov solve if the best rescaling were supplied.

## References and status check

Jambulapati et al. (2023), Thm. 1, §1.3 under Further work, Appendix D. [*Structured Semidefinite Programming for Recovering Structured Preconditioners*](https://arxiv.org/abs/2310.18265).

**Editorial formulation.** Their runtime has power $`3/2`$ instead of $`1/2`$ in $`\kappa_*`$. Appendix D gives a conditional route. Footnote 9 flags an error in an earlier positive SDP claim.

The literature check through 30 December 2026 found no complete resolution of the stated target.
