# RA-27 — A Gaussian mean projector bound independent of conditioning

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Relative control in nearly invisible singular directions requires sharp tail estimates even when the leading spectrum is benign. Such control would simplify the analysis of randomized projectors and iterative solvers.

## Problem statement

For a full column rank real $`A`$ let $`P_j`$ project onto the row space of $`G_j A`$ with $`G_j`$ a standard Gaussian matrix of $`j`$ rows, $`P_0=0`$. Put $`r=\|A\|_F^2/\|A\|_2^2`$, $`\gamma=k/\mathbb E\|A(I-P_{k-1})\|_F^2`$ and $`M=\gamma A^\top A(I+\gamma A^\top A)^{-1}`$. If $`r\ge Ck`$, must

```math
(1-c/\sqrt r)M\preceq\mathbb E P_k\preceq(1+c/\sqrt r)M
```

hold for absolute $`C,c`$ regardless of $`\kappa_2(A)`$?

## Relevance

This asks whether Gaussian range sketches have predictable behavior even on arbitrarily weak singular directions.

## References and status check

Dereziński & Rebrova (2023 version), Thm. 3.8 and concluding conjecture. [*Sharp Analysis of Sketch-and-Project Methods via a Connection to Randomized Singular Value Decomposition*](https://arxiv.org/abs/2208.09585).

**Editorial formulation.** The full-spectrum theorem additionally requires $`r`$ to dominate $`\log\kappa_2(A)`$. The Gaussian minimum-eigenvalue estimate in Thm. 3.1 is one-sided. This is a specific Gaussian version of the proposed relaxation.

The existing two-sided result covers the regime where the stable rank also dominates the logarithm of the condition number. The issue is uniformity as the smallest singular value tends to zero.

The literature check through 30 December 2026 found no complete resolution of the stated target.
