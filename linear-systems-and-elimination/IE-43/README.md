# IE-43 — Conjugate gradients as the inner solver in SPIR

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Least squares  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Separate triangular solves perturb the effective operator at each step, complicating conjugacy estimates. A bound would support a simple inner iteration for stable sketched least squares.

## Problem statement

Let $`A`$ have full column rank with $`\kappa_2(A)u\ll1`$, where $`u`$ is roundoff. Let $`\widehat R`$ come from Householder QR of $`SA`$, with stable sketch application and distortion at most $`0.9`$ on $`\mathop{\mathrm{range}}\nolimits(A)`$. For $`M=\widehat R^{-\top}A^\top A\widehat R^{-1}`$, does ordinary floating-point CG from zero, applying the four factors separately, deliver $`\|\widehat y-M^{-1}c\|_2\lesssim\kappa_2(A)u\|c\|_2`$ for every $`c`$ within $`O(\log(1/u))`$ steps, with the dimension factors of §6?

## Relevance

The bound would justify a parameter-free least-squares solver with two refinement steps.

**Possible first step.** Track the residual gap when the four factors of the preconditioned matrix are applied separately in finite precision. The Lanczos result gives a benchmark.

## References and status check

Epperly, Meier & Nakatsukasa (2025 revision), Algorithm 3, §4.4 and (6.2). [*Fast randomized least-squares solvers can be just as accurate and stable as classical direct solvers*](https://arxiv.org/abs/2406.03468).

The authors prove stability for a Lanczos inner solver and leave the CG version as a conjecture. The target is forward accuracy of a well-conditioned preconditioned system under inexact applications, distinct from [IE-20](../../linear-systems-and-elimination/IE-20/README.md).

The literature check through 30 December 2026 found no complete resolution of the stated target.
