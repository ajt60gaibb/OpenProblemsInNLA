# TR-33 — Convergence as the separation rank grows

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Dynamical low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The smallest retained singular value can approach zero as the approximation space grows. Uniform control of the tangent-space error would justify increasing separation rank in evolution solvers.

## Problem statement

For $`u_t-\nabla\cdot(D\nabla u)=f`$ on the unit square with zero Dirichlet conditions and constant symmetric positive definite $`D`$ having nonzero off-diagonal entry, find verifiable regularity and singular-value tail conditions ensuring that rank-$`r`$ Dirac–Frenkel solutions initialized by truncated Schmidt expansions converge to $`u`$ in $`C([0,T];L^2)`$ as $`r\to\infty`$. Assume the constrained flows exist throughout that interval.

## Relevance

It would separate error from restricting the evolving approximation space from error in spatial discretization for anisotropic diffusion.

## References and status check

Bachmayr, Eisenmann, Kieri and Uschmajew (2020), Problem 2.1 and final paragraph before Appendix A, concrete diffusion case. [*Existence of dynamical low-rank approximations to parabolic problems*](https://arxiv.org/abs/2002.12197).

**Editorial formulation.** The subsequent spatial convergence result at prescribed rank leaves the rank limit untreated. [DOI 10.1007/s00211-025-01465-8](https://doi.org/10.1007/s00211-025-01465-8)

The literature check through 30 December 2026 found no complete resolution of the stated target.
