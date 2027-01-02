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

## Research note — 1 January 2027

The proposed sufficient condition uses the minimum $`a_q`$ of the $`q`$th Schmidt value over time and the maximum $`b_q`$ of the Hilbert–Schmidt tail after rank $`q`$. For infinite rank at every time and the stated Sobolev regularity, the note requires $`\sum_{q\ge1}a_q\log(b_{q-1}/b_q)=\infty`$. Testing with the negative Laplacian gives a rank-independent residual estimate, and a comparison inequality then yields convergence in $`C([0,T];L^2)`$ and $`L^2(0,T;H^1_0)`$ for the assumed flows. Ordinary exponential decay alone does not imply this tail condition.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
