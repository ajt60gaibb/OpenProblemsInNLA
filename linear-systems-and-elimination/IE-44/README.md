# IE-44 — Backward stability of refined LSQR on a nonsymmetric system

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Preconditioning  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Loss of orthogonality changes the LSQR correction before it enters the outer refinement. A stability guarantee would justify a widely available bidiagonalization solver for preconditioned square systems.

## Problem statement

For nonsingular real square $`A`$ with $`\kappa_2(A)u\ll1`$ and $`\kappa_2(AP^{-1})\le C`$, assume backward-stable applications of $`A,A^\top,P^{-1},P^{-\top}`$. Starting at zero, approximately solve $`AP^{-1}y=b-Ax`$ by standard LSQR from zero, then set $`x\gets x+P^{-1}y`$. Can a schedule of these refinements guarantee normwise backward stability in the working precision with $`O(\log(1/u))`$ total LSQR steps?

## Relevance

A stability theorem for the actual bidiagonalization recurrence would justify a practical solver for nonsymmetric problems.

**Possible first step.** Follow one residual recomputation through rounded bidiagonalization and compare the correction to the one obtained from the normal equations.

## References and status check

Epperly, Greenbaum & Nakatsukasa (2025), §1.3 following Thm. 1.1 and §6. [*Stable algorithms for general linear systems by preconditioning the normal equations*](https://arxiv.org/abs/2502.17767).

They obtain the bound for a Lanczos implementation of the normal-equation corrections. Rounding makes its equivalence to LSQR uncertain. The recent study [arXiv 2611.30626](https://arxiv.org/abs/2611.30626) addresses convergence delays and reorthogonalization.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed schedule recomputes the residual and takes one LSQR step from zero per correction. The first Givens solve avoids dividing by the next bidiagonalization coefficient, and the note bounds the resulting residual contraction down to a normwise backward error of $`O_C(d_nu)`$ in $`O_C(\log(1/u))`$ steps. This assumes fixed $`C`$, sufficiently small $`d_nu\kappa_2(A)`$ with $`d_n`$ accounting for dimension factors, and no overflow or underflow. It leaves uninterrupted LSQR outside the analysis.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
