# MF-28 — Sharp spectral-norm conditioning of a normal Sylvester equation

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Perturbation theory  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Planar spectral separation allows many relative directions of spectral differences. The sharp constant would directly improve spectral-norm error bounds for Sylvester solves and invariant subspaces.

## Problem statement

Determine the least dimension-independent $`C`$ with $`d\|X\|_2\le C\|AX-XB\|_2`$ for every rectangular complex $`X`$ and normal complex matrices $`A,B`$ of compatible orders, where $`d=\mathrm{dist}(\sigma(A),\sigma(B))>0`$ and the norm is spectral.

## Relevance

This is the worst-case inverse norm of a Sylvester solver after scaling by the spectral gap. SP-07 concerns optimal matching of eigenvalues under additive perturbations.

## References and status check

Seelmann (2013), Theorem 3.1 and Remark 3.2, finite-dimensional form. [*Notes on the sin2Θ theorem*](https://arxiv.org/abs/1310.2036).

**Editorial formulation.** The sharp self-adjoint constant is $`\pi/2`$. The source records a universal upper bound below $`2.91`$ for normal coefficients and asks for the optimum.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed enclosure is $`A_N\le C\le A_N+48/N`$ for $`N\ge4`$. Here $`A_N`$ maximizes a weighted Cauchy matrix nuclear norm times the spectral separation over two disjoint finite grid sets and quantized probability weights. Localization and rounding would give arbitrary accuracy at the cost of a large enumeration. Whether a fixed lattice is extremal remains open.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
