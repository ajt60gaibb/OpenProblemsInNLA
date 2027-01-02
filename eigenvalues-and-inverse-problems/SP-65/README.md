# SP-65 — Do limits commute for linear interpolation of a potential?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Locally Toeplitz spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Spectral sensitivity may grow faster than the interpolation error shrinks. Interchanging the limits would justify using piecewise-linear potentials to compute nonnormal spectral distributions.

## Problem statement

Let $`V_m`$ interpolate $`V(x)=i(x+x^2)`$ linearly on the uniform mesh of $`m`$ subintervals of $`[0,1]`$. Let $`\mu_N(W)`$ be the normalized eigenvalue measure of the Dirichlet tridiagonal with diagonal $`W(j/N)`$ for $`0\le j< N`$ and both off-diagonals one. Does

```math
\lim_{m\to\infty}\lim_{N\to\infty}\mu_N(V_m)=\lim_{N\to\infty}\mu_N(V)
```

hold, with all limits existing weakly?

## Relevance

Replacing a smooth coefficient by a piecewise linear one is routine in numerical analysis. Corners can change exponentially small mode couplings.

## References and status check

Shapiro (2026), §11, explicit quadratic test case. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

**Editorial formulation.** The preprint asks about switching at junctions and successive piecewise-linear approximations. This test isolates the order of limits. Uniform convergence of potentials supplies only an operator-norm estimate.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The note proposes that all limits exist and that the interpolants yield the law of $`2\cos T+i(X+X^2)`$ for independent uniform $`T\in[0,\pi]`$ and $`X\in[0,1]`$. On each affine piece it uses modified Bessel functions to show that mode coupling at a slope change has order $`1/N`$ for almost every energy. Shapiro’s Main Theorem for the smooth potential then gives a different logarithmic potential on an open set.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
