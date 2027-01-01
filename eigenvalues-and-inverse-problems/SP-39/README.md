# SP-39 — The exponential rate for rectangular Fourier blocks

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Oversampling changes the extremal singular vectors, so square-block determinant estimates lose information. A sharp rate would predict the numerical precision needed for Fourier extension and extrapolation.

## Problem statement

For $`0<\beta<\alpha<1`$, take a contiguous $`\lfloor\alpha N\rfloor\times\lfloor\beta N\rfloor`$ block $`F_N`$ of the order-$`N`$ discrete Fourier matrix. Prove existence and find the value of $`\lim N^{-1}\log\kappa_2(F_N)`$ as a function of the two aspect fractions.

## Relevance

This is also the smallest-eigenvalue asymptotic for a periodic prolate matrix relevant to Fourier extension.

**Possible first step.** Start with a fixed oversampling ratio. Rectangular Fourier blocks turn the condition number into an extreme eigenvalue problem for a prolate matrix.

## References and status check

Barnett (2020), §5.3. [*How exponentially ill-conditioned are contiguous submatrices of the Fourier matrix?*](https://arxiv.org/abs/2004.09643).

Shah & Urschel establish the square rate and discuss the nearly square case in [arXiv 2604.15135](https://arxiv.org/abs/2604.15135). The target here has unequal limiting fractions.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed limit is $`\int_0^\beta \tanh^{-1}\!\big(\cos(\pi\alpha/2)/\cos(\pi s/2)\big)\,ds`$, with the inverse hyperbolic tangent and natural logarithms. Interpolation on a subset maximizing the Vandermonde determinant turns the rate into a logarithmic potential difference. The calculation accounts for the density cap imposed by the Fourier grid, as in the constrained equilibrium problem of Geronimo and Liechty.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
