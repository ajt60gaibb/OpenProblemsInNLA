# IE-55 — Does the polynomial obstruction really slow conjugate gradients?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Finite precision  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An approximation obstruction must be realized by consistent rounding errors throughout a specific recurrence. An example would separate finite-precision convergence from exact termination for a central algorithm in scientific computing.

## Problem statement

For arbitrarily large $`\kappa`$ and each sufficiently large fixed $`C`$, are there representable SPD systems of order $`O_C(\log^2\kappa)`$ and condition number in $`[\kappa/2,\kappa]`$ on which standard zero-start Hestenes–Stiefel CG needs $`\Omega(\kappa^{1/5})`$ iterations to halve the initial Euclidean solution error? Use binary round-to-nearest, $`\lceil C\log_2\kappa\rceil`$ significand bits, sequential sums, unbounded exponents and no residual replacement. Require well-defined iterations until the lower bound.

## Relevance

An exponential gap from the exact-arithmetic iteration count would reveal a practical limitation of short recurrences.

## References and status check

Musco, Musco & Sidford (2024 revision), Thm. 3, Cor. 4 and §9. [*Stability of the Lanczos Method for Matrix Function Approximation*](https://arxiv.org/abs/1708.07788).

**Editorial formulation.** The exponent is proved for polynomials stable on small spectral intervals. The actual-iteration formulation fixes an arithmetic model. The exact cycles of [arXiv 2609.08066](https://arxiv.org/abs/2609.08066) occur in a much less accurate arithmetic regime.

The literature check through 30 December 2026 found no complete resolution of the stated target.
