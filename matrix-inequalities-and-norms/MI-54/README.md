# MI-54 — Best exponential decay in the trace deficit

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD permanents  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The projection examples suggest a sharp exponent, but a general contraction need not split into small independent blocks. The optimum would connect spectral mass to a fundamental matrix polynomial.

## Problem statement

Find the largest constant $`c`$ for which every complex Hermitian $`0\preceq A\preceq I`$ satisfies

```math
\mathop{\mathrm{per}}\nolimits(A)\le\exp[-c\,\mathop{\mathrm{tr}}\nolimits(I-A)].
```

Is the optimal $`c`$ equal to $`\log 2`$?

## Relevance

A sharp estimate would quantify how much the permanent can be concentrated on a low-dimensional spectral subspace.

## References and status check

Kripner et al. (2026), Theorem 1.3 and Example 6.2, remaining constant. [*Linear Trace-Deficit Decay for Permanents of Positive Semidefinite Contractions*](https://hexagonmath.org/pdf/2610.00270v1).

**Editorial formulation.** This AI-assisted preprint gives $`c=1/68`$. A direct sum of rank-one two-by-two projections with every entry $`1/2`$ forces $`c\le\log 2`$. The earlier conjecture asked only for positivity of $`c`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
