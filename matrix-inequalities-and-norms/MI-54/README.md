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

## Research note — 1 January 2027

The note proposes the stronger inequality $`\mathop{\mathrm{per}}\nolimits(I-B)\det(I+B)\le1`$ for $`0\preceq B\preceq I`$. Taking $`B=I-A`$ and summing $`\log(1+x)\ge x\log 2`$ over its eigenvalues would give the sharp constant $`\log 2`$, attained by the two-dimensional projection with all entries $`1/2`$. The proposed proof combines elimination at a large diagonal entry of $`B(I+B)^{-1}`$ with a Gaussian moment bound in the remaining case.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
