# SP-64 — Nonresonance for a circular complex potential

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Locally Toeplitz spectra  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Competing analytic action functions can agree without an obvious symmetry of the tridiagonal coefficients. Excluding persistent ties would clarify when an explicit switching expansion gives a spectral limit.

## Problem statement

For the Dirichlet tridiagonal with diagonal $`V(j/N)=-i\exp(3\pi i j/(2N))`$ and two constant neighboring diagonals $`\alpha>0`$, can distinct admissible switching histories in the sense of Shapiro, Definition 10.1 and Theorem 10.6, have equal action costs throughout any nonempty open energy set? Prove exclusion for all $`\alpha`$ or construct a persistent tie.

## Relevance

This is the missing hypothesis in an explicit prediction of the complex spectrum from competing exponential contributions.

## References and status check

Shapiro (2026), Corollary 10.16 and §11. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

The circular-arc computation gives the switching coefficients. Pointwise determinant tests support the expansion but cannot rule out an open set of tied costs. The definitions of the costs and histories are those in §10.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed nonresonance proof differentiates the holomorphic actions for Shapiro’s admissible histories and expresses the derivatives as path integrals on a two-sheeted surface. Continuation around a branch point identifies the endpoint sheets. With at most two crossings, the remaining ambiguity reduces to a nonzero integral along the horizontal cut, which would exclude an open set of ties for every $`\alpha>0`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
