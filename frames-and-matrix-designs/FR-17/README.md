# FR-17 — Discreteness of irrational frame-energy minimizers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Frame optimization  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Irrational powers preclude a direct polynomial reduction, and a minimizing measure might have accumulating support points. A discreteness theorem would justify finite-dimensional searches for optimal frames.

## Problem statement

For $`d\ge2`$ and irrational $`p>2`$, must every probability measure $`\mu`$ minimizing $`\iint |x^Ty|^p\,d\mu(x)d\mu(y)`$ on the real unit sphere in dimension $`d`$ have finite support?

## Relevance

A positive answer would reduce a continuous correlation design to a finite weighted Gram matrix.

## References and status check

Park (2026), §1.3, irrational remainder of the discreteness question. [*Finite-rank rigidity and Nash-curve discreteness for correlation potentials*](https://arxiv.org/abs/2610.40475).

Finite-rank rigidity gives conditional results for irrational powers. Rational exponents admit polynomial identities unavailable here. See also [arXiv 2609.32973](https://arxiv.org/abs/2609.32973)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The note proposes a stronger statement for every irrational $`p>0`$. Any subset of the real unit sphere on which $`|x^Ty|^p`$ is a positive semidefinite kernel would be finite. The second variation puts the support of a minimizer in this class. The proposed proof extends an accumulating set to a complex analytic germ, then uses the impossibility of a zero of irrational order to continue the germ beyond a purported bound.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
