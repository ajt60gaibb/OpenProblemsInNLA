# SP-62 — Do generic polynomial bands have limiting spectra on arcs?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Locally Toeplitz spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Exceptional bands can destroy convergence, so a generic theorem must also control the size of the exceptional set. Such a result would give a spectral model for nonnormal variable-coefficient discretizations.

## Problem statement

Fix lower and upper bandwidths $`p,q\ge1`$ and degree $`s\ge1`$. Choose complex polynomials $`a_{-p},\ldots,a_q`$ of degree at most $`s`$, setting other bands to zero. For Lebesgue-almost every coefficient vector, do the eigenvalue counting measures, normalized by $`N`$, of $`[a_{j-i}((i+j)/(2N))]_{i,j=0}^{N-1}`$ converge weakly to a probability measure supported on finitely many real-analytic arcs and points?

## Relevance

A limit on curves can differ fundamentally from the planar eigenvalue law predicted by freezing the coefficients.

## References and status check

Shapiro (2026), Conjecture 1.2(a,b), polynomial specialization. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

**Editorial formulation.** The paper treats a class of tridiagonal symbols and gives an exceptional polynomial example with no weak limit. This version fixes the meaning of generic within each finite coefficient space.

The literature check through 30 December 2026 found no complete resolution of the stated target.
