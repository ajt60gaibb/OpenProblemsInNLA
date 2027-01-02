# MF-34 — A coefficient test for all powers of a Toeplitz matrix

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Total positivity  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The locations of critical points depend transcendently on the coefficients. A semialgebraic description would give a finite algebraic criterion for infinite divisibility under strict total positivity.

## Problem statement

For $`a_0=0`$ and $`a_1,\ldots,a_4\in\mathbb R`$, is the set where $`[e^{-t a_{|i-j|}}]_{i,j=1}^5`$ has every minor strictly positive for every $`t>0`$ describable by a finite Boolean combination of polynomial inequalities in $`a_1,\ldots,a_4`$?

## Relevance

A coefficient test would avoid solving transcendental equations to certify a whole family of structured matrices.

## References and status check

Fallat, Manjegani and Saeidi Dahaki (2026), §11.4, editorial semialgebraic formulation. [arXiv 2610.38757](https://arxiv.org/abs/2610.38757).

**Editorial formulation.** Proposition 11.8 gives a finite test using at most eleven positive critical points. A nonprincipal minor can fail even when the principal minors pass.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed negative answer uses an affine slice in which a nonprincipal solid minor has a double zero at a positive time. This contact traces a boundary arc. If the arc were semialgebraic, the argument would make the exponential $`e^{-t/10}`$ algebraic over $`\mathbb R(t)`$, a contradiction.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
