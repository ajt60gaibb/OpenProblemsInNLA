# SP-71 — Height of an integer change of basis

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Short solutions of the intertwining equations can all be singular. Finding the sharp size of an invertible witness would calibrate the bit complexity of verifying similarity over the rationals.

## Problem statement

For rationally similar integer matrices $`A,B`$ of order $`n`$ and maximum absolute entry at most $`H`$, determine the worst-case minimum of $`\|S\|_{\max}`$ over nonsingular integer $`S`$ satisfying $`AS=SB`$. How does the sharp exponent of $`H`$ grow with $`n`$?

## Relevance

A small witness would certify spectral equivalence without manipulating algebraic eigenvalues.

## References and status check

Abrams et al. (2022), §6, question 4. [*On Eigenvalue Gaps of Integer Matrices*](https://arxiv.org/abs/2212.07032).

**Editorial formulation.** This version asks for the sharp height exponent. Rational solutions can be cleared of denominators. The witness need not be unimodular, and crude height bounds from linear equations leave the optimal exponent undetermined.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For fixed $`n`$, the proposed worst-case minimum height has order $`H^{\max(n-1,2n-4)}`$. The upper bound combines Jordan chains from polynomial minors with a divided difference of the characteristic polynomial. For $`n\ge3`$, a pair of nilpotent matrices with coprime parameters forces divisibility of the same nonzero entry. Using Alon and Vũ’s binary matrices, the note also proposes logarithmic height of order $`n(\log n+\log H)`$ uniformly for $`H\ge1`$ and large $`n`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
