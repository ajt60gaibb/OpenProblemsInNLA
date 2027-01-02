# SP-21 — Stable fast multipole diagonalization of an arrowhead

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Evaluating a secular function accurately near a pole gives limited information about the global orthogonality of reconstructed vectors. The answer would guide stable acceleration of divide-and-conquer eigensolvers.

## Problem statement

For a real symmetric arrowhead of unit spectral norm with arbitrary diagonal poles, give an end-to-end rounding analysis of fast multipole accelerated secular-equation diagonalization. Can it return all eigenvectors and eigenvalues with orthogonality and backward errors at most $`\varepsilon`$ in $`\widetilde O(n^2)`$ work and polylogarithmic precision in $`n/\varepsilon`$?

## Relevance

This merge step controls the practicality of fast divide-and-conquer eigensolvers.

## References and status check

Sobczyk (2025), §5 question 1 and Appendix A. [*Deterministic complexity analysis of Hermitian eigenproblems*](https://arxiv.org/abs/2410.21550).

**Editorial formulation.** This version specifies the accuracy and cost targets. The fast step has a real-RAM analysis. Stabilizing individual secular evaluations leaves accumulated error across deflations and eigenvector reconstruction to control.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed algorithm rounds the arrowhead to a dyadic grid and perturbs repeated poles and zero couplings within the backward error budget. A root-to-pole separation bound then controls both multipole evaluation of the secular function and reconstruction of the normalized eigenvectors. For $`p=1+\lceil\log_2(n/\varepsilon)\rceil`$, the note proposes $`O(p^2)`$ bits of precision and $`O(n^2\,\mathrm{poly}(p))`$ bit operations after reading the input to the required accuracy.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
