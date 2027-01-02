# SP-38 — Structured realization with four minimal-index lists

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix polynomials  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Symmetry links the row and column data while also restricting how null-space bases can be embedded. Realization criteria would enable test problems with prescribed structured singularities.

## Problem statement

Given a grade, size, invariant factors including the data at infinity, and minimal indices of the column space, row space and two null spaces, characterize when a complex symmetric polynomial matrix realizes all of them at once.

## Relevance

It asks which singular transfer models can retain reciprocity and specified input and output spaces.

## References and status check

Baragaña, Dopico, Marcaida & Roca (2025), §7. [*Polynomial and rational matrices with the invariant rational functions and the four sequences of minimal indices prescribed*](https://arxiv.org/abs/2505.00699).

**Editorial formulation.** Symmetric specialization of the authors’ structured realization question. Their unrestricted theorem handles all four lists. This is exact prescription, beyond classifying generic bundles.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed exact test first matches the row and column lists and the two null-space lists, requiring the same degree sum for all four. Using the SP-35 factorization $`P=ESE^T`$, it reduces realization to a symmetric matrix $`S`$ of order equal to the normal rank, with $`\deg S_{ij}\le d-\mu_i-\mu_j`$ for column degrees $`\mu_i`$. A Gröbner basis test imposes the minimum orders of vanishing of minors at each specified root and at infinity. The null-space indices enter this final test only through their sum.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
