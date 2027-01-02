# SP-17 — Inverse interlacing for non-Hermitian compressions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A compression has to realize a whole multiset on one subspace, so independent numerical-range tests lose the joint constraints. Such a criterion would characterize feasible Ritz spectra for projection methods.

## Problem statement

Given a non-Hermitian complex matrix $`A`$ of order $`n`$ and $`1< k< n`$, find a spectral or geometric necessary-and-sufficient test for a multiset of $`k`$ complex numbers to be the spectrum of $`Q^*AQ`$ for some $`Q^*Q=I_k`$, without searching over all subspaces. The objective is an explicit criterion in terms of the matrix data, beyond applying general quantifier elimination to a system in the entries of $`Q`$.

## Relevance

A test would bound what Ritz values can say about a nonnormal operator.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 3.6. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

**Editorial formulation.** Deterministic formulation of the distribution question. Hermitian interlacing and the scalar numerical range are exact. The source lists only partial constraints in general.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed test encodes a compression by a unit decomposable exterior vector. Matching the characteristic polynomial and imposing the Plücker relations gives a coercive quartic whose minimum is zero exactly for feasible spectra. Three trace-form signatures for a sextic perturbation would decide feasibility, at a cost of matrices of order $`5^{2\binom nk}`$. The distribution of Ritz values is a separate question.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
