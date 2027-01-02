# TR-49 — Overcomplete decomposition from just three slices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor decomposition  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Three slices offer few independent relations for constructing commuting extensions. An efficient recovery method would push simultaneous matrix factorization beyond the square pencil setting.

## Problem statement

Given three real $`n\times n`$ matrices $`T_k=\sum_{i=1}^r c_{ki}a_ib_i^T`$ with Zariski-generic real factors and $`r=\lfloor1.01n\rfloor`$, can one recover the rank-one summands up to common permutation in polynomial time in the exact linear algebra model allowing eigendecomposition?

## Relevance

This is simultaneous diagonalization with more sources than rows and very few observations. Three slices lie just beyond the matrix pencil regime.

**Possible first step.** With three slices the elementary pencil method runs out of dimensions. Try to characterize the missing part of a commuting extension.

## References and status check

Koiran (2025 revision), §1.2, caveat (ii). [*An efficient uniqueness theorem for overcomplete tensor decomposition*](https://arxiv.org/abs/2404.07801).

Commuting extensions work with at least four slices. The generic Koszul–Young algorithm needs more. With three slices, $`2n+3<2r+2`$ for large $`n`$, so the Kruskal test also falls short. [arXiv 2411.14344](https://arxiv.org/abs/2411.14344)

The asymptotic target concerns all sufficiently large $`n`$. Recovery means finding the rank-one tensors $`a_i\otimes b_i\otimes c_i`$, independent of the scalings of the three factors.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed exact algorithm treats $`r=n+k`$ with $`k=0`$ or $`n\ge4k+2`$, covering the specified rank. An incidence argument identifies the third-factor directions as the only points where a matrix built from the left kernel of a Koszul flattening loses column rank. Wronskian evaluations, polynomial gcds and companion eigendecompositions enumerate the directions in polynomial time, leaving a linear solve for the remaining factors.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
