# TR-61 — Recovering nearly twice as many generic cubes as variables

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Symmetric decomposition  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Coinciding factors can introduce dependencies in the equations used for generic recovery. A successful method would handle symmetric overcomplete decomposition from third moments.

## Problem statement

For every fixed $`0<\epsilon<1`$, given $`T=\sum_{i=1}^r a_i^{\otimes3}`$ with Zariski-generic $`a_i\in\mathbb R^n`$ and $`r=\lfloor(2-\epsilon)n\rfloor`$, is there a polynomial-time algorithm in the exact linear algebra model to recover all the cubes up to permutation?

## Relevance

The symmetry links the three mode factors. This defeats arguments establishing independent genericity of intermediate subspaces for ordinary CP decomposition.

## References and status check

Kothari, Moitra and Wein (2024), §2.4, final question. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

Their generic guarantee for three independent lists does not include the diagonal specialization. Algorithms for random symmetric sign factors cover a different model. [arXiv 2612.07768](https://arxiv.org/abs/2612.07768)

The asymptotic guarantee is required for all sufficiently large $`n`$ at each fixed $`\epsilon`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed algorithm splits each vector into a fixed number of leading coordinates and a tail, then applies the Koszul–Young flattening of Kothari, Moitra and Wein to the resulting partially symmetric subtensor. The key observation is that the row and column rank conditions involve separate pairs of lists and remain generically compatible when the two tail lists coincide. A matrix pencil recovers the tail lines, and a linear solve restores the individual cubes for fixed $`\epsilon`$ and sufficiently large $`n`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
