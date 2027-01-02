# TR-40 — Fully real singular tuples in every format

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Simple real critical points must coexist through all modes up to the complex count. This would fix the worst-case size of a real search for best rank-one approximants.

## Problem statement

For every format $`n_1\times\cdots\times n_d`$, does there exist a real tensor with exactly the generic complex number of simple projective singular vector tuples, all real? In each mode the contraction against the other vectors must be proportional to that mode’s vector.

## Relevance

The answer sets the worst possible count of real stationary candidates for best rank-one approximation.

## References and status check

Gesmundo (2023), Problem 12. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

**Editorial formulation.** Symmetric eigenconfigurations admit a fully real construction. That result controls a single shared vector, whereas here the vectors vary independently.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed construction realizes the full Friedland–Ottaviani count with a strictly positive real tensor. A regular unimodular triangulation of a product of simplices supplies nondegenerate real critical points on nested affine sections. A second scaling transfers these points to products of spheres, where their distinct limits and nonsingular Hessians allow a small generic perturbation preserving all the real projective solutions.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
