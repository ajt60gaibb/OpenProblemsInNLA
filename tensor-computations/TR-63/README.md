# TR-63 — Distance degree for two powers of binary forms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor approximation  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The invariant metric can create special intersections at infinity that invalidate generic metric counts. An all-degree formula would give the number of candidate stationary fits in this symmetric model.

## Problem statement

As a function of $`d\ge4`$, determine the number of smooth complex critical points of squared Bombieri–Weyl distance from a generic degree-$`d`$ binary form to the affine cone over the second secant variety of the rational normal curve. Use the bilinear extension of the real metric.

## Relevance

It would predict the size of an algebraic solver for approximation by a sum of two powers.

## References and status check

Gesmundo (2023), Problem 14, invariant metric. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

**Editorial formulation.** The middle catalecticant case at $`d=4`$ gives seven in [arXiv 2306.13464](https://arxiv.org/abs/2306.13464). Increasing the secant order with the degree addresses a different sequence.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed count for the bilinear Bombieri–Weyl metric is $`3\binom{d-1}{2}-2`$ for $`d\ge4`$, agreeing with Panah’s value of seven at $`d=4`$. A Thom–Porteous calculation counts the degeneracy locus over unordered pairs of points of the projective line. The note uses a weighted Hilbert–Burch calculation to subtract the local contribution $`\tfrac32(d-2)(d-3)`$ at each of the two doubled isotropic points.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
