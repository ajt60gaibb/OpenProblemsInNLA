# PF-15 — Worst-case extension complexity of an arbitrary polygon

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Nonnegative rank  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Lean verified  
**Last checked:** 2027-01-01

**Rating rationale:** A worst-case construction must handle very uneven edge geometry while keeping the number of nonnegative factors small. The result would quantify compression for a basic family of rank-three matrices.

## Problem statement

Determine the growth of the maximum real nonnegative rank among facet–vertex slack matrices of all convex $`n`$-gons. In particular, is it $`O(\sqrt n)`$?

## Relevance

This is a worst-case compression problem for a geometric class of ordinary rank-three matrices whose regular examples are unusually easy.

## References and status check

Shitov (2026), introduction and main bound, residual growth question. [DOI 10.1112/plms.70137](https://doi.org/10.1112/plms.70137).

The paper gives an upper bound $`147n^{2/3}`$. Generic polygons give lower bounds of order $`\sqrt n`$.

## Resolution — 1 January 2027

**Lean verified, square-root order.** Minrui Xu gives matching worst-case
bounds in [*The extension complexity of polygons is of square-root order in the worst case*](https://doi.org/10.5281/zenodo.25666351), released 27 December 2026.
For convex $`n`$-gons, the maximum real nonnegative rank of a slack matrix
is $`\Theta(\sqrt n)`$. The proof allows arbitrary geometry and the
submission discloses AI assistance. [Submission #567](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/567).

### Lean proof and verification evidence

- [`PolygonXC.affineWidth_of_chainBound`](https://github.com/nuodeng33/open-math-lean-studies/blob/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC/Lean/PolygonXC/GlobalColumns.lean#L99-L104), with `PolygonXC.Blocks.chain_bound` at $`C=84`$, gives a common nonnegative factor of width at most $`168\sqrt n+5`$ for all affine functions nonnegative on the given $`n`$ points.
- [`PolygonExtensionComplexity.worst_bounds`](https://github.com/nuodeng33/open-math-lean-studies/blob/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC/Lean/PolygonXC/Worst.lean) gives the lower bound $`\sqrt{8n}-3`$ and upper bound $`168\sqrt n+6`$ for worst-case extension complexity over convex $`n`$-gons.

For the upper bound in PF-15, apply the first theorem to each facet slack
function and collect its nonnegative coefficient vector as a column.
This factors the vertex–facet matrix, and transposition gives the catalog
convention. For the lower bound, write a polygon as $`P=\{x:Hx\le b\}`$.
A nonnegative factorization of its facet–vertex slack matrix as $`UV`$
produces an extension $`b-Hx=Uz`$, $`z\ge0`$, with one inequality per
factor column. Nonnegativity implies that each projected point lies in
$`P`$, and the columns of $`V`$ lift the vertices, so the projection is
all of $`P`$. After removing zero columns of $`U`$, each component of
$`z`$ is bounded by a polygon slack divided by a fixed positive entry
of $`U`$. Thus this is a bounded extension, and the formal lower
bound also bounds the nonnegative rank from below.

The catalog matched the pinned declarations to the slack-matrix target.
The [verification log](https://github.com/nuodeng33/open-math-lean-studies/blob/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC/Verification/verify.log)
records a clean build and fresh replay of 64 modules with Lean 4.37.1,
[Mathlib `58f6e1ab`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf),
and only `propext`, `Classical.choice` and `Quot.sound`. [Reproduction commands](https://github.com/nuodeng33/open-math-lean-studies/tree/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC#reproduce-the-checks).
