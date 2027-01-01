# RA-59 — A tropical certificate for generic rank constraints

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The forest condition must arise from a common set of vertex labels, a global constraint on local edge choices. A converse would turn a generic rank test for matrix completion into a combinatorial certificate.

## Problem statement

Let $`d\ge1`$ and let $`E`$ be a bipartite entry pattern whose polynomials $`(x_i^\top y_j)_{ij\in E}`$ in the coordinates of indeterminate $`d`$-vectors are algebraically independent over $`\mathbb C`$. Must there be labels $`c_v\in\mathbb R^d`$ of coordinate sum zero such that each edge $`uv`$ has a unique maximizing coordinate of $`c_u+c_v`$ and the edges with any one maximizer form a forest?

## Relevance

Such labels would give a combinatorial certificate that generic observed entries admit a complex rank-at-most-$`d`$ completion.

## References and status check

Brakensiek et al. (2024), Def. 5.1 and Conj. 5.4. [*Rigidity matroids and linear algebraic matroids with applications to matrix completion and tensor codes*](https://arxiv.org/abs/2405.00778).

**Editorial formulation.** Sufficiency is proved, as is necessity for $`d=1,2`$. Results on maximality of abstract matroids address a different assertion.

For necessity the remaining dimensions are $`d\ge3`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed counterexample uses 60 observed entries of a $`10\times13`$ matrix with $`d=3`$. Eliminating 48 observations reduces the remaining test to a matrix of determinant $`-2`$, giving transcendence degree 60 over $`\mathbb C`$ and 59 in characteristic two. A forest certificate would yield distinct leading monomials over every field, contradicting this drop even without the coordinate-sum restriction.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
