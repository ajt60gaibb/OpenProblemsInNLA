# RA-65 — Fixed-parameter completion near a chordal pattern

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Distance matrices  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A few unknown fill entries can impose coupled algebraic conditions in many cliques. A uniform polynomial exponent would extend tractable distance completion to a natural family of nearly chordal patterns.

## Problem statement

Given partial rational squared distances with specified-entry graph $`G`$, target dimension $`d`$ and binary input length $`N`$, can exact realizability in $`\mathbb R^d`$ be decided in $`f(d,k)N^{O(1)}`$ time, where $`k`$ is the minimum number of edges needed to make $`G`$ chordal?

## Relevance

It would quantify how far efficient exact matrix completion extends beyond chordal sparsity.

## References and status check

Fomin et al. (2026), Thm. 13 and §5. [*Algorithms for Euclidean Distance Matrix Completion: Exploiting Proximity to Triviality*](https://arxiv.org/abs/2603.19447).

The known polynomial exponent depends on fill-in. The separate results for bounded missing entries per row and for clique covers use different parameters.

Theorem 13 gives polynomial time for each fixed fill bound, including the chordal case. A common polynomial exponent independent of the fill bound and the dimension is still needed.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A dimension threshold for chordal fill

The notes separate two low-dimensional cases from a proposed hardness reduction. Find a minimum fill by branching on a chord of an induced cycle. A cycle of length $`p`$ needs at least $`p-3`$ chords in any chordal completion, bounding the branching factor by $`(k+3)^2`$. Assign variables to the $`k`$ added squared distances. On the completed graph it suffices to realize all maximal cliques, since a reverse perfect elimination order allows congruent overlaps to be aligned by Euclidean isometries.

For $`d=1,2`$ impose nonnegative distances and vanishing of all order-$`(d+1)`$ minors of each anchored Gram matrix $`G_{ij}=(D_{oi}+D_{oj}-D_{ij})/2`$. Keep a coefficient-space basis of these equations in at most $`\binom{k+3}3`$ monomials. In dimension two impose the nonnegative principal minors of order two as well. These suffice since the sum and product of the two possible nonzero eigenvalues are then nonnegative. Each triangle with just one unknown squared distance $`x`$ gives $`a+b-2\sqrt{ab}\le x\le a+b+2\sqrt{ab}`$ for the known squared distances $`a,b`$. Keep the strongest endpoints per unknown. Triangles involving at least two unknowns use only the $`2k`$ fill endpoints. This leaves a real feasibility problem with the number of variables, constraints and degrees bounded in $`k`$, amenable to Renegar's fixed-dimensional decision bounds.

For $`d=3`$ the proposed reduction from parameterized Clique uses a finite angle selector. In an orthonormal basis $`Y,W,Z`$ write a unit point $`X=xY+yW`$, $`u=x+y`$, $`w=x-y`$. Prescribing squared distances from an auxiliary point to $`Y,W,X`$ of

```math
\frac{(p-1)^2+q^2}{2},\quad
\frac{(p+1)^2+q^2}{2},\quad
\frac{3+p^2+q^2}{2}-L
```

amounts to $`|L-u-pw|\le q|1-u|`$, since the first two constraints describe a circle perpendicular to $`Y-W`$. The notes use supporting chords of a short circular arc to select prescribed rational half-angle coordinates. Labels have distinct positive angle differences and sums larger than every difference. Pairwise selectors allow precisely differences corresponding to edges. The proposed fill cost for $`t`$ labels is $`O(t^2)`$ by completing the common vertices and adding one edge per selector. Extra common orthogonal directions are used for fixed $`d>3`$. The selector and fill argument needs independent verification, and the negative conclusion would assume $`\mathrm{FPT}\ne\mathrm{W[1]}`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-65 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
