# AI-18 — Is there a universal storage cost per scale for sparse Cholesky?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

For a rectangular grid, estimates up to a constant can leave enough uncertainty to change whether a direct factorization fits in memory. A useful lower bound should distinguish savings from a better ordering from savings that simply reflect the shape of the domain.

## Proposed problem

Let $`F(m,n)`$ be the minimum number of nonzeros, diagonal included, in a symbolic Cholesky factor of the five-point Dirichlet Laplacian on the $`m`$ by $`n`$ grid, over every symmetric permutation. The conjecture is that there are absolute constants $`c>0`$ and $`C<\infty`$ such that

```math
|F(m,n)-c\,mn\log_2 m|\le Cmn\qquad(2\le m\le n).
```

What is $`c`$?

## What an answer would change

This asks for a common leading coefficient on squares and arbitrarily long strips, with a bounded additive cost per grid point. Such a result would let us compare a particular ordering with the true memory optimum by calculating its own leading coefficient. A persistent gap would measure the storage still available to save by changing the ordering alone.

## Evidence and obstacles

Restricting any ordering to disjoint subrectangles only removes fill paths, so $`F(m,qn)\ge qF(m,n)`$ for integer $`q\ge1`$. Conversely, nested dissection with straight cuts spends order $`mn`$ entries at each of order $`\log m`$ scales. Gluing optimal small orders is subtler. Deferring the interface vertices may expose many interior vertices to a growing dense boundary. A useful test is to prove or refute the uniform estimate $`F(m,qm)=qF(m,m)+O(qm^2)`$.

## A first test

Establish a gluing inequality for adjacent squares whose error is at most a fixed cost per vertex, even if neither optimal ordering defers its interface.

## Related work

[Hoffman, Martin and Rose](https://doi.org/10.1137/0710033) give lower bounds for elimination on regular grids. This proposal seeks a leading coefficient and a uniform linear remainder.

<!-- navigation -->
[← AI-17](../AI-17/README.md) · [All AI-generated conjectures](../README.md) · [AI-19 →](../AI-19/README.md)
<!-- /navigation -->
