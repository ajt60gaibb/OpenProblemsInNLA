# TR-47 — Dimension loss in products of low-rank tensors

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Hadamard factorizations  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** The expected count accounts for shared coordinate scalings but may miss further tangent-space intersections. A dimension formula would expose redundant parameters in multiplicative tensor models.

## Problem statement

Let $`X\subset\mathbb P^N`$ be any complex Segre–Veronese variety in monomial coordinates, and $`S_j`$ the closure of sums of $`r_j`$ points on its affine cone, projectivized. Is the dimension of the closure of entrywise products $`S_1\star\cdots\star S_m`$ always $`\min\{N,\sum_j\dim S_j-(m-1)\dim X\}`$?

## Relevance

This predicts the true number of parameters in products of low-rank partially symmetric factors.

## References and status check

Antolini, Montúfar and Oneto (2025), §5.1, Conjecture 1. [*Hadamard ranks of algebraic varieties*](https://arxiv.org/abs/2510.05231).

The paper proves broad nondefectivity results and supplies numerical tests for exceptional families including quadratic Veronese varieties. The formula uses actual secant dimensions.

## Solution claim — 2026-12-31

In [Issue #525](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/525),
GitHub contributor `magna2645` gives a counterexample to
[Conjecture 1](https://arxiv.org/pdf/2510.05231v1#page=26) under the
definition in [(4.3)](https://arxiv.org/pdf/2510.05231v1#page=15).
The submission discloses AI assistance. Take

```math
X=\mathrm{Seg}(\mathbb P^1\times\mathbb P^1\times\mathbb P^5)
\subset\mathbb P^{23},\qquad S_1=S_2=S=\sigma_2(X).
```

Group the first two indices to obtain $`4\times6`$ matrices. This preserves
entrywise products and sends $`S`$ into the matrices of rank at most two.
Conversely, the projective column space of a general rank-two matrix is
a general line in $`\mathbb P^3`$. It meets the quadric of rank-one
$`2\times2`$ matrices in two distinct points. Using representatives of
these points as a column basis expresses the tensor as a sum of two
decomposable tensors. Taking closures gives equality, as in
[Catalisano, Geramita and Gimigliano, Theorem 2.4(2)](https://arxiv.org/pdf/math/0609054#page=8).
Thus $`\dim S=2(4+6-2)-1=15`$. Since $`\dim X=7`$, the predicted dimension
is $`\min\{23,2\cdot15-7\}=23`$.

For invertible diagonal matrices $`D,E`$ of orders four and six, the action

```math
(P,Q)\longmapsto(DPE,D^{-1}QE^{-1})
```

preserves both ranks and the entrywise product. When all entries are
nonzero, only scalar $`D`$ and scalar $`E`$ fix the projective pair.
The general fiber therefore contains an orbit of dimension $`4+6-2=8`$.
It follows that

```math
\dim(S\star S)\le 2\dim S-8=22<23.
```

This is the matrix bound of
[Friedenberg, Oneto and Williams, Proposition 4.21, (3)](https://arxiv.org/pdf/1701.03191#page=21).
The extra degree of freedom arises because the four row scalings
need not factor across the two binary indices.
