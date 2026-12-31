# TR-46 — Length of a nuclear-norm-minimizing decomposition

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A shortest exact representation can have excessive total weight. A sharper bound on the size of a norm-attaining representation would control the cost of storing optimal tensor certificates.

## Problem statement

Determine the asymptotic order, as $`n`$ grows, of the maximum over real $`n\times n\times n`$ tensors of the fewest unit rank-one terms needed in a weighted decomposition whose sum of absolute weights equals the projective nuclear norm.

## Relevance

This bounds the length of optimality certificates for convex tensor regularization.

## References and status check

Friedland (2025), §6(5) and (2.35), cubic-format refinement. [*Tensors, entanglement, separability, and their complexity*](https://arxiv.org/abs/2509.21639).

**Editorial formulation.** Ordinary CP rank gives a quadratic lower bound by dimension counting. Convex geometry gives a cubic upper bound. Nuclear optimality adds a constraint to CP decomposition.

## Solution claim — 2026-12-31

[Issue #529](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/529) by `magna2645` reports the following result and discloses AI assistance.

Let $`L(n)`$ be the largest minimum length of a nuclear-norm-attaining decomposition of a real $`n\times n\times n`$ tensor. The bounds are

```math
1+\binom{m}{2}+\binom{m}{4}+\binom{m}{6}
\le L(n)\le n^3
\qquad\text{if}\quad 1+\binom{m}{2}\le n.
```

Taking the largest such $`m`$ gives $`L(n)=\Theta(n^3)`$. The lower-bound examples are symmetric even though the competing decompositions are unrestricted. The optimal leading constant and the broader question for other formats are outside this claim.

The idea is to expose a face of the nuclear unit ball that has finitely many rank-one tensors but dimension of order $`n^3`$.

**Equality cases.** Let $`E`$ be the space of real symmetric $`m\times m`$ matrices whose diagonal entries are all equal. With the Frobenius inner product it embeds isometrically into $`\mathbb R^n`$ by the dimension assumption. Project three unit vectors orthogonally onto $`E`$, calling the resulting matrices $`X,Y,Z`$. Define $`B=\mathrm{tr}(XYZ)`$ as a trilinear form on the original vectors. Then

```math
|B|=|\mathrm{tr}(XYZ)|
\le\|XY\|_F\|Z\|_F
\le\|X\|_{\mathrm{op}}\|Y\|_F\|Z\|_F\le 1.
```

Equality in absolute value forces all three projections to preserve norm. Applying the same inequality cyclically shows that each matrix has both operator and Frobenius norms one, hence rank one. Thus $`X=\pm uu^\top`$ with $`\|u\|=1`$, and the diagonal constraint forces $`u=s/\sqrt m`$ for a sign vector $`s`$. Likewise for $`Y,Z`$ with unit vectors $`v,w`$. Equality now requires

```math
|\langle u,v\rangle\langle v,w\rangle\langle w,u\rangle|=1.
```

The three lines coincide. The unit rank-one tensors on which $`B`$ takes the value $`+1`$ are therefore precisely

```math
A_s=\left(\frac{ss^\top}{m}\right)^{\otimes3},
\qquad s\in\{-1,1\}^m .
```

**Dimension.** Form a matrix with columns $`A_s`$, allowing the duplicate columns at $`s`$ and $`-s`$. In diagonal and off-diagonal coordinates on $`E`$, the rows are nonzero multiples of the functions $`\prod_{i\in J}s_i`$ for $`|J|=0,2,4,6`$. Every such function occurs, since we can partition $`J`$ into at most three pairs and fill unused slots with the constant diagonal coordinate. Distinct characters are orthogonal on the sign cube. The column span therefore has dimension

```math
D=1+\binom{m}{2}+\binom{m}{4}+\binom{m}{6}.
```

**Length.** The convex hull of the $`A_s`$ has affine dimension $`D-1`$ since they all lie in $`B=1`$. Every point of this hull has nuclear norm one, by its convex representation and the matching lower bound from $`B`$. Absorb weight signs into the rank-one terms of any optimal decomposition. Its weights then sum to one, so each term of positive weight must itself attain $`B=1`$.

For $`D>1`$, the finitely many hulls of at most $`D-1`$ of these tensors have dimension at most $`D-2`$ and cannot cover the whole face. Some point therefore requires at least $`D`$ terms. The case $`D=1`$ is immediate.

For the upper bound, normalize any nonzero tensor to nuclear norm one and take a supporting hyperplane of the nuclear unit ball there. The ball is the convex hull of the compact set of unit rank-one tensors. All terms of positive weight representing the normalized point must belong to the hyperplane. Carathéodory's theorem in dimension at most $`n^3-1`$ gives the upper bound.
