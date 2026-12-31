# TR-32 — Does a symmetric tensor admit a best symmetric Tucker fit?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tucker approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2026-12-31

**Rating rationale:** Averaging optimal projectors over mode permutations can destroy idempotence. A resolution would tell tensor compression methods when they can safely tie all factor spaces together.

## Problem statement

For $`d\ge3`$ and $`1< r< n`$, let $`A\in\mathop{\mathrm{Sym}}\nolimits^d(\mathbb R^n)`$. Can a maximizer of $`\|(P_1\otimes\cdots\otimes P_d)A\|_F`$ over rank-$`r`$ orthogonal projectors always be chosen with $`P_1=\cdots=P_d`$?

## Relevance

This decides whether using a single Grassmann variable can lose accuracy even if the symmetric optimization is solved globally.

## References and status check

Begović Kovač and Kressner (2017), Remark 3.1. [*Structure-preserving low multilinear rank approximation of antisymmetric tensors*](https://arxiv.org/abs/1603.05010).

**Editorial formulation.** Rank one follows from Banach’s theorem. The counterexamples of Mickelin and Karaman concern orthogonal sums of rank-one terms, a stricter model than a Tucker core with arbitrary entries. [arXiv 1906.06407](https://arxiv.org/abs/1906.06407)

## Solution claim — 2026-12-31

A submission by GitHub contributor `magna2645` gives a real
counterexample at $`(d,n,r)=(3,12,4)`$. Identify
$`\mathbb R^{12}=\mathbb H\oplus\mathbb H\oplus\mathbb H`$ as a real
inner-product space and polarize the cubic
$`A(X,X,X)=6\,\mathrm{Re}(xyz)`$ for $`X=(x,y,z)`$.
Projecting the three modes onto their separate summands leaves
$`\mathrm{Re}(uvw)`$. For each of the 16 pairs of quaternion basis
elements $`u,v`$, exactly one basis element $`w`$ gives a nonzero
coefficient, equal to $`\pm 1`$. The squared Frobenius norm is 16.

For a common four-dimensional subspace $`W`$, let
$`B=(\sqrt3/2)A|_{W^3}`$. Write
$`b(u,v)=B(u,v,\cdot)`$ as a vector in $`W`$ and set
$`q(v)=b(v,v)`$. The real gradient of the cubic gives
$`A(X,X,\cdot)=2(\overline{yz},\overline{zx},\overline{xy})`$.
The squared norm is $`4(|x|^2|y|^2+|y|^2|z|^2+|z|^2|x|^2)`$,
at most $`4\|X\|^4/3`$, by quaternion norm multiplicativity and
the elementary bound on the sum of pairwise products.
Projection onto $`W`$ thus gives $`\|q(v)\|\le\|v\|^2`$.
For any orthonormal basis $`e_i`$ of $`W`$,
let $`\tau=\sum_iq(e_i)`$. Pairing the two signs shows that the
12 squared norms $`\|q((e_i\pm e_j)/\sqrt2)\|^2`$ sum to
$`\|B\|_F^2+\|\tau\|^2/2`$. Thus the common-subspace squared norm
is at most 16.

Equality would give $`\tau=0`$ and, by varying the orthonormal
basis, $`\|q(v)\|=\|v\|^2`$. At a unit maximizer $`e`$ of the
odd cubic $`B(v,v,v)`$ this forces $`q(e)=e`$. The self-adjoint
map $`M=b(e,\cdot)`$ has trace zero and eigenvalue one along $`e`$.
For a unit eigenvector $`v\perp e`$ with eigenvalue $`\lambda`$,
the coefficient of $`t^2`$ in
$`\|q(e+tv)\|^2=(1+t^2)^2`$ gives
$`4\lambda^2+2\lambda=2`$. The eigenvalues on $`e^\perp`$ are
therefore $`-1`$ or $`1/2`$. If $`-1`$ has multiplicity $`m`$,
trace zero requires $`1-m+(3-m)/2=0`$, which gives $`m=5/3`$.
This excludes equality and yields a negative answer to TR-32.

The submission discloses AI assistance. The catalog checked the
real-tensor construction and strict inequality in the written argument.
[Submission and full proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/518).
