# PF-07 — Real feasibility complexity of cp-rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive factorizations  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A reduction must encode arbitrary real feasibility using only inner products of nonnegative vectors. Success would classify the computational difficulty of exact nonnegative Gram factorization.

## Problem statement

Given rational symmetric $`A`$ and a variable positive integer $`r`$, is deciding $`A=BB^T`$ for $`B\in\mathbb R_+^{n\times r}`$ complete for $`\exists\mathbb R`$ under polynomial-time many-one reductions?

## Relevance

This measures the difficulty of finding a short nonnegative Gram representation when the matrix is fully observed.

## References and status check

Majumdar (2026), §6.1, sharpened decision target. [arXiv 2603.19976](https://arxiv.org/abs/2603.19976).

**Editorial formulation.** Affine side constraints allow a hardness reduction even at rank two. They cannot simply be imposed in the fully specified problem. Membership follows by capping the column count at $`n(n+1)/2`$.

## Solution claim — 2026-12-31

[Issue #526](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/526) by `magna2645` reports the following result and discloses AI assistance.

For variable $`r`$, the decision problem is $`\exists\mathbb R`$-complete. The hardness holds even for positive definite, completely positive integer inputs. Given any nonnegative rational $`m\times n`$ matrix $`M`$, the construction produces such a matrix $`A`$ of order $`N=2(m+n)+8`$ with

```math
\mathrm{cp\!-\!rank}(A)=N+\mathrm{rank}_+(M).
```

All entries of $`A`$ are specified. The factor is real and entrywise nonnegative, with no other constraints.

The idea is to force at least $`N`$ columns of any nonnegative Gram factor to contribute nothing to one rectangular block. The remaining columns must factor that block. The main step is to show that the forced columns also suffice to complete the two diagonal blocks.

**Normalization.** Clear the denominators of $`M`$ by multiplying it by their product to get $`Z`$. Put $`D=1+\sum_{ij}Z_{ij}`$ and $`X=Z/D`$. Then $`X`$ has the same nonnegative rank as $`M`$ and the sum of its entries is strictly below one. We construct a rational matrix $`G`$ and output $`A=DG`$. Positive scaling preserves cp-rank.

**Auxiliary rows.** For each side of size $`d`$ (first $`m`$, then $`n`$), put $`q_d=2d+4`$. Let $`E_d`$ be the unsigned vertex-edge incidence matrix of the complete bipartite graph $`K_{2,d+2}`$, with one modification. In the column for edge $`(1,1)`$, change the entry at its right endpoint from 1 to 2. Thus $`E_d`$ has $`d+4`$ rows and $`q_d`$ columns.

The rows are independent. In a row relation with coefficients $`a_i`$ on the left and $`c_j`$ on the right, the edges with $`j\ge2`$ give $`a_1=a_2=-c_j`$. The two remaining equations $`a_1+2c_1=a_2+c_1=0`$ force all coefficients to vanish. Also, the two left rows sum to the all-ones row. Thus $`\ker E_d`$ has dimension $`d`$ and is orthogonal to the all-ones vector.

**The matrix.** Write $`J_{a,b}`$ for the $`a\times b`$ all-ones matrix. On each side take $`d`$ main rows followed by the $`d+4`$ auxiliary rows. Put $`F_d=J_{d,q_d}`$. The diagonal block of $`G`$ on this side is

```math
G_d=
\begin{pmatrix}
I_d+F_dF_d^\top & F_dE_d^\top\\
E_dF_d^\top & E_dE_d^\top
\end{pmatrix}.
```

The block from the first side to the second is $`X`$ on the main rows and zero everywhere else. Use its transpose in the opposite direction. This specifies $`G`$ completely. Its Schur complement after eliminating all auxiliary rows is

```math
\begin{pmatrix} I_m & X\\ X^\top & I_n \end{pmatrix},
```

because the rows of $`F_d`$ belong to the row space of $`E_d`$. The Schur complement, and hence $`G`$, is positive definite since $`\|X\|_2\le\sum_{ij}X_{ij} < 1`$. All entries of $`DG`$ are integers of polynomial bit length and can be computed in polynomial time.

**Lower bound.** In any nonnegative Gram factor of $`G`$, auxiliary rows for distinct vertices in the same part of a bipartite graph have disjoint supports. Thus a column can witness a positive inner product for at most one edge of that graph. Every edge needs a witness, so the auxiliary rows on this side use at least $`q_d`$ columns.

The two sides' auxiliary supports are disjoint, and a column used by either side's auxiliary rows vanishes on the opposite main rows. Hence at least $`q_m+q_n=N`$ columns make zero contribution to $`X`$. The remaining columns give a nonnegative factorization of $`X`$, proving the lower bound.

**Matching construction.** Write $`X=UV^\top`$ with nonnegative factors of width $`k=\mathrm{rank}_+(X)`$. Balance each nonzero rank-one term $`u_\ell v_\ell^\top`$ by reciprocal scaling so its two vectors have equal $`\ell_1`$ norms. Then

```math
\max\{\|U\|_F^2,\|V\|_F^2\}
\le \sum_{\ell=1}^k\|u_\ell\|_1\|v_\ell\|_1
=\sum_{ij}X_{ij} < 1.
```

For $`X=0`$ use the empty factorization. In $`k`$ shared columns put $`U,V`$ on the respective main rows and zeros on all auxiliary rows.

On each side let $`W`$ denote its shared factor, either $`U`$ or $`V`$. Choose a matrix $`Q`$ whose columns are an orthonormal basis for $`\ker E_d`$, and choose $`R`$ with $`RR^\top=I_d-WW^\top`$. In $`q_d`$ columns used only by this side put $`E_d`$ on its auxiliary rows and

```math
Y=F_d+RQ^\top
```

on its main rows. Every row of $`RQ^\top`$ has squared norm equal to the corresponding diagonal entry of $`I_d-WW^\top`$, hence at most one. Thus $`Y`$ is entrywise nonnegative. Since $`E_dQ=F_dQ=0`$ and $`Q^\top Q=I_d`$,

```math
YE_d^\top=F_dE_d^\top,\qquad
YY^\top+WW^\top=F_dF_d^\top+I_d.
```

This gives the required Gram matrix in $`N+k`$ columns. The matrices $`Q,R`$ are needed only for the existence proof.

**Complexity.** By [Shitov, Theorem 2 and §2](https://arxiv.org/pdf/1606.09068#page=2), deciding whether $`\mathrm{rank}_+(M)\le k`$ is $`\exists\mathbb R`$-hard. The map $`(M,k)\mapsto(A,N+k)`$ gives a polynomial-time many-one reduction.

For membership, conic Carathéodory in the space of symmetric matrices lets us cap the requested width at $`N(N+1)/2`$, even for binary-encoded $`r`$. Zero columns allow padding. The nonnegativity inequalities and Gram equations now give an existential formula of polynomial size.
