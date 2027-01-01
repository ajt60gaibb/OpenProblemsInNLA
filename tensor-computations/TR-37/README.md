# TR-37 — Can the cubic Comon gap grow without bound?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Symmetric tensors  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Copies of one counterexample need not preserve their rank gap under direct sum. The answer would distinguish a bounded overhead from a growing penalty for storing cubic tensors symmetrically.

## Problem statement

Does there exist an absolute $`C`$ such that real Waring rank minus real CP rank is at most $`C`$ for all real symmetric third-order tensors, independently of dimension?

## Relevance

This bounds the storage penalty for imposing full symmetry in a worst-case cubic decomposition.

**Possible first step.** Investigate direct sums of a known gap example. To amplify the gap one needs a lower bound on the symmetric rank of the sum.

## References and status check

Li (2026), Open Problem 7.1. [*Upper Bounds on the Comon Rank Gap of Real Symmetric Third-Order Tensors*](https://arxiv.org/abs/2610.14002).

Gaps of up to three are exhibited in [arXiv 2610.01660](https://arxiv.org/abs/2610.01660). An unbounded fourth-order gap in [arXiv 2611.13823](https://arxiv.org/abs/2611.13823) leaves the cubic case. The question uses exact ranks. [TR-10](../../tensor-computations/TR-10/README.md) concerns border rank.

## Solution claim — 2026-12-31

[Issue #523](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/523) by `magna2645` reports the following result and discloses AI assistance.

Let $`T`$ be the direct sum of $`k`$ copies of the 27-dimensional [Lovitz tensor](https://arxiv.org/abs/2609.28292). For every positive integer $`k`$, over the reals,

```math
\mathrm{rank}_{\mathrm{CP}}(T)=55k,\qquad
\mathrm{rank}_{\mathrm{Waring}}(T)\ge55k+\lceil k/3\rceil.
```

The CP rank is due to Li, who also obtained the exact Waring ranks for two and three copies. The lower bound below suffices for unboundedness and does not assume additivity of either rank.

The argument uses [Li, *The Comon Rank Gap of a Third-Order Symmetric Tensor Can Exceed One*](https://arxiv.org/pdf/2610.01660#page=3) throughout. All equation and lemma numbers below refer to that paper. The idea is to count the copies on which substitution leaves a rank-one tensor, and then bound how many such copies can come from the same symmetric decomposition.

**1. Setup.** Use the construction (2.4), (2.6)–(2.7) and the direct sums of §3.1. Thus $`V=\bigoplus_j V_j`$, $`Z=\bigoplus_j Z_j`$, and $`K=\bigoplus_j K_j`$, with each $`K_j`$ spanned by 18 independent symmetric matrices supported on $`V_j`$. Write $`M_\nu`$ for these matrices across all copies, $`z_\nu`$ for the corresponding basis of $`Z`$, and $`m=18k`$. The tensor is the sum of the base cubics $`F_j`$ and the three placements of each $`z_\nu\otimes M_\nu`$.

By Proposition 3.1 the CP rank is $`55k`$. Write a minimal symmetric decomposition as $`T=\sum_{i=1}^{55k+h}a_i^{\otimes3}`$. Fix the three substitution maps $`\Pi_X:V\oplus Z\to V`$ of [Lemma 3.4](https://arxiv.org/pdf/2610.01660#page=7), for $`X=A,B,C`$. They fix $`V`$ and kill disjoint sets of $`m`$ terms, one set per mode. Keep these same maps throughout. Thus

```math
P=(\Pi_A\otimes\Pi_B\otimes\Pi_C)T
\in \sum_j F_j+J_V(K)
```

has a decomposition with at most $`k+h`$ terms. Here $`J_V(K)`$ is the sum of the three placements of $`V\otimes K`$. In particular, blocks with three distinct indices vanish. In a block with exactly two indices equal to $`j`$, contraction in the remaining position gives a matrix in $`K_j`$. Each $`P_{jjj}`$ lies in the one-copy affine space $`\mathcal A_j=F_j+J_{V_j}(K_j)`$.

**2. Counting rank-one blocks.** Let $`D_X`$ be the mode space of $`P`$ in mode $`X`$, the span of contractions in the other two positions. By (2.10), on each copy there are three linear forms $`\phi_1,\phi_2,\phi_3`$ such that, for distinct $`r,s,t`$,

```math
(\phi_s\otimes\phi_t)(K_j)=0,\qquad
(\phi_r\otimes\phi_s\otimes\phi_t)(P_{jjj})=-2.
```

Contract the other two modes with $`\phi_s,\phi_t`$ supported on copy $`j`$. The result lies in $`D_X\cap V_j`$ and is nonzero under $`\phi_r`$. Varying $`r`$ shows that this subspace lies in none of the three kernels. Over the reals it therefore contains a line $`L_{Xj}`$ on which all three forms are nonzero. In particular, the square of a generator of this line is outside $`K_j`$.

Put $`L_X=\bigoplus_j L_{Xj}`$ and $`p_X=\dim D_X-k`$, so $`0\le p_X\le h`$. We will use two kinds of vectors in $`D_X`$.

- All vectors supported on just one copy.
- Contractions of $`P`$ by two forms supported on distinct copies in the other two modes.

Each such vector is supported on at most two copies, since blocks with three distinct indices vanish. From these vectors select a basis for the span of their images modulo $`L_X`$. Let $`B_X`$ be the union of the supports of the selected representatives. Then $`|B_X|\le2p_X`$, and for $`j\notin B_X`$ every vector of either kind has its $`j`$ component in $`L_{Xj}`$.

Let $`H`$ be the set of copies belonging to at most one of $`B_A,B_B,B_C`$. Put $`S=p_A+p_B+p_C`$. Counting memberships gives $`|H|\ge k-S`$.

For $`j\in H`$, every block with exactly two indices equal to $`j`$ vanishes. For example, contract $`P_{jji}`$ with any form on $`V_i`$ for $`i\ne j`$. The resulting matrix is in $`K_j`$. For some $`X\in\{A,B\}`$ we have $`j\notin B_X`$. If $`X=A`$, the column space lies in $`L_{Aj}`$ by the second kind of contraction above. A nonzero symmetric matrix with that property would be a multiple of a generator squared, which is impossible. The row argument and the other mode orders are identical.

Consequently contractions on two positions supported on $`j`$ now give vectors supported only on $`j`$. In at least two modes these belong to the corresponding lines, by the first kind of vector above. Since $`P_{jjj}\ne0`$, it has rank one. Write it as $`u_j\otimes v_j\otimes w_j`$. By Lemma 2.4 its factors span a plane, so at least two of the three pairs are linearly independent.

**3. An upper bound for each pair.** Consider modes $`A,B`$. Write $`p_H`$ for projection onto $`V_H=\bigoplus_{j\in H}V_j`$ and $`p_j`$ for the individual block projections. Put

```math
\begin{aligned}
G&=(p_H\Pi_A\otimes p_H\Pi_B\otimes\mathrm{id})T
=\sum_i Q_i\otimes a_i,\\
Q_i&=p_H\Pi_A a_i\otimes p_H\Pi_B a_i.
\end{aligned}
```

Let $`W`$ be the span of the $`Q_i`$ and $`E\subseteq W`$ the space of matrix slices of $`G`$ obtained by contracting its last mode. By Lemma 3.4, (3.7), before projection the corresponding quotient has dimension at most $`k+h-\dim D_C`$. Projection of the first two modes maps the original slice space onto $`E`$, so it induces a surjection of the corresponding quotients. Thus

```math
\dim(W/E)\le h-p_C.
```

Before applying $`p_H`$ in the first two positions, the tensor is $`P+\sum_\nu M_\nu\otimes(z_\nu-\Pi_C z_\nu)`$. Hence $`G`$ is block diagonal in its first two positions by Step 2. In particular,

```math
G_{jj,*}=u_j\otimes v_j\otimes w_j
+\sum_{\nu\text{ in copy }j}M_\nu\otimes(z_\nu-\Pi_C z_\nu).
```

Choose representatives among the $`Q_i`$ of a basis of $`W/E`$. Let $`U`$ be the span of their first factors, so $`\dim U\le h-p_C`$.

Suppose $`j\in H`$ has $`u_j,v_j`$ independent and $`U\cap V_j=0`$. Choose a linear map $`f:V_H\to V_j`$ fixing $`V_j`$ and killing $`U`$. It kills the first factors of the chosen representatives. Since $`E`$ is block diagonal,

```math
(f\otimes p_j)W=(f\otimes p_j)E
\subseteq K_j+\mathbb R(u_j\otimes v_j).
```

Each $`(f\otimes p_j)Q_i`$ has rank at most one. By [Lemma 2.7](https://arxiv.org/pdf/2610.01660#page=5), it either belongs to $`K_j`$ or equals $`\lambda_i u_j\otimes v_j`$ for some nonzero $`\lambda_i`$. Set $`\lambda_i=0`$ in the first case. Apply $`f\otimes p_j`$ to the first two modes of $`G`$ and compare modulo $`K_j`$. As $`u_j\otimes v_j`$ is nonsymmetric, we obtain

```math
w_j=\sum_i\lambda_i a_i.
```

Crucially, the vectors on the right are still the original decomposition vectors. Whenever $`\lambda_i\ne0`$, we have $`f p_H\Pi_A a_i\in\mathbb R u_j`$ and $`p_j\Pi_B a_i\in\mathbb R v_j`$. Both maps fix $`w_j`$. Apply each of them to the last equality. This forces $`w_j\in\mathbb R u_j\cap\mathbb R v_j=0`$, a contradiction.

Thus every copy with this independent pair meets $`U`$ nontrivially. The spaces $`V_j`$ form a direct sum, so there are at most $`h-p_C`$ such copies in $`H`$. Summing over the three pairs gives

```math
2(k-S)\le2|H|\le3h-S.
```

Since $`S\le3h`$, we get $`2k\le3h+S\le6h`$. This proves the claimed unbounded gap.
