# TR-57 — Does the diagonal tensor realize every compatible spectrum?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A single orbit closure imposes simultaneous restrictions on all three unfoldings. Its spectral image would show how much rank information one loses by retaining only their singular values.

## Problem statement

Set $`U_m=\sum_{i=1}^m e_i^{\otimes3}`$. For $`m\ge5`$, do the sorted spectra of the three mode Gram matrices of normalized tensors in the complex invertible mode orbit closure of $`U_m`$ exhaust those of all unit $`m\times m\times m`$ tensors?

## Relevance

This would show that low border rank can reproduce every feasible triple of unfolding singular spectra.

## References and status check

Van den Berg et al. (2025), after Corollary 1.5. [*The moment polytope of matrix multiplication is not maximal*](https://arxiv.org/abs/2503.22633).

The authors report equality for $`m=2,3,4`$. Their nonmaximality result concerns the multiplication tensor, which has a different orbit closure.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A flag inequality for the diagonal tensor

For every $`m\ge5`$ the note proposes a negative answer via a spectral inequality. Write $`U_m=\sum_{j=1}^m e_j^{\otimes3}`$. Let $`\Delta(S)`$ be the closure of the triples of decreasing eigenvalue lists of the three unfolding Gram matrices of tensors in the orbit of $`S`$ under invertible complex mode maps. Divide all three lists by their common trace. This convention agrees with the discussion after Corollary 1.5 of [van den Berg et al.](https://arxiv.org/abs/2503.22633).

**Flag inequality.** Every $`(\lambda,p,q)\in\Delta(U_m)`$ satisfies

```math
\sum_{i=1}^{m-1} i q_{i+1}\le
 \lambda_2+\sum_{i=2}^{m-1}i\lambda_{m+2-i}
             +\sum_{i=1}^{m-1}i p_{m+1-i}.
```

On the orbit, the tensor is a bilinear map $`T(a,b)=P((Ma)\odot(Nb))`$ with $`M,N,P`$ invertible and $`\odot`$ denoting entrywise multiplication. For generic $`a_0,a_1,b_0`$, put $`u=Ma_0`$, $`v=Nb_0`$ and $`x=Ma_1/u`$ entrywise. The coordinates of $`u,v`$ are nonzero and the coordinates of $`x`$ are distinct. Use the three Vandermonde bases indexed by $`0\le i< m`$,

```math
A_i=M^{-1}(u\odot x^i),\quad B_i=N^{-1}(v\odot x^i),
 \quad C_i=P(u\odot v\odot x^i).
```

Since $`T(A_i,B_j)=C_{i+j}`$ for $`i+j< m`$, orthonormalizing each basis in order leaves the coefficients $`t_{ijk}`$ zero whenever $`k>i+j`$. Consequently $`\sum k|t_{ijk}|^2\le\sum(i+j)|t_{ijk}|^2`$. The two sides are weighted diagonal sums of the marginal Gram matrices in these bases, with weights $`0,\ldots,m-1`$.

Approach the first two orthonormal eigenvectors of the first marginal and the top eigenvector of the second with $`a_0,a_1,b_0`$. For inputs use the Hermitian form defined by the squared norm of contraction, which has the same spectrum as the respective Gram matrix. Compactness gives limiting bases with those initial vectors. The rearrangement inequality minimizes the output sum by pairing increasing weights with decreasing eigenvalues. For each input, maximize on the orthogonal complement of the fixed vectors by pairing increasing weights with increasing eigenvalues. This proves the displayed bound, which extends by continuity.

### A family violating the bound by one unit before normalization

Write $`s=m(m-1)/2`$ and use $`z^{[k]}`$ for $`k`$ repetitions. Before dividing by $`m(m+1)`$ take

```math
\begin{aligned}
 \lambda&=(s+m+2,s,1^{[m-2]}),\\
 p&=(3m-1,(m-1)^{[m-1]}),\qquad q=((m+1)^{[m]}).
\end{aligned}
```

The left side is $`(m+1)s`$ and the right side is $`(m+1)s-1`$. At $`m=5`$ the comparison is $`60>59`$.

To realize these lists use indices $`0,\ldots,m-1`$. Choose nonnegative entries with squares as follows, setting all others to zero.

```math
\begin{aligned}
 T_{0ii}^2&=d_i,\qquad T_{1,i-1,i}^2=c_i\quad(i\ge1\text{ for the latter}),\\
 T_{2,1,4}^2&=1,\qquad T_{i,0,i}^2=1\quad(3\le i< m),\\
 (d_0,\ldots,d_4)&=(m+1,0,3,4,4),\\
 (c_1,\ldots,c_4)&=(m+1,m-2,m-4,m-5),\\
 d_i&=i,\qquad c_i=m-i\quad(5\le i< m).
\end{aligned}
```

No two support positions share two indices. Thus all marginals are diagonal. The first two slice sums are $`\sum d_i=s+m+2`$ and $`\sum c_i=s`$. In the second mode the initial sum is $`d_0+c_1+m-3=3m-1`$, and with $`c_m=0`$ the rest are $`d_i+c_{i+1}+\mathbf1_{i=1}=m-1`$. In the last mode $`d_0=m+1`$ and $`d_i+c_i+\mathbf1_{i\ge3}+\mathbf1_{i=4}=m+1`$ for $`i\ge1`$. This proves compatibility. Every tensor with those normalized spectra has border rank at least $`m+1`$, since any sum of $`m`$ pure tensors is a limit of invertible mode images of $`U_m`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-57 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
