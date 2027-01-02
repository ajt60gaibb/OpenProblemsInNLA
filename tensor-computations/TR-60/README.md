# TR-60 — The even-dimensional linear flattening barrier

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor rank  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The certificate requires a large ratio between matrix ranks on general and decomposable inputs. Resolving the parity gap would delimit the power of linear matrix methods for tensor lower bounds.

## Problem statement

For even $`n\ge4`$, can a linear map $`F:(\mathbb C^n)^{\otimes3}\to\mathbb C^{a\times b}`$ certify border rank $`2n-1`$ for some tensor $`T`$? More precisely, writing

```math
s=\max_{x,y,z}\mathop{\mathrm{rank}}\nolimits F(x\otimes y\otimes z)>0,
```

can $`\lceil\mathop{\mathrm{rank}}\nolimits F(T)/s\rceil=2n-1`$?

## Relevance

The answer fixes the strongest rank certificate available by applying a linear map and computing an ordinary matrix rank.

## References and status check

Lovitz (2026), abstract, even-dimensional gap. [*Explicit tensors beyond the linear flattening barrier*](https://arxiv.org/abs/2610.08504).

The new upper bound is $`2n-1`$, attained for odd $`n`$. Even-dimensional Koszul flattenings give at least $`2n-2`$. Explicit high-border-rank tensors alone cannot close the certificate gap.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Strictness of the real-valued flattening bound in even dimensions

For nonzero complex linear matrix-valued maps on $`(\mathbb C^n)^{\otimes3}`$ let $`r`$ be the maximum output rank and $`s`$ the maximum on pure tensors. The note proposes that for fixed even $`n`$ the supremum of $`r/s`$ over arbitrary output sizes is strictly below $`2n^2/(n+1)`$. This still leaves open whether the ratio can exceed $`2n-2`$.

Assume a sequence approaches the upper bound. Use [Lovitz, Lemmas 4.1–4.2](https://arxiv.org/abs/2610.08504v1) with scaling $`\lambda=n(n+1)/2`$, $`\mu=\lambda/n^3`$, $`\tau=\mathop{\mathrm{tr}}\nolimits/r`$. This gives square matrices $`M_{ijk}`$ of order $`r`$ with $`\sum M_{ijk}M_{ijk}^*=\sum M_{ijk}^*M_{ijk}=\lambda I`$. For independent uniform complex unit vectors $`x,y,z`$, let $`M=\sum x_i y_j z_k M_{ijk}`$, $`P=MM^*`$. Then $`\mathop{\mathrm{rank}}\nolimits M\le s`$, $`\mathbb E\tau(P)=\mu`$ and $`\mathbb E\tau(P^2)\le\mu`$. The support projection $`P^\circ`$ gives

```math
\mathbb E\|P-P^\circ\|_\tau^2\le s/r-\mu\longrightarrow0,
 \qquad\|A\|_\tau^2=\tau(A^*A).
```

Thus $`\mathbb E\tau(P^2)\to\mu`$. Since $`\|M\|_{\rm op}\le\sqrt\lambda`$, the residual $`MM^*M-M`$ tends to zero in mean square. Its entries belong to a fixed finite-dimensional polynomial space on the product of spheres. Bounded point evaluations in $`L^2`$ give convergence in $`\|\cdot\|_\tau`$ for each fixed triple. Work henceforth in the algebra of operator-norm bounded sequences modulo sequences tending to zero in this normalized norm. This is a unital star algebra since the latter form a two-sided star ideal. In it $`MM^*M=M`$ for all unit triples.

A further equality condition is needed. For any traceless matrices $`A,B,C`$ of order $`n`$, both sums

```math
\sum_{ijk,i'j'k'} A_{ii'}B_{jj'}C_{kk'}\,M_{ijk} M_{i'j'k'}^* ,
 \qquad
 \sum_{ijk,i'j'k'} A_{ii'}B_{jj'}C_{kk'}\,M_{ijk}^* M_{i'j'k'}
```

vanish in the quotient. Indeed in the expansion following equation (4.5) of the cited paper the sum of their squared normalized norms over orthonormal traceless bases, multiplied by $`n^3`$, equals

```math
(n-1)\left(2(n+1)^2\lambda^2-n[n(n+1)]^3\,\mathbb E\tau(P^2)\right)\to0.
```

This follows by writing each input factor $`nI-|\Omega\rangle\langle\Omega|`$, $`\Omega=\sum e_i\otimes e_i`$, as $`n`$ times projection onto traceless matrices and contracting the row or column pair. Each term is nonnegative.

Write $`P_{ijk}=M_{ijk}M_{ijk}^*`$, now projections. Those differing in all three indices have product zero by off-diagonal matrix units in the second sum. Those differing in one index commute. Indeed for the corresponding $`U,V`$ the coefficient of $`t`$ in the partial isometry identity for $`(U+tV)/\sqrt{1+|t|^2}`$ gives $`UU^*V=V(I-U^*U)`$, so $`UU^*VV^*`$ is self-adjoint.

Choose a nonzero $`P_{000}`$ by relabeling and compress to its corner, denoting the corner identity by $`1`$. Put $`m=n-1`$. Denote compressions of $`P_{i00},P_{0j0},P_{00k}`$ by $`A_i,B_j,C_k`$ for $`1\le i,j,k\le m`$, and those of $`P_{ij0},P_{i0k},P_{0jk}`$ by $`D_{ij},E_{ik},F_{jk}`$. The first three families consist of projections commuting within each family. Diagonal differences in the first traceless sum give

```math
D_{ij}+E_{ik}+F_{jk}=A_i+B_j+C_k-1 .
```

Every term on the left commutes with each of the corresponding three projections. For example $`D_{ij}`$ commutes with $`A_i,B_j`$ and annihilates $`C_k`$. Hence $`[A_i,B_j]=[B_j,C_k]=[C_k,A_i]`$ is one common element $`Z`$, independent of indices. It annihilates all three left terms by the same relations. Let $`S`$ sum all single-index terms and $`R`$ all double-index terms. Summation gives $`R=mS-m^2`$, and normalization gives $`1+S+R=\lambda`$. Thus $`S=3m/2`$, $`R=m^2/2`$, forcing $`Z=0`$. A sum of $`3m`$ commuting projections satisfies $`\prod_{j=0}^{3m}(S-j)=0`$ by expansion into simultaneous spectral projections. Since $`m`$ is odd, the scalar value $`3m/2`$ is impossible.

The passage from near equality to the two traceless identities is essential. A strict bound for each fixed output size alone would not yield the claimed strict bound on the supremum.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-60 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
