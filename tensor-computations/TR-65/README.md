# TR-65 — Can marginal spectra distinguish multiplication from the unit tensor?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Even a separating functional for the reverse inclusion leaves this comparison undecided. The answer would delimit spectral obstructions to representing the matrix multiplication tensor by diagonal tensors.

## Problem statement

For complex tensors write $`\Delta`$ for the closed set of sorted mode-Gram spectra under invertible mode maps and normalization. With $`M_n`$ encoding $`n\times n`$ multiplication and $`U_r=\sum_{i=1}^r e_i^{\otimes3}`$, does $`\Delta(M_n)\subseteq\Delta(U_{n^2})`$ always hold?

## Relevance

Such inclusion would limit what singular spectra can prove about the cost of multiplication. Maximality of the unit tensor would suffice.

## References and status check

Van den Berg et al. (2025), discussion following Corollary 1.5. [*The moment polytope of matrix multiplication is not maximal*](https://arxiv.org/abs/2503.22633).

Theorem 1.4 separates the polytopes in the opposite direction. This asks specifically about multiplication spectra, a weaker test than maximality of the unit tensor. Equality of the entire unit-tensor polytope with the unrestricted one is sufficient but stronger.

For $`n=2`$ the reported maximality of the side-four unit tensor gives the inclusion. The general comparison remains.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Distinguishing matrix multiplication by marginal spectra

The proposed noninclusion holds for every $`n\ge3`$, where the matrix multiplication tensor $`M_n`$ satisfies $`\Delta(M_n)\not\subseteq\Delta(U_{n^2})`$. Here $`\Delta`$ is the set of normalized marginal spectra in the orbit closure, as in [TR-57](../TR-57/README.md). The opposite noninclusion follows from [van den Berg et al., Theorem 1.4](https://arxiv.org/abs/2503.22633).

Set $`m=n^2`$, $`b=m-3`$. Use $`z^{[k]}`$ for $`k`$ repetitions. In the first mode take the following $`m`$ slices, written with matrix units in the other two modes.

```math
\begin{aligned}
 D&=\mathop{\mathrm{diag}}\nolimits(\sqrt{10},\sqrt{10},\sqrt{10},1,\ldots,1),\\
 F_j&=\sqrt2 E_{1j}\quad(4\le j\le m),\\
 H_1&=(E_{24}+E_{35})/\sqrt2,\qquad
 H_2=(E_{26}+E_{37})/\sqrt2 .
\end{aligned}
```

The slices are orthogonal. Their squared norms, row sums of squares and column sums of squares give the three spectra, with common divisor $`32+3b`$ suppressed.

```math
\begin{aligned}
 \lambda&=(30+b,2^{[b]},1,1),\quad p=(10+2b,11,11,1^{[b]}),\\
 q&=(10,10,10,(7/2)^{[4]},3^{[b-4]}).
\end{aligned}
```

### Degeneration from multiplication

Transposing the first and third modes gives slices representing left multiplication by the matrix units. In $`W=\mathbb C^{n\times n}`$ take $`P=E_{12}+E_{23}`$, $`Q=P^\top`$ and extend

```math
V_1,\ldots,V_7=I,P,Q,P^2,QP,PQ,Q^2
```

to a basis. Independence follows from disjoint off-diagonal supports and the three independent diagonal restrictions on the first three coordinates. In coordinates $`Z\mapsto(\mathop{\mathrm{tr}}\nolimits(V_i Z))_i`$, the matrix $`B_s`$ of left multiplication by $`V_s`$ satisfies $`V_iV_s=\sum_j(B_s)_{ij}V_j`$. These slices are obtained by invertible mode maps.

Take $`w=(3,2,2,0,\ldots,0)`$, $`d=(0,2,2,3,\ldots,3)`$ and multiply entry $`(i,j)`$ of slice $`s`$ by $`t^{d_s-w_i+w_j}`$. As $`t\downarrow0`$ the first slice stays $`I`$. For $`s\ge4`$ only $`E_{1s}`$ survives. For $`s=2,3`$ negative exponents can occur only in row one beyond column three, where both slices vanish. The surviving entries are $`E_{24}+E_{35}`$ and $`E_{26}+E_{37}`$, respectively, by the multiplication identities above. Scaling the first three columns by $`\sqrt{10}`$ and rescaling and reordering slices gives the stated tensor.

### The rank obstruction

Any tensor realizing the same spectra, scaled to squared norm $`32+3b`$, has orthogonal slices in a first-mode eigenbasis. The largest slice has squared singular values at most $`\min(p_i,q_i)`$ coordinatewise by positive semidefinite domination on both sides. These upper bounds sum to $`30+b`$, so singular value decomposition makes that slice $`D`$.

Put $`X=\langle e_1,e_2,e_3\rangle`$ in the row space and $`Y=\langle f_4,\ldots,f_m\rangle`$ in the column space. The multiplicity $`b`$ of the row eigenvalue $`1`$ forces the remaining positive row contributions to vanish on $`X^\perp`$. The column upper bound $`10I`$ forces the remaining column contributions to vanish on $`Y^\perp`$. Hence the other slices lie in $`X\otimes Y`$. Their row marginal on $`X`$ has eigenvalues $`2b,1,1`$ and we choose $`e_1`$ in the top eigenspace, maintaining the diagonal form of $`D`$ by a paired basis change.

The sum $`R`$ of outer products of the remaining vectorized slices has positive eigenvalues $`2^{[b]},1,1`$. Its compression to $`e_1\otimes Y`$ has trace $`2b`$. Since $`R\preceq2I`$, this subspace is the entire $`2`$-eigenspace. Thus

```math
R=2P_{e_1\otimes Y}+P_L,\qquad L\subset\langle e_2,e_3\rangle\otimes Y,\quad \dim L=2.
```

Write an orthonormal basis of $`L`$ as $`e_2\otimes u_i+e_3\otimes v_i`$, $`i=1,2`$. The sum of outer products of $`u_1,v_1,u_2,v_2`$ is the column marginal on $`Y`$ minus $`3I`$. It has rank four, so these vectors are independent.

For a tensor $`S\in A\otimes B\otimes C`$, consider the map $`A^*\otimes B\to\bigwedge^2B\otimes C`$ sending $`\alpha\otimes w`$ to $`w\wedge S(\alpha)`$ in the $`B`$ factor. Each pure tensor gives rank at most $`m-1`$, hence the orbit closure of $`U_m`$ gives rank at most $`m(m-1)`$ by minors. In the kernel the multiplier of $`D`$ wedges to zero with $`e_1,e_2,e_3`$ by the first three columns, so it vanishes. The remaining kernel consists of elements in $`B\otimes((e_1\otimes Y)\oplus L)`$ symmetric in the first two slots. They have the form

```math
\sum_{i=1}^3 e_i\otimes(e_1\otimes y_i+Z_i),\qquad y_i\in Y,\quad Z_i\in L .
```

Writing $`Z=e_2\otimes u(Z)+e_3\otimes v(Z)`$, symmetry requires $`y_2=u(Z_1)`$, $`y_3=v(Z_1)`$ and $`v(Z_2)=u(Z_3)`$. Independence forces $`Z_2=Z_3=0`$. Only $`y_1,Z_1`$ are free. The kernel has dimension $`b+2=m-1`$, giving rank $`m^2-m+1`$ and excluding the diagonal orbit closure.

Thus the proposed witness works already at order three. For $`n=2`$, the inclusion holds because $`\Delta(U_4)`$ is the entire compatible spectral polytope. See [van den Berg et al., discussion after Corollary 1.5](https://arxiv.org/pdf/2503.22633#page=5).

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-65 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
