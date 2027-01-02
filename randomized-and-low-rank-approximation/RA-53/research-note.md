# RA-53 — One sparse graph for all exclusion processes

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For each fixed $`0<\varepsilon<1`$, does every nonnegatively weighted $`n`$-vertex graph admit a reweighted subgraph with $`O_\varepsilon(n)`$ edges whose induced Laplacians on $`k`$-subsets approximate all the originals in Loewner order within $`1\pm\varepsilon`$, simultaneously for every $`k`$? A move swaps an occupied and an unoccupied vertex along an edge of the given weight.

**Source.** Basu et al. (2026), Thm. 1.2 and conclusion. [*Quantum Cut Sparsifiers*](https://arxiv.org/abs/2606.09728).

## Proposed solution

Yes. It suffices to sparsify three ordinary matrix expressions simultaneously. We first prove that they control every particle number.

**Exchange energies.** Work on the real tensor product $`(\mathbb R^2)^{\otimes n}`$. Swapping factors $`i,j`$ acts by $`s_{ij}`$, and the weighted sum of $`I-s_{ij}`$ restricts to the specified Laplacian at each Hamming weight. Fix any vector $`\psi`$ and put

```math
e_{ij}=\langle\psi,(I-s_{ij})\psi\rangle,\qquad X_i^k=(I-s_{ik})\psi,\qquad e_{ii}=0 .
```

For all indices,

```math
\langle X_i^k,X_j^k\rangle
 =\tfrac12(e_{ik}+e_{jk}-e_{ij})+\mathbf1_{i=j}e_{ik}.
```

For three distinct indices expand the symmetrized product. The remainder is half the alternating sum of the six permutations, zero since $`\bigwedge^3\mathbb R^2=0`$. Repetitions follow from $`(I-s)^2=2(I-s)`$.

Work componentwise, assuming the original graph connected with weights $`g`$, Laplacian $`L`$, $`R=L^\dagger,\ b_{ik}=\mathbf e_i-\mathbf e_k,\ r_{ik}=b_{ik}^\top R b_{ik}`$. Write

```math
\Phi(H)=-\tfrac12\sum H_{ij}e_{ij},\qquad E=\Phi(L).
```

If $`E=0`$ every edge fixes $`\psi`$, so there is nothing to prove. For a zero-sum vector $`w`$ and any reference vertex $`i`$,

```math
\left\|\sum_k w_k X_k^i\right\|^2=\Phi(ww^\top)+\sum_k e_{ik}w_k^2. \tag{1}
```

**Heat estimates.** For a symmetric zero-row-sum $`M\succeq L/2`$, take $`U=\exp(-tM)`$ and $`I_M=\int_0^\infty\sum_{kj}e_{kj}(U'_{kj})^2\,dt`$. All following integrals use this range. With $`\Pi`$ the projection onto constants, spectral decomposition gives

```math
\int U'U'^\top=M/2,\quad \int U'U^\top=-(I-\Pi)/2,\quad
 \int BUU^\top B^\top\preceq BRB^\top
```

whenever $`B\mathbf1=0`$. Apply (1) to column $`j`$ of $`U'`$ with reference $`j`$, sum and integrate to obtain

```math
-\Phi(M)\le 2I_M. \tag{2}
```

Give each row $`\alpha`$ of a zero-row-sum matrix $`B`$ a reference $`i=i(\alpha)`$. Set $`\beta=\|BR^{1/2}\|,\ N_B^2=\sum_{\alpha,k} e_{ik}B_{\alpha k}^2,\ Y=BU`$. We claim

```math
\left|J(B)\right|=\left|\int\sum_{kj} e_{kj}U'_{kj}(B^\top BU)_{kj}\right|
 \le6\beta N_B\sqrt{I_M}. \tag{3}
```

In the expanded sum with factor $`B_{\alpha k}U'_{kj}Y_{\alpha j}`$ substitute

```math
e_{kj}=e_{ij}-e_{ik}+2\langle X_i^k,X_j^k\rangle-2\mathbf1_{i=j}e_{ik}.
```

The first two terms integrate to $`-N_B^2/2`$ and $`N_B^2/2`$, using $`Y(0)=B,Y(\infty)=0`$ and the middle integral identity. For the third term let $`C_k`$ have columns $`B_{\alpha k}X_{i(\alpha)}^k`$. Then $`\int\sum_k\|C_kY\|_F^2\le2\beta^2N_B^2`$, while the squared integral norm of $`U'_{kj}X_j^k`$ summed over both indices is $`2I_M`$. This costs $`4\beta N_B\sqrt{I_M}`$. For the last term restrict column $`k`$ of $`B`$ to rows with reference $`i`$, zeroing the rest, to get $`b`$. Use $`\int|(b^\top Y)_i|^2\le\beta^2\|b\|^2`$, sum with weights $`e_{ik}`$, and apply Cauchy–Schwarz. This gives the remaining factor two.

For signed edge weights $`m`$ with Laplacian $`M`$, let $`M_i`$ be its restriction to the star of $`i`$, and set

```math
\begin{aligned}
 Z_m&=\sum_i M_i R M_i,\qquad D(m)=\sum_{i\ne k}m_{ik}^2r_{ik}e_{ik},\\
 K(m)&=\sum_i\left\|\sum_{k\ne i}m_{ik}X_k^i b_{ik}^\top R^{1/2}\right\|_F^2
 =\Phi(Z_m)+D(m).
\end{aligned}
```

The last identity is (1) on the columns of $`M_iR^{1/2}`$. Both square roots are seminorms in $`m`$. For $`M\succeq L/2`$,

```math
\sqrt{I_M}\le\sqrt{2K(m)}+\sqrt{D(m)}. \tag{4}
```

Indeed fix column $`u=U_{:,j}`$ and put $`a_i=e_{ij}`$. Then

```math
\sum_i a_i(u_i')^2=-\sum_{i< k}m_{ik}(u_i-u_k)(a_iu_i'-a_ku_k').
```

From the last parenthesis subtract $`w(u_i'-u_k')`$ with $`w=(a_i+a_k-e_{ik})/2`$. The integral is unchanged since $`u_i-u_k`$ vanishes at infinity and $`w=0`$ if the initial difference is nonzero. Now $`a_i-w=\langle X_j^i,X_k^i\rangle-\mathbf1_{j=k}e_{ik}`$. For the inner products apply Cauchy–Schwarz to $`U'_{ij}X_j^i`$ and $`\sum_{k\ne i}m_{ik}(U_{ij}-U_{kj})X_k^i`$. Their summed squared integrals are $`2I_M`$ and at most $`K(m)`$ by the heat identities. The correction costs at most $`\sqrt{I_M D(m)}`$ since $`\int(U_{ij}-U_{jj})^2\le r_{ij}`$. This proves (4).

**Comparison.** For nonnegative weights $`h`$ with Laplacian $`H\preceq\alpha L`$, let $`E_h=\Phi(H)`$. The matrix with one row $`\sqrt{h_{ik}}b_{ik}^\top R^{1/2}`$ per edge has norm at most $`\sqrt\alpha`$. Restricting to each star and using $`\|X_k^i\|^2=2e_{ik}`$ gives $`K(h)\le4\alpha E_h`$. Each row has squared norm at most $`\alpha`$, giving $`D(h)\le2\alpha E_h`$. We deduce $`E_h\lesssim\alpha E`$ with an absolute constant. If $`E_h>4\alpha E`$ and $`\alpha>0`$, set $`t=\sqrt{E/(\alpha E_h)}`$, $`M=L-tH\succeq L/2`$. By (4) and the two triangle inequalities $`\sqrt{I_M}\lesssim\sqrt E+t\sqrt{\alpha E_h}=2\sqrt E`$ up to an absolute factor. Thus $`tE_h\le E+2I_M\lesssim E`$ by (2), as required. The other cases are immediate.

**Sufficient conditions.** Now take a reweighting $`h`$, write $`f=h-g,\ F=H-L`$, and let $`P`$ have edge weights $`f_{ik}^2r_{ik}`$ as a Laplacian. Require

```math
-\delta L\preceq F\preceq\delta L,\qquad Z_f\preceq\delta^2 L,\qquad P\preceq\delta^2 L.
```

Comparison gives $`D(f)=2\Phi(P)\lesssim\delta^2 E`$. Stack the blocks $`R^{1/2}F_i`$ to form $`B`$ with reference $`i`$ on that block. Then $`B^\top B=Z_f,\ N_B^2=D(f),\ \beta_B\le\delta`$. Let $`C`$ have rows $`\sqrt{g_{ik}}b_{ik}^\top`$ with either endpoint as reference, so $`C^\top C=L,\ N_C^2=E,\ \beta_C=1`$. For $`M=L-Z_f/(2\delta^2)`$, (3) gives

```math
I_M=-J(C)+J(B)/(2\delta^2)\lesssim\sqrt{I_M E}.
```

Hence (2) gives $`\Phi(Z_f)\lesssim\delta^2 E`$ and $`K(f)\lesssim\delta^2 E`$. Apply (4) for each $`M=L\pm F/(2\delta)`$. Both have $`I_M\lesssim E`$ by the triangle inequalities. Now (2) yields $`|\Phi(F)|\lesssim\delta E`$.

**Choosing the edges.** For each original edge $`e=\{i,k\}`$ put $`v_e=R^{1/2}b_{ik}`$, and using distinct unit coordinates $`u_e`$ in edge space form

```math
z_e=\sqrt{g_e}\big(v_e\ \oplus\ ((\mathbf e_i+\mathbf e_k)\otimes v_e)\
              \oplus\ \sqrt{r_e}\,u_e\big).
```

The outer-product sum has trace $`4(n-1)`$ and norm at most four. Indeed the three block rows of the column matrix have squared norms bounded by one, two and one. The first follows from $`R^{1/2}LR^{1/2}\preceq I`$, the second by restricting the first to each star and counting each edge twice, the last from $`g_er_e\le1`$.

Apply [Cohen, Nelson and Woodruff, Theorem 5](https://arxiv.org/abs/1507.02268) to the matrix of rows $`z_e^\top/2`$ with tolerance $`\delta/4`$. The squared diagonal multipliers reweight $`O(n/\delta^2)`$ edges with outer-product sum error at most $`\delta`$ before scaling. Its first block column consists of $`R^{1/2}FR^{1/2}`$, the stack of $`R^{1/2}F_iR^{1/2}`$, and rows $`f_e\sqrt{r_e}\,b_e^\top R^{1/2}`$. Bounding the first block and squaring the other two yields all three conditions on the complement of constants, hence everywhere.

Take $`\delta`$ a sufficiently small absolute multiple of $`\varepsilon`$. The choices are independent of $`\psi`$. Summing over components and restricting to any fixed particle number proves the claim.
