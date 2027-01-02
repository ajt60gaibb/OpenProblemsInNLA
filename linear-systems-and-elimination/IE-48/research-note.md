# IE-48 — Orthogonality bounds for two lagged block algorithms

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For the compact WY and inverse compact WY block modified Gram–Schmidt algorithms 11–12 in the source, does $`C u\kappa_2(X)^2<1`$ ensure $`\|I-\widehat Q^T\widehat Q\|_2\le C'u\kappa_2(X)^2`$ on every real full-rank input, using stable intrablock QR where needed and polynomial dimension factors? Here $`u`$ denotes the unit roundoff.

**Source.** Carson et al. (2022), Table 3 and §4.6. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

## Proposed solution

The answer is affirmative for both [Carson et al., Algorithms 11 and 12](https://arxiv.org/pdf/2010.12058#page=18), using their intermediate Cholesky normalizations and a stable final QR. The proof keeps the diagonal Gram error multiplied by the triangular factor until a final solve. For related ICWY analyses including Cholesky-based variants, see [Zou (2025)](https://doi.org/10.1137/24M1655482).

Use spectral norms and write $`d=m+n+1`$ for the $`m\times n`$ input, $`a=\|X\|`$, $`K=\kappa_2(X)`$, $`\sigma=a/K`$. Take $`e=c_0d^5u`$ with a sufficiently large absolute constant, put $`h=eK`$, and assume $`d^2hK`$ sufficiently small.

**Local arithmetic.** Assume usual working precision without overflow or underflow. We use the standard estimates in [Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Chapters 3, 8, 10 and 19](https://doi.org/10.1137/1.9780898718027). Product errors are bounded by $`e`$ times the product of operand norms, addition errors by $`e`$ times their sum. A triangular solve $`TY=B`$ has residual at most $`e(\|T\|\|Y\|+\|B\|)`$, also for right solves. Forming $`U^\top U`$ and using one triangle for Cholesky gives

```math
\|R^\top R-U^\top U\|\le e\|U\|^2
```

with successful factorization when $`e\|U\|^2`$ is sufficiently small relative to $`\sigma_{\min}(U)^2`$. The final QR has relative residual and orthogonality defect at most $`e`$. These generous powers of $`d`$ allow for conversion of componentwise bounds through Frobenius norms and multiple right-hand sides. Apply product bounds blockwise to simultaneous dot products.

**A residual for each prefix.** Omit hats on computed quantities. Write $`Q^\top Q=I+D+D^\top+H`$, with $`D`$ the strict block upper part and $`H`$ the block diagonal defect. Use subscript $`-`$ for blocks preceding $`j`$, and $`r_j=R_{-,j}`$. We will maintain

```math
\begin{aligned}
X_j&=Q_-r_j+Q_jR_{jj}+E_j,& \|E_j\|&=O(ha),\\
Q_-^\top X_j&=(I+D_-^\top)r_j+F_j,& \|F_j\|&=O(dha),\\
&&\|H_{jj}R_{jj}\|&=O(ha).
\end{aligned}
```

Multiplying the first identity by $`Q_-^\top`$ and comparing gives

```math
((D+H)R)_{-,j}=F_j-Q_-^\top E_j,\qquad
((D+H)R)_{jj}=H_{jj}R_{jj}.
```

Thus whenever $`\|Q\|\le4`$ on a completed prefix, summing its block-column bounds gives $`\|X-QR\|=O(dha)`$ there and $`\|(D+H)R\|=O(d^2ha)`$. The input prefix has least singular value at least $`\sigma`$, hence $`\sigma_{\min}(QR)\ge\sigma/2`$ and $`\|R^{-1}\|\le8/\sigma`$. In particular

```math
\|D+H\|=O(d^2hK),\qquad \|H\|\le\|D+H\|,\qquad \|D\|\le2\|D+H\|.
```

Here the diagonal blocks are compressions. These bounds restore $`\|D\|,\|H\|\le1/8`$ and $`\|Q\|\le2`$ for the next step.

**Normalizing a block.** Assume the preceding prefix satisfies the restored bounds, $`\|r_j\|\le10a`$, and the stated estimate for $`F_j`$. Initially both vectors of blocks are empty. Then

```math
U=X_j-Q_-r_j+O(ea),\qquad \|U\|\le22a,\qquad
\sigma_{\min}(U)\ge\sigma/2 .
```

For the last inequality, the matrix $`[Q_-R_{-,-},\,U+Q_-r_j]`$ is within $`O(dha)`$ of the input prefix. Applied to $`(-R_{-,-}^{-1}r_j y,y)`$ it gives $`Uy`$. For the first block use $`U=X_1`$.

For an intermediate block, $`eK^2`$ is sufficiently small for Cholesky to succeed. With $`R_0=R_{jj}`$, we get $`\|R_0\|\le23a`$, $`\|R_0^{-1}\|\le3/\sigma`$. Put $`V=UR_0^{-1}`$ in exact arithmetic. The Gram residual gives

```math
\|V^\top V-I\|=O(eK^2),\qquad \|V^\top U-R_0\|=O(ha).
```

The computed $`Q_j`$ differs from $`V`$ by $`O(h)`$. For the right solve multiply its residual by $`R_0^{-1}`$ and absorb the $`O(h)\|Q_j\|`$ term. If the inverse $`Z`$ is formed instead by back substitution against the identity, the residual similarly gives $`\|Z\|=O(1/\sigma)`$ and $`R_0Z=I+O(h)`$. Then $`UZ=V(R_0Z)`$ and multiplication error is $`O(h)`$.

Thus $`\|Q_j\|\le2`$ and $`Q_j R_0-U=O(ha)`$, giving the bound for $`E_j`$. Crucially,

```math
H_{jj}R_0=Q_j^\top(Q_j R_0-U)+(Q_j-V)^\top U+(V^\top U-R_0)=O(ha).
```

The stable final QR gives the same bounds directly. Since the enlarged $`Q`$ has norm at most four, the prefix argument applies.

**Next coefficients.** The computation of $`Q_j`$ depends only on $`U,R_0`$, so it can be analyzed before the next coefficients. Lines 7–12 use rounded versions $`B_j,b_j`$ of

```math
(Q_-^\top U)R_0^{-1},\qquad
\begin{pmatrix}Q_-^\top X_{j+1}\\R_0^{-\top}(U^\top X_{j+1})\end{pmatrix}.
```

The initial dot products involving $`U`$ have errors $`O(ea)`$ and $`O(ea^2)`$, respectively. The exact solved quantities $`Q_-^\top V`$ and $`V^\top X_{j+1}`$ have norms $`O(1)`$ and $`O(a)`$. Multiplying solve residuals by the inverse and absorbing as above, or using $`UZ=V+O(h)`$ with its transpose, gives

```math
B_j=D_{-,j}+O(h),\qquad b_j=Q^\top X_{j+1}+O(ha).
```

In Algorithm 12 the unit block upper triangular $`T`$ stores the $`B_j`$, so $`T=I+D+O(dh)`$ and $`\|T\|,\|T^{-1}\|\le2`$. Solving $`T^\top r_{j+1}=b_j`$ with the local residual bound gives $`\|r_{j+1}\|\le10a`$ and $`\|F_{j+1}\|=O(dha)`$.

In Algorithm 11, starting from identity diagonal blocks, the new upper column is $`-T_{-,-}B_j+O(e)`$ provided $`\|T_{-,-}\|\le2`$. The corresponding column above the diagonal in $`T(I+D)`$ is $`T_{-,-}(D_{-,j}-B_j)+O(e)=O(h)`$. Earlier columns are unchanged. Hence $`T(I+D)=I+O(dh)`$, restoring $`\|T\|\le2`$. Multiplying $`r_{j+1}=T^\top b_j+O(ea)`$ by $`I+D^\top`$ gives the required residual bound and again $`\|r_{j+1}\|\le10a`$.

This closes the induction with constants independent of the block count. The final Gram defect is $`O(d^2hK)=O(d^7uK^2)`$, as required.
