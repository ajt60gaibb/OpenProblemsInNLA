# IE-57 — Which QR completions preserve residual orthogonality?

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For real SPD $`A`$, start with $`S_0=W_0`$ from the thin QR factorization $`R_0=W_0\Sigma_0`$ of a residual block. Iterate $`W_k Z_k=W_{k-1}-AS_{k-1}(S_{k-1}^\top AS_{k-1})^{-1}`$ by thin QR, $`S_k=W_k+S_{k-1}Z_k^\top`$, $`\Sigma_k=Z_k\Sigma_{k-1}`$. When a QR input loses rank, characterize the orthonormal completions that preserve block residual orthogonality $`R_i^\top R_j=0`$ for $`i\ne j`$, $`R_i=W_i\Sigma_i`$, and keep every search Gram matrix invertible up to convergence.

**Source.** Tichý, Meurant & Šimonová (2025), Algorithm 5, §8. [*Block CG algorithms revisited*](https://arxiv.org/abs/2502.16998).

## Proposed solution

Every orthonormal completion keeps the search Gram matrices positive definite. Residual orthogonality depends on the completion. We give a test for all valid choices at each step and a construction that can always finish. This concerns the fixed-width recurrence of [Tichý, Meurant and Šimonová, Algorithm 5 and §8](https://arxiv.org/pdf/2502.16998#page=26) in exact arithmetic.

Let $`b\le n`$ be the block width. Put $`D_0=R_0`$, $`G_k=S_k^\top AS_k`$, and $`D_k=W_k Z_k`$ for $`k\ge1`$. The QR basis can span any $`b`$-space containing $`\mathrm{im}\,D_k`$, by taking a square QR of the coordinates in an orthonormal basis of that space.

**Two invariants.** Set $`C_k=W_k^\top S_k`$. Beginning at $`C_0=I`$, Sylvester's determinant identity gives

```math
\det C_k=\det(I+Z_k^\top W_k^\top S_{k-1})
=\det(I+D_k^\top S_{k-1})=\det C_{k-1}=1.
```

This proves inductively that $`S_k`$ has full column rank and $`G_k`$ is positive definite. Moreover,

```math
(C_k^\top-I)\Sigma_k
=Z_k S_{k-1}^\top D_k\Sigma_{k-1}
=Z_k(C_{k-1}^\top-I)\Sigma_{k-1}=0 .
```

Consequently $`S_k^\top R_k=\Sigma_k`$ and $`R_{k+1}=R_k-AS_kG_k^{-1}S_k^\top R_k`$.

**Completion test.** Before choosing $`W_k`$, the residual $`R_k`$ is known, since $`R_k=D_k\Sigma_{k-1}`$ for $`k\ge1`$. Let $`J_0=I`$ and $`J_k=I+S_{k-1}D_k^\top`$ otherwise. Then $`S_k=J_kW_k`$ and $`\det J_k=1`$. Write $`\Pi`$ for orthogonal projection and define

```math
\begin{aligned}
U&=\mathrm{im}(A^{1/2}J_kD_k),\qquad H=U^\perp,\qquad d=b-\dim U,\\
B&=\Pi_H A^{-1/2}R_k,\qquad C=\Pi_H A^{1/2}[R_0,\ldots,R_k].
\end{aligned}
```

A completion giving $`R_{k+1}`$ orthogonal to all earlier residuals exists exactly when $`\mathrm{rank}(C^\top B)\le d`$. All such choices are obtained by taking a $`d`$-space $`E\subset H`$ with

```math
C^\top(I-\Pi_E)B=0,\qquad
\mathrm{im}\,W_k=J_k^{-1}A^{-1/2}(U\oplus E).
```

Indeed, the possible spaces $`\mathrm{im}(A^{1/2}S_k)`$ are precisely $`U\oplus E`$. The residual update gives $`R_{k+1}=A^{1/2}(I-\Pi_E)B`$, proving the test and necessity of the rank bound. Conversely, $`\mathrm{im}(\Pi_{\mathrm{im}\,C}B)`$ has dimension $`\mathrm{rank}(C^\top B)`$. If $`\mathrm{rank}(C)\ge d`$, extend this image to a $`d`$-space inside $`\mathrm{im}\,C`$. Otherwise take a $`d`$-space in $`H`$ containing $`\mathrm{im}\,C`$. Both choices pass the test.

Require the test at every step up to a zero residual, including steps with $`d=0`$. This characterizes successful sequences. Mutually orthogonal nonzero residual spaces cannot continue indefinitely.

**One sequence that always works.** Keep earlier basis blocks mutually orthogonal. Let $`P`$ be their span, also spanned by the previous search blocks, and $`V=P^\perp`$. Maintain $`\mathrm{im}\,D_k\subset V`$ and mutual $`A`$-orthogonality of previous search blocks, initially vacuous. Then $`J_kV=(AP)^\perp`$. Indeed for $`i< k-1`$, $`AS_i=(W_i-D_{i+1})G_i`$ lies in $`P`$, and $`S_i^\top AS_{k-1}=0`$. For the last previous block use $`S_{k-1}^\top AJ_k=G_{k-1}W_{k-1}^\top`$. Equality follows by dimension.

If $`\dim V\ge b`$, choose $`W_k`$ inside $`V`$. This extends search orthogonality, and $`S_i^\top D_{k+1}=0`$ for $`i\le k`$ by the recurrence and $`S_k^\top W_k=I`$. If $`\dim V< b`$, let the columns of $`W_k`$ span a space containing $`V`$. Then $`\mathrm{im}(A^{-1}R_k)\subset (AP)^\perp\subset\mathrm{im}\,S_k`$, so $`R_{k+1}=0`$. This gives convergence within $`\lceil n/b\rceil`$ updates.

For example, take $`R_0=W_0=[e_1,e_2]`$, $`\Sigma_0=I`$ and

```math
A=\begin{pmatrix}1&0&-1&0\\0&1&0&0\\-1&0&3&1\\0&0&1&2\end{pmatrix}.
```

Its Schur complement after the first two coordinates has eigenvalues 1 and 3. Here $`D_1=[e_3,0]`$. With $`W_1=[e_3,(e_1+e_4)/\sqrt2]`$ the update gives $`R_2=[(e_1-e_3-e_4)/5,0]`$, violating orthogonality. Taking $`W_1=[e_3,e_4]`$ instead gives $`R_2=0`$.
