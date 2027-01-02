# SP-71 — The sharp height exponent for integer intertwiners

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For rationally similar integer matrices $`A,B`$ of order $`n`$ and maximum absolute entry at most $`H`$, determine the worst-case minimum of $`\|S\|_{\max}`$ over nonsingular integer $`S`$ satisfying $`AS=SB`$. How does the sharp exponent of $`H`$ grow with $`n`$?

**Source.** Abrams et al. (2022), §6, question 4. [*On Eigenvalue Gaps of Integer Matrices*](https://arxiv.org/abs/2212.07032).

## Proposed solution

Write $`M_n(H)`$ for the worst-case minimum in the question, with $`H\ge1`$. Then

```math
M_n(H)=\Theta_n(H^{\max(n-1,2n-4)}).
```

Also $`\log M_n(H)=\Theta(n(\log n+\log H))`$ uniformly in $`H\ge1`$ for large $`n`$.

**Lower bound.** For $`n\ge3`$ put $`r=n-1`$, let $`J_r`$ be the nilpotent Jordan block with superdiagonal ones, and set

```math
x=e_{r-1},\quad C_a=aJ_r+J_r^2,\quad
L_a=\begin{pmatrix}C_a&x\\0&0\end{pmatrix}.
```

For positive integers $`a`$, $`C_a`$ has index $`r`$ and $`x`$ is in its image, so $`L_a`$ is rationally similar to $`J_r\oplus0`$. Take $`a=\lfloor H\rfloor`$, $`b=\max(1,a-1)`$, $`A=L_a`$, $`B=L_b^T`$. Write $`Se_n=(v,t)^T`$. Since $`Be_n=0`$, we have $`C_a v=-tx`$. If $`t=0`$ then $`v\in\langle e_1\rangle`$ and $`Se_n\in\mathrm{im}\,A`$. Yet $`e_n\notin\mathrm{im}\,B`$ since $`\ker C_b^T=\langle e_r\rangle`$ is orthogonal to $`x`$. This contradicts $`S\,\mathrm{im}\,B=\mathrm{im}\,A`$ and invertibility.

Solving from the bottom gives $`v_r=-t/a,\ldots,v_2=(-1)^{r-1}t/a^{r-1}`$. Transposing the intertwining equation exchanges $`a,b`$ and replaces $`S`$ by $`S^T`$. Hence the same nonzero integer $`t`$ is divisible by both $`a^{r-1}`$ and $`b^{r-1}`$. Coprimality gives $`|t|\ge(ab)^{n-2}`$. For $`n=2`$ use $`A=aJ_2`$, $`B=J_2`$, which force $`S_{21}=0`$ and $`S_{11}=aS_{22}`$. Order one gives $`M_1(H)=1`$.

**Short Jordan chains from minors.** Fix an eigenvalue $`\lambda`$ with block sizes $`s_1,\ldots,s_t`$. For $`1\le j\le\max s_i`$ define

```math
b_j=\#\{i:s_i\ge j\},\quad d_j=\sum_{s_i< j}s_i,\quad r_j=n-b_j.
```

The minimum vanishing order at zero of order-$`r_j`$ minors of $`L(z)=A-(\lambda+z)I`$ is $`d_j`$, and that of the next size is at least $`d_j+j`$. Indeed over $`\mathbb C[[z]]`$ the blocks at other eigenvalues are units, and each block of size $`s`$ at $`\lambda`$ has $`s-1`$ unit Smith factors and one factor $`z^s`$, by its determinant and a unit minor. The minima are sums of the smallest local exponents.

Write $`r=r_j`$, $`d=d_j`$. Choose row and column sets $`I,P`$ with $`D=\det L_{I,P}`$ of order of vanishing $`d`$. For each $`l\notin P`$ form

```math
w_l=D,\qquad w_P=-\mathrm{adj}(L_{I,P})L_{I,l},\qquad
w_i=0\quad(i\notin P\cup\{l\}).
```

For $`r=0`$ use $`w=e_l`$. The entries are signed minors or zero, and $`Lw`$ consists of zeros and signed minors of the next size. Therefore $`z^{-d}w(z)=\sum_{a\ge0}z^a v_a`$ gives

```math
(A-\lambda I)v_0=0,\qquad (A-\lambda I)v_a=v_{a-1}\quad(1\le a< j).
```

The $`b_j`$ heads are independent by the coordinates outside $`P`$. They span $`\ker(A-\lambda I)\cap\mathrm{im}(A-\lambda I)^{j-1}`$ by its Jordan dimension. Descending in $`j`$, extend the heads of longer chains to a basis of this space by choosing from the new heads. This gives the correct number of chains of each length. Independence follows by applying the highest power corresponding to an index present in any proposed relation.

Entries of $`v_a`$ are integer polynomials in $`\lambda`$, hence algebraic integers. On $`|z|=H`$ the norm of $`L(z)`$ is at most $`(2n+1)H`$. Cauchy's estimate on the minors gives

```math
\|v_a\|_{\max}\le(2n+1)^r H^{r-d-a},
```

also for all conjugates.

**Multiple blocks.** When $`t\ge2`$, $`r_j-d_j\le n-t\le n-2`$. Pair the chosen chains with chains of $`B^T`$ constructed identically by length. Sum the matrices $`\sum_{a=0}^{j-1}v_a w_{j-1-a}^T`$ over pairs, now writing $`w_a`$ for the second chain. This intertwines by the chain equations. Its rank is the algebraic multiplicity, since it factors through the two full-column-rank chain matrices and a reversal permutation. Its image lies in the $`\lambda`$ primary space and it kills all other primary spaces by intertwining. It thus gives an isomorphism on this part.

Make choices once per algebraic conjugacy class and transport by each embedding of $`\mathbb Q(\lambda)`$. The sum $`S_0`$ over all multiple-block eigenvalues has integer entries by the field trace of algebraic integers, and

```math
\|S_0\|_{\max}\le n(2n+1)^{2n}H^{2n-4}.
```

**Single blocks.** For the common characteristic polynomial $`\chi(x)=\sum_{\ell=0}^n c_\ell x^\ell`$ set

```math
U(X)=\sum_{\ell=1}^n c_\ell\sum_{a=0}^{\ell-1}A^a X B^{\ell-1-a}.
```

Telescoping and Cayley–Hamilton give $`AU=UB`$. On a single block of length $`s`$ choose the corresponding part of $`X`$ in Jordan coordinates equal to $`e_se_1^T`$. Writing $`\chi(\lambda+z)=\sum_{l\ge s}a_l z^l`$, the divided difference of $`\chi`$ gives this part of $`U`$ as

```math
\sum_{l\ge s}a_l\sum_{p+q=l-1}J_s^p e_se_1^T J_s^q.
```

The inner sum at $`l=s`$ is the identity and subsequent sums are strictly upper triangular, with $`a_s\ne0`$. Thus each single-block determinant is a nonzero polynomial in $`X`$, while each multiple-block part of $`S_0+U(X)`$ is already invertible at zero. Their product shows that $`\det(S_0+U(X))`$ is not identically zero. Its degree is at most $`n`$, so repeated univariate interpolation supplies an integer choice of entries in $`\{0,\ldots,n\}`$ making it nonzero.

For this choice $`\|X\|_2\le n^2`$ and $`|c_\ell|\le\binom n\ell(nH)^{n-\ell}`$, giving $`\|U(X)\|_{\max}\le n^3 2^{n-1}(nH)^{n-1}`$. This proves the fixed-order exponent and the uniform logarithmic upper bound.

For the remaining logarithmic lower bound at $`H=1`$, [Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf) give an invertible binary matrix $`C`$ of order $`n-1`$ and a coordinate vector $`x`$ with $`\|C^{-1}x\|_{\max}\ge n^{cn}`$ for some absolute $`c>0`$ and large $`n`$. Take $`A=\left(\begin{smallmatrix}C&x\\0&0\end{smallmatrix}\right)`$ and $`B=C\oplus0`$, which are rationally similar. The last column of $`S`$ is a nonzero integer multiple of $`(-C^{-1}x,1)^T`$. Combine this with monotonicity in $`H`$ and the first lower bound.
