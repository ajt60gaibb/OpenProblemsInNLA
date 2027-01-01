# MF-36 — Convergence and enclosures for a Karcher mean limit

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Write $`T_n(f)=[\widehat f(i-j)]`$, $`D=\mathrm{diag}((j/n)^2)_{j=1}^n`$ and let $`X_n`$ be the positive definite solution of $`\sum_{A}\log(X_n^{-1/2}AX_n^{-1/2})=0`$ for $`A=T_n(3+2\cos\theta),D,DT_n(4-2\cos\theta)D`$. Does $`n^2\lambda_{\min}(X_n)`$ converge to a strictly positive limit, and what is it?

**Source.** Khan (2025), §§4.2.3 and 4.2.8.2, Table 4.2, leading-constant refinement. [*GLT matrix-sequences and few emblematic applications*](https://arxiv.org/abs/2511.06312).

## Proposed solution

The limit is positive. The following enclosures specify it to arbitrary accuracy. We use $`4-2\cos\theta`$ as in the question and [Khan, §4.2.3](https://arxiv.org/abs/2511.06312). A different third symbol is printed in §4.2.8.2.

Write $`G`$ for the equal-weight Karcher mean. For the path adjacency matrix $`H_N`$, put $`J_N=\mathrm{diag}(1,\ldots,N)`$, $`A_N=3I+H_N`$ and $`B_N=4I-H_N`$. Define

```math
\begin{aligned}
 Y_N&=G(A_N,J_N^2,J_N^2 B_N J_N^2),\qquad a_N=\lambda_{\min}(Y_N),\\
 d_N&=1-\cos(\pi/(2N)),\qquad q_N=((1+2d_N)(1+d_N))^{1/3}.
\end{aligned}
```

The answer is the unique $`L`$ satisfying

```math
 a_N/q_N\le L\le a_N\quad(N\ge1),\qquad
 2^{1/3}\le L\le12^{1/3},\qquad q_N-1\le\pi^2/(8N^2).
```

**Comparison and compression.** For a triple $`C`$, write $`F_C(Z)=\sum_i\log(Z^{-1/2}C_iZ^{-1/2})`$. If $`F_C(Z)\succeq0`$, then $`Z\preceq G(C)`$, and both inequalities can be reversed together.

By congruence normalize $`Q=G(C)`$ to $`I`$. Indeed under congruence by $`S`$ the residual transforms by the unitary $`Z^{1/2}S(S^*ZS)^{-1/2}`$. For a top unit eigenvector $`v`$ of $`Z`$ with eigenvalue $`\lambda`$, the integral formula gives

```math
 v^*\log(Z^{-1/2}C_iZ^{-1/2})v=
 \int_0^\infty\left(\frac1{1+t}-\lambda v^*(C_i+tZ)^{-1}v\right)dt
 \le v^*\log(C_i/\lambda)v .
```

Here $`Z\preceq\lambda I`$. Summing gives $`0\le -3\log\lambda`$. Use the bottom eigenvector for the reverse assertion. Comparison and operator monotonicity of the logarithm imply monotonicity in each input. The equation and uniqueness give preservation of direct sums and $`G((c_i C_i)_i)=(c_1c_2c_3)^{1/3}G(C)`$ for positive scalars.

For an isometry $`W`$, set $`Z=W^*QW`$ and $`U=Q^{1/2}WZ^{-1/2}`$. Then $`U^*U=I`$. Applied to $`D_i=Q^{-1/2}C_iQ^{-1/2}`$, the inequality
$`\log(U^*D_iU)\succeq U^*\log(D_i)U`$
gives $`F_{(W^*C_iW)_i}(Z)\succeq0`$ upon summation. This inequality follows by integrating the inverse compression inequality from the Schur complement. Thus

```math
 W^*G(C)W\preceq G((W^*C_iW)_i).
```

**Enclosures.** Scaling gives $`n^2 X_n=Y_n`$. Compressing the inputs in dimension $`m>N`$ onto the first $`N`$ coordinates gives the inputs for $`Y_N`$, hence $`a_m\le a_N`$. Also $`Y_m\succeq G(I,J_m^2,2J_m^4)=2^{1/3}J_m^2`$. The limit exists with the stated coarse bounds since $`a_1=12^{1/3}`$.

For each input $`C_i`$ in dimension $`m`$, form $`C_i^\oplus`$ by taking the direct sum of its restrictions to $`1,\ldots,N`$ and $`2,\ldots,m`$. The second block of the mean is bounded below by $`4\cdot2^{1/3}I`$, which exceeds $`a_1 I`$. Thus $`G(C^\oplus)\succeq a_N I`$. Use the isometry

```math
 \theta_j=\frac\pi2\min\{(j-1)/N,1\},\qquad
 Wz=((z_j\cos\theta_j)_{j=1}^N,(z_j\sin\theta_j)_{j=2}^m).
```

Compression preserves diagonals and multiplies each edge by $`\cos(\theta_{j+1}-\theta_j)`$, equal to $`1-d_N`$ for $`j\le N`$ and one elsewhere. The affected edges have adjacency matrix of norm at most two. Using $`A_m\succeq I,\ B_m\succeq2I`$, before congruence by $`J_m^2`$ in the third input, bounds the compressed inputs above by $`(1+2d_N)A_m,\ J_m^2,\ (1+d_N)J_m^2 B_mJ_m^2`$. Consequently

```math
 a_N I\preceq W^*G(C^\oplus)W\preceq G((W^*C_i^\oplus W)_i)\preceq q_N Y_m .
```

Let $`m`$ tend to infinity. The arithmetic-geometric mean inequality gives $`q_N\le1+d_N`$, as required.

**Effective evaluation.** For rational positive definite $`P`$, the sum over $`i`$ of the integrals from zero to one of

```math
 \frac{P-P((1-t)P+tC_i)^{-1}P}{t}
```

is $`P^{1/2}F_C(P)P^{1/2}`$. Each integrand decreases in the Loewner order by the scalar formula $`(x-1)/(1+t(x-1))`$ after congruence, with value $`C_i-P`$ at zero. Right and left Riemann sums therefore certify strict positive and negative signs, respectively. Search over pairs of rational positive matrices and meshes for opposite strict signs. Comparison brackets $`Y_N`$ between these matrices. Arbitrarily tight brackets exist by rational approximation near $`(1\pm\eta)Y_N`$ for $`\eta>0`$ small, where the signs are strict. Their smallest eigenvalues can be enclosed by rational bisection. Together with the bound on $`q_N`$, this supplies an algorithm for $`L`$.
