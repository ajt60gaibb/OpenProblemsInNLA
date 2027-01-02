# SP-61 — The mesh correction for a tridiagonal determinant with jumps

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For real right-continuous piecewise $`C^2`$ functions $`b,c`$ on $`[0,1]`$ with finitely many jumps and $`\inf b>2\|c\|_\infty`$, let $`J_n`$ be symmetric tridiagonal with diagonal $`b(j/n)`$, $`1\le j\le n`$, and upper diagonal $`-c((j+1/2)/n)`$, $`1\le j< n`$. Determine the correction to the leading integral in $`\log\det J_n`$ up to $`o(1)`$, including its dependence on the position of each jump relative to the grid.

**Source.** Bourget, Alvarez Loya and McMillen, [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084), Problem 6. The catalog asks for the real symmetric, strictly dominant case. [Bourget and McMillen, Theorem 3](https://doi.org/10.4171/JST/237) treat the constant off-diagonal case with jumps in the diagonal.

## Proposed solution

Set

```math
\rho=\frac{b+\sqrt{b^2-4c^2}}2,\qquad f=\log\rho,\qquad
 t=c/\rho,\qquad r=t^2.
```

Subscripts $`0,1`$ denote limits from the interior. At each internal partition point $`\xi`$, use $`-,+`$ for the left and right limits. Define

```math
s_\xi=\lceil n\xi\rceil-n\xi,\qquad
 \tau_\xi=\begin{cases}
 c_- & 0\le s_\xi<1/2,\\
 c_+ & 1/2\le s_\xi<1 .
 \end{cases}
```

The answer is

```math
\begin{aligned}
 \log\det J_n-n\int_0^1 f(x)\,dx
 &=\frac{f_1-f_0}{2}-\frac12\log[(1-r_0)(1-r_1)]\\
 &\quad+\sum_\xi\left[(1/2-s_\xi)(f_+-f_-)
  +\log\frac{1-\tau_\xi^2/(\rho_-\rho_+)}
             {\sqrt{(1-r_-)(1-r_+)}}\right]\\
 &\quad+\log\left(1+\frac{b(1)-b_1}{\rho_1}\right)+o(1).
\end{aligned}
```

At a jump on a grid point the diagonal uses the new value while the incoming edge uses the old one. At a jump on an edge midpoint the edge itself uses the new value. The final logarithm allows an isolated choice of $`b(1)`$. The formula holds if each piece extends absolutely continuously to its endpoints, in particular under the usual one-sided $`C^2`$ convention. We give a version for weaker endpoint regularity at the end.

**A jump at one half.** Let $`b=5`$ and let $`c`$ jump from $`0`$ to $`2`$ at $`1/2`$. Then $`\rho_-=5`$, $`\rho_+=4`$, and $`s_{1/2}`$ is zero for even $`n`$ and $`1/2`$ for odd $`n`$. The formula predicts

```math
\frac{\det J_n}{20^{n/2}}\longrightarrow
\begin{cases}
16/15 & \text{along even }n,\\
32/(15\sqrt 5) & \text{along odd }n.
\end{cases}
```

We can check both limits directly. A block of order $`k`$ with diagonal $`5`$ and off-diagonal $`-2`$ has determinant $`T_k=(4^{k+1}-1)/3`$ by the tridiagonal recurrence. For $`n=2m`$ the incoming edge at the jump vanishes, so $`\det J_n=5^{m-1}T_{m+1}`$. For $`n=2m+1`$ the midpoint lies exactly at the jump. Eliminating the first $`m`$ nodes gives $`\det J_n=5^m(T_{m+1}-4T_m/5)`$.

**One interval.** For the block calculation use $`b_1`$ and $`c_1`$ at $`x=1`$ and cut the edges crossing partition points. No edge samples $`c(1)`$. We restore the original final diagonal below. Split the grid into blocks by assigning a node exactly at an internal partition point to the right. Include node $`n`$ in the final block. Write $`l,\ldots,u`$ for the indices in one block and $`L,R`$ for its one-sided endpoint limits. Within a block a subscript $`j`$ denotes evaluation at $`j/n`$. In the main formula subscripts $`0,1`$ still denote the two interior limits.

Divide row and column $`j`$ by $`\sqrt{\rho_j}`$. The resulting block $`H`$ has diagonal $`1+r_j`$ and incoming edge $`-a_j`$, where $`a_j=c((j-1/2)/n)/\sqrt{\rho_{j-1}\rho_j}`$. Let $`D`$ be unit lower bidiagonal with incoming entry $`-t_j`$. Then

```math
H=H_0+E+r_l e_l e_l^\top,\qquad H_0=DD^\top,
 \qquad E_{j-1,j}=E_{j,j-1}=t_j-a_j,
```

with other entries of $`E`$ zero. The $`e_j`$ denote coordinate vectors. All $`|t_j|`$ and $`|a_j|`$ are at most a fixed $`q<1`$, since $`\inf\rho>\|c\|_\infty`$. Hence $`\|D^{-1}\|_2\le(1-q)^{-1}`$. Uniform continuity on the piece gives $`\|E\|_2=o(1)`$, and bounded variation gives $`\sum_{j=l+1}^u|t_j-a_j|=O(1)`$. Consequently $`\|E\|_F^2=o(1)`$. Since $`\det H_0=1`$, expanding the logarithm on the eigenvalues of $`D^{-1}ED^{-\top}`$ yields

```math
\log\det(H_0+E)=2\sum_{j=l+1}^u (H_0^{-1})_{j-1,j}(t_j-a_j)+o(1).
```

**Evaluating the sum.** The inverse of $`D`$ has entries $`\prod_{i=j+1}^k t_i`$ for $`k\ge j`$ in position $`(k,j)`$. Thus

```math
(H_0^{-1})_{j-1,j}=t_j\sum_{k=j}^u\prod_{i=j+1}^k r_i .
```

We may replace this by $`t_j/(1-r_j)`$ in the preceding sum. Truncating after $`M`$ terms costs $`O(q^{2M})`$ in the sum, the first $`M`$ terms converge uniformly to the corresponding geometric terms away from the last $`M`$ nodes, and those last nodes contribute $`o(1)`$ for fixed $`M`$.

For any absolutely continuous $`v`$ on the piece,

```math
\sum_{j=l+1}^u\left|v((j-1/2)/n)-(v_{j-1}+v_j)/2\right|=o(1).
```

Indeed the two half-cell integrals of $`v'`$ cancel for a constant derivative. Approximate $`v'`$ in $`L^1`$ by continuous functions and use uniform continuity. Apply this to $`c`$. Taylor expansion of the smooth functions of the two positive arguments $`\rho_{j-1},\rho_j`$ then gives

```math
a_j=(t_{j-1}+t_j)/2+\epsilon_j,\qquad \sum_j|\epsilon_j|=o(1).
```

The additional errors are bounded by a constant times $`|\Delta\rho_j|^2+|\Delta c_j|^2`$, with $`\Delta v_j=v_j-v_{j-1}`$, and their sum tends to zero by continuity and bounded variation. Therefore

```math
\log\det(H_0+E)=\sum_{j=l+1}^u\frac{t_j\Delta t_j}{1-t_j^2}+o(1)
 =\frac12\log\frac{1-r_L}{1-r_R}+o(1).
```

**Block ends.** The inverse of $`H_0+E`$ differs from $`H_0^{-1}`$ by $`o(1)`$ in norm. The latter has endpoint diagonal entries tending to $`1/(1-r_L)`$ and $`1`$, with corner entry $`O(q^{u-l})`$, by the product formula. Restoring $`r_l e_l e_l^\top`$ multiplies the determinant by $`1/(1-r_L)+o(1)`$ by the determinant lemma. The rank-one inverse formula puts the two endpoint diagonals at $`1+o(1)`$ and leaves the corner $`o(1)`$. After undoing the scaling, the block contributes

```math
\sum_{j=l}^u f_j-\tfrac12\log[(1-r_L)(1-r_R)]+o(1)
```

to the log determinant. Its inverse on the two endpoints tends to $`\mathop{\mathrm{diag}}\nolimits(1/\rho_L,1/\rho_R)`$.

**Reconnecting the blocks.** All missing edges and the last diagonal adjustment act on these finitely many endpoints. Write the correction as $`U B U^\top`$ where $`U`$ selects the endpoint coordinates and $`J_{\rm cut}`$ is the cut matrix. The determinant ratio is $`\det(I+U^\top J_{\rm cut}^{-1}U B)`$. Each block length tends to infinity. Thus, to error $`o(1)`$, the inverse compression may be replaced by the diagonal limits just computed. The incoming edge of node $`\lceil n\xi\rceil`$ is sampled at $`\xi+(s_\xi-1/2)/n`$. Its entry is $`-\tau_\xi+o(1)`$. The resulting two-by-two determinant contributes $`1-\tau_\xi^2/(\rho_-\rho_+)`$, and the last node contributes $`1+(b(1)-b_1)/\rho_1`$. All factors are bounded away from zero by strict dominance.

**Quadrature.** In the sum of $`f_j`$ still use the interior value at one. Subtract the steps $`(f_+-f_-)\mathbf1_{[\xi,1]}`$ to obtain an absolutely continuous function. Its right-endpoint sum minus $`n`$ times its integral tends to half its endpoint difference. Indeed the error is the integral of its derivative against the fractional part of $`nx`$, which converges in this pairing to the mean $`1/2`$ by approximation with continuous functions. For each unit step the error is exactly $`1-s_\xi`$. Combining these terms gives the displayed formula.

**If only interior smoothness is imposed.** Suppose the pieces extend continuously to their ends but their derivatives need not be integrable. An explicit correction still follows with two replacements. Retain the exact sampled difference $`\sum_j f_j-n\int f`$ in place of the quadrature terms. In the normalized block calculation replace $`-\tfrac12\log[(1-r_L)(1-r_R)]`$ by

```math
-\log(1-r_L)+
 \sum_{k=1}^{\lceil 2\log_2 n\rceil}
 \frac{(-1)^{k+1}}{k}\mathop{\mathrm{tr}}\nolimits\big[(D^{-1}ED^{-\top})^k\big].
```

Count this expression once per block. For each interface add $`\log(1-\tau_\xi^2/(\rho_-\rho_+))`$ alone, since the block terms already account for the endpoints. Keep the final diagonal correction. The product formula makes all entries explicit. The norm of the matrix inside the powers tends to zero by uniform continuity. Once this norm is at most $`1/2`$, the omitted tail is $`O(n\,2^{-\lceil2\log_2 n\rceil})`$. The endpoint and interface calculations use only this norm convergence and remain valid.
