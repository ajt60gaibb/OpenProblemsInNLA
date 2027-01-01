# SP-25 — Worst eigenbasis conditioning of integer matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Repeated eigenvalues allow changes of basis within each eigenspace even when distinct eigenspaces nearly coincide. The extremal condition number governs worst-case precision estimates for eigendecomposition.

## Problem statement

For diagonalizable $`n\times n`$ integer matrices with entries bounded by $`2^b`$, determine the sharp order of $`\max_A\log_2\min_{A=VDV^{-1}}\kappa_2(V)`$ with $`D`$ diagonal. Both factors may be complex.

## Relevance

The cost of reporting an accurate change of basis can exceed the cost of reporting the eigenvalues.

## References and status check

Srivastava (2023), Q4 and equations (5)–(6). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The survey gives $`\widetilde O(bn^3)`$ for the logarithm. The sharp order is the target, independent of improvements to this upper estimate alone.

## Solution claim — 2026-12-31

[Issue #527](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/527) by `magna2645` reports the following result and discloses AI assistance.

Uniformly for $`b\ge 0`$ as $`n\to\infty`$,

```math
\max_A \log_2 \min_{A=VDV^{-1}}\kappa_2(V)
=\Theta\!\left(n^2(b+\log_2 n)\right).
```

Here $`A`$ ranges over diagonalizable integer matrices with $`|A_{ij}|\le 2^b`$, and complex diagonalizations are allowed. The lower bound holds for **every** choice of eigenbasis of the constructed matrix.

**Upper bound.** Let $`\lambda_1,\ldots,\lambda_s`$ be the distinct eigenvalues and put $`M=2n\,2^b`$. The product of all pairwise distances is at least one by the discriminant of the monic square-free part of the characteristic polynomial. Hence the reciprocal of $`\prod_{j\ne i}|\lambda_i-\lambda_j|`$ is bounded by the product of the distances between the other roots. The spectral projections therefore satisfy

```math
P_i=\prod_{j\ne i}\frac{A-\lambda_j I}{\lambda_i-\lambda_j},
\qquad \|P_i\|_2\le M^{s-1+\binom{s-1}{2}}=M^{\binom{s}{2}}.
```

Choose the columns of $`V`$ orthonormally within each eigenspace. Then $`\|V\|_2\le\sqrt n`$ and $`\|V^{-1}z\|_2^2=\sum_i\|P_i z\|_2^2`$, giving the upper bound.

**Lower bound.** Use the construction and notation of [the SP-24 argument, steps 1–3](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/521). Take $`N=\lfloor n/6\rfloor`$, $`m=2N`$. Choose the coordinate vector $`e`$ so its squared projection onto the $`t`$-eigenspace of $`H`$ is at least $`1/m`$, possible by averaging. Recall that $`t`$ is the smallest positive eigenvalue of $`H`$. The two symmetric blocks $`D_\pm`$ have eigenvalues

```math
0 < x_+ < x_- < t,\qquad
x_- - x_+ \le 2^{-\Omega(N^2(b+\log_2 N))}.
```

Replace their direct sum by the integer matrix

```math
T=\begin{pmatrix}D_+&aa^\top\\0&D_-\end{pmatrix},
\qquad a=\begin{pmatrix}e\\0\end{pmatrix}.
```

This preserves the entry bound. The point is to couple the two nearby eigenvalues without creating any Jordan blocks.

**Equal eigenvalues.** In real orthonormal eigenbases of the two blocks, the coupling between eigenvectors $`u,v`$ is $`(u^\top a)(a^\top v)`$. If the eigenvalues agree, write $`y_u,y_v`$ for the last $`N`$ coordinates. Since $`C_\pm=R_\pm^{-1}`$ and $`R_+-R_-=2e_N e_N^\top`$,

```math
0=u^\top(D_+-D_-)v=-2(C_+y_u)_N(C_-y_v)_N.
```

Take the eigenvector $`(z,y)`$ for which $`(C_\sigma y)_N=0`$, with eigenvalue $`\lambda`$ and $`\xi=e^\top z`$. We have $`\lambda\ne 0`$ since the Schur complement of $`C_\sigma`$ is $`H`$, which is invertible. The last path equation gives $`y_N=0`$. Multiplying the path equations by $`R_\sigma`$ gives

```math
\lambda R_\sigma y-y=e_2\xi.
```

Working backwards from row $`N`$ through row 3 gives $`y_{N-1}=\cdots=y_2=0`$. Row 1 gives $`y_1=0`$, then row 2 gives $`\xi=0`$. Thus every coupling at equal eigenvalues vanishes. A block upper unitriangular similarity removes the remaining entries by dividing each by the corresponding eigenvalue difference. This proves diagonalizability.

**Nearby eigenvalues.** Let $`u_\sigma=(z,y)`$ be a real unit eigenvector for $`x=x_\sigma`$. With $`\xi=e^\top z`$ and the functions of SP-24,

```math
y=(xI-C_\sigma)^{-1}e_1\xi,\qquad
z=(xI-H)^{-1}e\,f_\sigma(x)\xi.
```

The walk expansion gives $`f_\sigma(x)=-x+O(x^2)`$ uniformly in $`N`$, so $`-2x\le f_\sigma(x)\le -x/2`$ for large $`N`$. Keeping the pole at $`t`$ in the spectral expansion of $`g`$, and bounding the total contribution from negative eigenvalues by $`1/x`$, gives

```math
-\frac{2}{x}\le \frac1{f_\sigma(x)}=g(x)
\le \frac1x-\frac1{m(t-x)} .
```

Thus $`t-x\ge x/(3m)`$. The two resolvent norms for $`H`$ and $`C_\sigma`$ are at most $`3m/x`$ and $`3`$, respectively, since $`\|R_\sigma\|_2\le 2`$ and $`t\to 0`$. Consequently $`\|z\|_2\le 6m|\xi|`$, $`\|y\|_2\le 3|\xi|`$, and $`|a^\top u_\sigma|\ge 1/(6m+3)`$.

Let $`p`$ equal one at $`x_+`$ and zero at all other distinct eigenvalues of $`T`$, by polynomial interpolation. Expanding powers of the triangular block matrix gives the divided difference

```math
u_+^\top [p(T)]_{12}u_-=
\frac{(u_+^\top a)(a^\top u_-)}{x_+-x_-}.
```

For any diagonalization, $`p(T)`$ is similar via $`V`$ to a diagonal zero-one matrix. Hence

```math
\kappa_2(V)\ge\|p(T)\|_2
\ge \frac{1}{(6m+3)^2(x_- - x_+)} .
```

Padding with zeros to order $`n`$ preserves the projector bound. Taking logarithms proves the lower estimate.
