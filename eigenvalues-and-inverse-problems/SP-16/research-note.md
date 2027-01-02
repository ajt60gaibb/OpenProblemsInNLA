# SP-16 — A diagonal obstruction to polynomial Ritz conditioning

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every normal $`A\in\mathbb C^{n\times n}`$ and a uniform complex unit starting vector $`b`$, let $`Q`$ orthonormally span $`\mathcal K_k(A,b)`$ before breakdown. Is the minimum condition number of a diagonalizing eigenbasis of $`Q^*AQ`$ at most $`Cn^c`$ with probability at least $`0.99`$, for universal $`c,C`$?

**Source.** Amsel et al. (2026), Simons workshop, Problem 3.5. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

## Proposed solution

No. For all large integers $`k`$ we construct a diagonal matrix of order $`n=O(k^{14})`$ and a Krylov dimension $`K`$ for which the minimum eigenbasis condition number exceeds $`e^{2k}`$ with probability $`1-O(k^{-4})`$. This addresses the normal-input question in [Amsel et al., p. 25](https://arxiv.org/pdf/2602.05394#page=25). The earlier [two-step obstruction, Theorem 1.1](https://yangpliu.github.io/repo/two-step-ritz-obstruction/paper.pdf#page=4) uses nonnormal matrices.

**A weighted compression.** At distinct complex nodes $`\lambda_s`$ with positive masses $`\mu_s`$ use the norm $`\|f\|_\mu^2=\sum_s\mu_s|f(\lambda_s)|^2`$. Compress multiplication by $`z`$ orthogonally to degree $`< k`$, using more than $`k`$ nodes. Let $`F`$ have degree $`k`$ and be orthogonal to this space. Compression is multiplication modulo $`F`$, since subtracting a multiple of $`F`$ performs the projection. The vector $`1`$ is cyclic, so a multiple root makes the compression defective. Otherwise the spectral projection at a root $`\zeta`$ takes $`1`$ to $`F(z)/((z-\zeta)F'(\zeta))`$ by interpolation. Every eigenbasis has condition number at least the projection norm, hence at least

```math
\frac{\|F\|_\mu}{\|1\|_\mu(\max_s|\lambda_s|+|\zeta|)|F'(\zeta)|}.
```

Put $`p=4k+4`$, $`m=(k+1)p`$, $`b=10^{-3}`$. For $`0\le l\le k`$, $`0\le h< p`$, take

```math
\theta_h=2\pi h/p,\quad \lambda_{lh}=e^{l+i\theta_h},
\qquad \mu^0_{lh}=p^{-1}e^{-l^2}(1+2b\cos\theta_h).
```

We allow arbitrary relative mass errors at most $`k^{-3}`$. For $`\phi_j=e^{-j^2/2}z^j`$, $`0\le j\le k`$, the unperturbed Gram matrix $`G`$ is real tridiagonal by discrete Fourier orthogonality. Its diagonal and superdiagonal are

```math
a_j=\sum_{l=0}^k e^{-(l-j)^2},\qquad
b_j=b\sum_{l=0}^k e^{-((l-j)^2+(l-j-1)^2)/2}.
```

Thus $`1\le a_j\le3`$ and $`b/2\le b_j\le4b`$ by bounding the Gaussian tails by integrals. Taking absolute values before summing and completing the square gives the perturbed Gram matrix $`G+E`$ with

```math
|E_{ij}|\le C k^{-3}e^{-(i-j)^2/4}.
```

In particular $`G+E\succeq I/2`$ for large $`k`$, and $`\|1\|_\mu\le2`$.

**Relative control of small coefficients.** Write $`F=\sum c_j\phi_j`$ with $`c_k=1`$. In the unperturbed case the coefficients $`d_j`$ follow by tridiagonal elimination on the first $`k`$ rows,

```math
u_0=a_0,\quad u_j=a_j-b_{j-1}^2/u_{j-1},\qquad
d_k=1,\quad d_j=-b_jd_{j+1}/u_j\quad(j< k).
```

Inductively $`1/2\le u_j\le3`$, so $`b/6\le|d_j/d_{j+1}|\le1/100`$. Put $`D=\mathop{\mathrm{diag}}\nolimits (d_j)`$. If $`x_k=0`$ and $`f`$ denotes the first $`k`$ components of $`D^{-1}GDx`$, then

```math
f_j=u_j(x_j-x_{j+1})-(a_j-u_j)(x_{j-1}-x_j),
```

omitting the last term at zero. Since $`(a_j-u_j)/u_j\le1/2`$, successive differences are bounded by $`4\|f\|_\infty`$, hence $`\|x\|_\infty\le4k\|f\|_\infty`$. The norm of $`D^{-1}ED`$ on $`\ell^\infty`$ is $`O_b(k^{-3})`$ since $`\sum_{h\in\mathbb Z}e^{-h^2/4}(6/b)^{|h|}<\infty`$. Apply this to $`x=D^{-1}c-\mathbf1`$. Orthogonality gives $`f`$ as the first $`k`$ components of $`-D^{-1}ED(\mathbf1+x)`$, so $`\|x\|_\infty=O_b(k^{-2})`$.

Now $`F(0)\ne0`$, and the absolute sum of reciprocals in the sense $`|\sum_\zeta1/\zeta|=e^{-1/2}|c_1/c_0|`$ is bounded below by a positive constant. Thus some $`|\zeta|\le Ck`$. There

```math
|F'(\zeta)|\le2\sum_{j=1}^k j\,100^{j-k}e^{-j^2/2}(1+Ck)^{j-1}
\le 100^{-k}\exp(O((\log k)^2)),
```

by completing the square. Since $`\|F\|_\mu\ge1/\sqrt2`$ and the largest node modulus is $`e^k`$, the projection bound exceeds $`e^{3k}`$ for large $`k`$, with defective matrices assigned infinite condition number.

**Realizing the masses with a random start.** Put $`M=k^{12}`$, $`K=m+k`$, $`L(z)=\prod_s(z-\lambda_s)`$ and $`h_s=\sqrt{\mu_s^0/(2M)}/|L'(\lambda_s)|`$, indexing the $`m`$ original nodes by $`s`$. Use the diagonal matrix with each $`\lambda_s\pm\epsilon h_s`$ repeated $`M`$ times. For small positive $`\epsilon`$ these $`2m`$ nodes are distinct. An unnormalized standard complex Gaussian start gives the same Krylov space as its normalization. In the direction of its projection onto each eigenspace, the starting coordinate is $`\sqrt{w_{s,\pm}}`$ with independent gamma masses of mean and variance $`M`$. Vandermonde rank gives no breakdown up to $`K<2m`$ almost surely.

Use the weighted evaluation columns of

```math
1,z,\ldots,z^{m-1},\quad \epsilon^{-1}L(z)z^j\quad(0\le j< k).
```

In the limit $`\epsilon\downarrow0`$ the first group spans the lines in each pair directed along $`(\sqrt{w_+},\sqrt{w_-})`$. Projecting the last columns onto the perpendicular unit directions $`(\sqrt{w_-},-\sqrt{w_+})/\sqrt{w_++w_-}`$ gives, in pair $`s`$,

```math
2h_sL'(\lambda_s)\sqrt{\frac{w_+w_-}{w_++w_-}}\,\lambda_s^j.
```

The limiting columns therefore have full rank. The limiting diagonal operator acts as a scalar on each pair. Up to phases its compression is a direct sum of the original diagonal and the weighted compression above with

```math
\mu_s=\mu_s^0\frac{2w_+w_-}{M(w_++w_-)}.
```

A spectral projection on the second summand still gives a lower bound on the full projection norm even when eigenvalues coincide across summands.

With probability $`1-O(mk^6/M)=1-O(k^{-4})`$, all masses differ from $`M`$ by at most $`Mk^{-3}`$ by Chebyshev and the union bound. On this compact box the harmonic means satisfy the required relative error. The evaluation matrix $`B`$ has continuous orthonormalization $`B(B^*B)^{-1/2}`$ near the limiting box. Matrices admitting diagonalizers of condition number at most $`T`$ form a closed set by normalizing the diagonalizers to norm one and using compactness and the inverse norm bound. This also shows finite infima are attained. Thus a single sufficiently small deterministic $`\epsilon>0`$ gives condition number above $`e^{2k}`$ throughout the box. The order $`2mM`$ grows only polynomially, proving the assertion.
