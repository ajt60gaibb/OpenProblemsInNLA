# RA-66 — Inverse trace estimation at cubic dimension

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`A`$ be real symmetric of order $`n=\lceil\kappa^3\rceil`$ with spectrum in $`[-\kappa,-1]\cup[1,\kappa]`$. Must an adaptive randomized algorithm using only products $`Av`$ take $`\Omega(\kappa\log n)`$ queries in the worst case to estimate $`\mathop{\mathrm{tr}}\nolimits(A^{-1})`$ to additive error $`5\|A^{-1}\|_F`$ with success probability $`2/3`$?

**Source.** Dereziński, Epperly & Meyer (2026), §2.4 following Cor. 2.7. [arXiv 2602.04842](https://arxiv.org/abs/2602.04842).

## Proposed solution

We use the Gaussian moment reduction of [Dereziński, Epperly and Meyer, Appendix A](https://arxiv.org/abs/2602.04842). We compare centered Wishart laws directly and allocate spectral multiplicities nonuniformly.

**A distance estimate.** Let $`W_N`$ be a real Wishart matrix of order $`b`$ and $`N`$ degrees of freedom with identity scale, and use $`H(P,Q)=\|\sqrt p-\sqrt q\|_{L^2}`$. Total variation is at most $`H`$, and squared $`H`$ for product laws is bounded by the sum of the squared distances, by multiplying the square-root affinities. For $`N\ge4b+12`$, $`|\Delta|\le N/2`$ and any real $`s`$ we claim

```math
 H^2(W_N,W_{N+\Delta}-sI)
 \le C\left(b^2\Delta^2/N^2+b(\Delta-s)^2/N\right).
```

For intermediate real degrees $`\nu\ge N/2`$ put $`a=\nu-b-1`$. The density on the positive definite cone is proportional to $`(\det W)^{a/2}\exp(-\mathrm{tr}(W)/2)`$ with normalizer $`2^{\nu b/2}\pi^{b(b-1)/4}\prod_{j=1}^b\Gamma((\nu-j+1)/2)`$. For $`T=\mathrm{tr}(W^{-1})`$ and $`U=\log\det W`$ we have

```math
\begin{aligned}
 \mathbb E T&=b/a,\qquad
 \mathrm{Var}(T)=\frac{2b(a+b)}{(a+1)a^2(a-2)},\\
 \mathrm{Cov}(U,T)&=-2b/a^2,\qquad
 \mathrm{Var}(U)=\sum_{j=1}^b\psi_1((\nu-j+1)/2)\le 2b/a+4b/a^2 .
\end{aligned}
```

Indeed the inverse principal block on $`h`$ coordinates is the inverse of a Wishart Schur complement with $`\nu-b+h`$ degrees of freedom. This follows also for real degrees by translating the principal block to its Schur complement in the density and factoring the determinant. For $`h=1`$ the inverse diagonal entry is an inverse $`\chi^2_{a+2}`$, with mean $`1/a`$ and variance $`2/(a^2(a-2))`$. For $`h=2`$ the Schur complement has the form

```math
 \begin{pmatrix}X&\sqrt X Z\\\sqrt X Z&Z^2+Y\end{pmatrix},
 \quad X\sim\chi^2_{a+3},\quad Y\sim\chi^2_{a+2},\quad Z\sim N(0,1)
```

independently, by substitution with Jacobian $`\sqrt X`$. Its inverse diagonal entries $`1/X+Z^2/(XY)`$ and $`1/Y`$ have covariance $`2/((a+1)a^2(a-2))`$, giving the trace variance. Differentiating $`\mathbb E T`$ gives half the covariance with $`U`$. Differentiating the log normalizer twice gives the log determinant variance after multiplying by four, with $`\psi_1(z)=\sum_{h\ge0}(z+h)^{-2}\le z^{-2}+z^{-1}`$.

Along the centered path $`W_\nu-\nu I`$ the log density derivative is $`\frac12(U-\mathbb E U+a(T-\mathbb E T))`$ in unshifted coordinates. Its second moment equals

```math
 \tfrac14\left(\mathrm{Var}(U)-4b/a+
 \frac{2b(a+b)}{(a+1)(a-2)}\right)=O(b^2/\nu^2),
```

since the last term is $`2b/a+O(b^2/a^2)`$. For translation in direction $`I`$ at fixed degrees the second moment is $`a^2\mathrm{Var}(T)/4=O(b/\nu)`$. The square-root density derivative has $`L^2`$ norm half the square root of the corresponding second moment. Extension by zero across the cone boundary permits integration along these paths. At eigenvalue crossings the determinant power $`a/4>1`$ vanishes there even with the logarithmic factor in the derivative. Thus the pointwise paths are absolutely continuous and the integral triangle inequality applies. Follow $`W_\nu-\nu I+NI`$ from $`N`$ to $`N+\Delta`$ and translate by $`(\Delta-s)I`$. Squaring the resulting length bound proves the claim.

**Annihilating low moments.** Put

```math
 m=\lfloor\kappa\log n/48\rfloor,\quad b=\lfloor m/3\rfloor,\quad
 l=m-b,\quad R=n^{7/12}.
```

For $`0\le j\le m`$ set $`\theta_j=j\pi/m`$, $`t_j=1+(\kappa^2-1)\sin^2(\theta_j/2)`$, $`x_j=\sqrt{t_j}`$. Set $`c_0=c_m=1/2`$ and the other $`c_j=1`$. With $`\rho=\log((\kappa+1)/(\kappa-1))`$ and $`z(t)=1-2(t-1)/(\kappa^2-1)`$ we have $`z(t_j)=\cos\theta_j`$ and $`z(0)=\cosh\rho`$. For the first-kind Chebyshev polynomial $`T_l`$ define

```math
 p(t)=\frac{1-T_l(z(t))/T_l(z(0))}{t},\qquad
 w_j=(-1)^j c_j\,p(t_j)/x_j .
```

Then $`p`$ is a polynomial of degree $`l-1`$, $`p(0)=(l/\kappa)\tanh(l\rho)`$ by differentiation, and $`|w_j|\le2/x_j^3`$. Folding the sum of a geometric progression on $`2m`$ points shows that $`\sum_j(-1)^j c_j\cos(q\theta_j)`$ is $`m`$ for odd multiples $`q`$ of $`m`$ and zero for all other nonnegative integers. Therefore

```math
 \sum_{j=0}^m\sum_{\sigma=\pm1}\sigma w_j(\sigma x_j)^r=0
 \qquad(0\le r\le2b).
```

Even powers cancel by sign. For $`r=2h+1`$ the remaining polynomial $`p(t)t^h`$ has degree at most $`m-2`$. In contrast,

```math
 \sum_j w_j/x_j=p(0)\sum_j(-1)^jc_j/t_j
 =p(0)\frac{m}{\kappa\sinh(m\rho)} .
```

The first equality removes the polynomial $`(p(t)-p(0))/t`$. For the second use $`1/t_j=\kappa^{-1}(1+2\sum_{q\ge1}e^{-q\rho}\cos(q\theta_j))`$, obtained by summing the geometric series. Since $`2/\kappa\le\rho\le3/\kappa`$ for $`\kappa\ge2`$, we obtain $`R\sum_j w_j/x_j\gtrsim n^{25/48}(\log n)^2`$ for large $`n`$.

**Integer spectra.** Let $`s_j=Rw_j`$ and $`\Delta_j`$ be its nearest integer. Put

```math
 u_j=x_j^{-2},\quad h_j=\min(1,2R/x_j^3),\quad
 S=\sum_j u_j,\qquad V=\sum_j h_j.
```

Then $`|\Delta_j|\le4R/x_j^3`$ and $`|\Delta_j-s_j|\le h_j`$. Since $`x_j^2\ge1+(\kappa^2-1)j^2/m^2`$ by concavity of sine, $`S=O(\log n)`$ and $`V=O(R^{1/3}\log n)`$, splitting the latter sum at $`j=(m/\kappa)R^{1/3}`$ and summing a cubic tail.

Use eigenvalues $`\sigma x_j`$ for signs $`\sigma=\pm1`$. For $`D_0`$ choose multiplicities

```math
 N_{j,\sigma}\ge\left\lfloor\frac n8\left(\frac1{m+1}+\frac{u_j}{S}
                  +\frac{h_j}{V}\right)\right\rfloor
```

summing to $`n`$, possible since the lower bounds sum to at most $`3n/4`$. For $`D_1`$ use $`N_{j,\sigma}+\sigma\Delta_j`$, preserving the sum. Uniformly $`N_{j,\sigma}\gtrsim n/m\gg b`$ and $`|\Delta_j|/N_{j,\sigma}\lesssim RS/(n x_j)=o(1)`$. The inverse trace difference is

```math
 2\sum_j\Delta_j/x_j\ge2R\sum_j w_j/x_j-(m+1)>10\sqrt n .
```

Both inverse Frobenius norms are at most $`\sqrt n`$, so the allowed answer intervals are disjoint.

Compare two independent arrays with respective blocks $`W_{N_{j,\sigma}}`$ and $`W_{N_{j,\sigma}+\sigma\Delta_j}-\sigma s_j I`$. The distance estimate and the bounds on the multiplicities give

```math
\begin{aligned}
 H^2&\lesssim b^2\sum_{j,\sigma}\frac{\Delta_j^2}{N_{j,\sigma}^2}
          +b\sum_{j,\sigma}\frac{(\Delta_j-s_j)^2}{N_{j,\sigma}}\\
 &\lesssim b^2 R^2 S^3/n^2+bV^2/n\\
 &=O(n^{-1/6}\log^5 n+n^{-5/18}\log^3 n)=o(1).
\end{aligned}
```

Here the first term uses $`\sum_j x_j^{-2}=S`$ and the second uses $`N_{j,\sigma}\gtrsim nh_j/V`$.

**Adaptive queries.** For a standard Gaussian $`n\times b`$ matrix $`G`$, the sequence $`(G^\top D^rG)_{0\le r\le2b}`$ is obtained by summing these blocks with coefficients $`(\sigma x_j)^r`$, since rows of $`G`$ split by eigenspace and the deterministic translations cancel at every such degree. Thus the two sequence laws have total variation $`o(1)`$.

To see why this controls an adaptive transcript for a Haar rotation $`UDU^\top`$, note that the sequence gives the full Gram matrix of $`D^a g_i`$ for columns $`g_i`$ of $`G`$ and $`0\le a\le b`$. Maintain an isometry between the internal and external spans of past queries and answers. At query $`i`$ the known component has a determined preimage. For a new component use the normalized projection of the fresh $`g_i`$ onto the internal orthogonal complement, scaled to its length. Extend the isometry accordingly. Multiply the internal query by $`D`$ by increasing powers by one, and map the answer's new component to a uniform vector of matching length in the remaining external complement. Skip zero components. Each step uses only the given Gram matrix and independent randomness. The unused Gaussian columns are untouched until their step, so this generates exactly the conditional uniform extensions of a Haar isometry. Degrees through step $`i`$ are at most $`i`$, and $`n>2b`$.

This common simulation cannot increase total variation. But success at least $`2/3`$ on every input would distinguish the two rotations with probability at least $`2/3`$ under each law by the disjoint intervals. This contradicts total variation $`o(1)`$ for $`b=\Theta(\kappa\log n)`$ queries.
