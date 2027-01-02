# SP-46 — A counterexample for shifted Grünwald matrices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`1<\alpha<2`$ put $`g_k=(-1)^k\binom{\alpha}{k}`$ for $`k\ge0`$, zero otherwise, and $`G_n=[g_{i-j+1}]_{i,j=1}^n`$. For every positive continuous $`a`$ on $`[0,1]`$, do the empirical eigenvalue measures of $`\mathrm{diag}(a(i/(n+1)))G_n`$ converge weakly to the law of $`a(X)e^{-iT}(1-e^{iT})^\alpha`$ for independent uniform $`X\in[0,1]`$, $`T\in[-\pi,\pi]`$, using the principal power?

**Source.** Khan et al. (2026), question a3 after Theorem 3.5, positive continuous case. [*Structure-preserving preconditioning of discrete space-fractional diffusion equations with variable coefficient and θ-Method*](https://arxiv.org/abs/2603.15122).

## Proposed solution

Take $`a(x)=1/(2-x)`$. For every $`1<\alpha<2`$ no subsequence converges to the proposed law $`M`$. Write $`A_n=D_n(a)G_n`$, $`N=n+1`$ and

```math
f(\theta)=e^{-i\theta}(1-e^{i\theta})^\alpha=\sum_{k\ge0}g_ke^{i(k-1)\theta}.
```

The binomial recurrence gives $`g_k=O(k^{-1-\alpha})`$, so the series converges absolutely and the matrix norms are bounded uniformly. On $`0<\theta<\pi`$ the symbol is locally holomorphic and $`\Im(f'/f)=\alpha/2-1<0`$, by writing $`1-e^{i\theta}=2\sin(\theta/2)e^{i(\theta-\pi)/2}`$. The values $`z=a(x_0)f(\theta_0)`$ with $`0< x_0<1`$ and $`0<\theta_0<\pi`$ form an open set by the nonzero real Jacobian.

**An exponentially small singular value.** For each such $`z`$ define a local holomorphic phase by

```math
\phi(\theta_0)=0,\quad \phi'=i(2-f/z),\quad
\phi'(\theta_0)=ix_0,\quad \Re\phi''(\theta_0)=(2-x_0)(\alpha/2-1)<0.
```

Choose a short closed interval $`I`$ centered at $`\theta_0`$ with $`\Re\phi\le-c(\theta-\theta_0)^2`$. For all integers $`j`$ set $`u_j=\int_I e^{N\phi(\theta)-ij\theta}\,d\theta`$. At the nearest integer $`j_0`$ to $`Nx_0`$, Gaussian domination after scaling by $`\sqrt N`$ gives

```math
\sqrt N\,e^{ij_0\theta_0}u_{j_0}\longrightarrow
\int_{\mathbb R}e^{\phi''(\theta_0)t^2/2}\,dt\ne0.
```

For $`j\le0`$ or $`j\ge N`$, $`u_j=O(e^{-c'N})`$ uniformly. Indeed take a thin rectangle about $`I`$ on which $`\Im\phi'`$ stays in a compact subinterval of $`(0,1)`$. The derivative of $`\Re(\phi-i(j/N)\theta)`$ in the upward direction is $`j/N-\Im\phi'`$. Shift upward for $`j\le0`$ and downward for $`j\ge N`$ by a fixed small distance. The displaced integral and the two connecting segments have uniformly negative real phase.

Absolute convergence and $`f=z(2+i\phi')`$ now yield by integration by parts

```math
\sum_{k\ge0}g_k u_{j+1-k}
=\int_I f(\theta)e^{N\phi-ij\theta}\,d\theta
=z(2-j/N)u_j+\frac{iz}{N}[e^{N\phi-ij\theta}]_{\partial I}.
```

The boundary term is exponentially small, as is the error after setting all $`u_j`$ outside $`1,\ldots,n`$ to zero by the uniform bound and absolute summability. Multiplying by $`a(j/N)`$ and dividing by the norm of the retained vector proves $`s_{\min}(A_n-zI)\le e^{-c_z n}`$ for some $`c_z>0`$ and all large $`n`$.

**The resulting potential deficit.** The singular values $`s_j`$ of $`A_n-zI`$ have limiting law $`|z-\xi|`$ for $`\xi`$ of law $`M`$. Indeed truncate the absolutely summable series to fixed bandwidth. For each fixed power of the shifted Gram matrix, expand the normalized trace. Away from finitely many boundary rows, replacing every sample in each product by its starting value makes a uniform $`o(1)`$ error. The diagonal then equals the constant Fourier coefficient of the corresponding even power of the shifted symbol modulus. Riemann sums and polynomial approximation give the claim at fixed bandwidth, and the tail tends uniformly to zero in operator norm.

Write $`L_\nu(z)=\int\log|z-\xi|\,d\nu(\xi)`$ and let $`\mu_n`$ be the eigenvalue law. For fixed $`0<\epsilon<1`$ the determinant identity and the smallest singular value bound give

```math
L_{\mu_n}(z)\le\frac1n\sum_j\log\max(s_j,\epsilon)-c_z-\frac{\log\epsilon}{n}.
```

Taking the upper limit and then $`\epsilon\downarrow0`$ gives $`\limsup L_{\mu_n}(z)\le L_M(z)-c_z`$ throughout the open set.

Weak convergence to $`M`$ along a subsequence would imply $`L^1_{\rm loc}`$ convergence of the potentials because the measures have common compact support. Indeed truncate the kernel below at $`-K`$, use bounded convergence on compacts, and note that the discarded kernel has plane $`L^1`$ norm $`O(e^{-2K})`$ uniformly under translation. A further subsequence would converge almost everywhere to the almost everywhere finite $`L_M`$, contradicting the strict deficit on an open set.
