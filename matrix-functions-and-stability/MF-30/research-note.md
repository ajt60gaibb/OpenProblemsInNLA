# MF-30 — A linear remainder bound for a repeated pole

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`s\ge1`$ let $`B_s`$ be the supremum of $`r`$ for which some $`R(z)=P(z)/(1-z/b)^s`$ with $`b>0`$, $`P`$ real of degree at most $`s`$, and $`R(z)-e^z=O(z^3)`$ at zero satisfies $`R^{(j)}(x)\ge0`$ for all $`j\ge0`$ on $`[-r,0]`$. Is $`B_s\le s^2/\pi^2+Cs`$ for an absolute $`C`$?

**Source.** Sunil (2026), Theorem B and explicit conjecture on p. 23. [*Threshold factors of rational approximations to the exponential grow quadratically*](https://hexagonmath.org/pdf/2612.01797v1).

## Proposed solution

For the repeated-pole family in the question the answer is affirmative. For every positive integer $`s`$ we obtain

```math
 B_s\le \coth^2\!\left(\frac{\pi}{s+4}\right)+\frac94s
 \le \frac{s^2}{\pi^2}+6s .
```

This addresses the uniform bound on [p. 23 of Sunil](https://hexagonmath.org/pdf/2612.01797v1#page=23). The optimal linear coefficient is a separate question.

**Smoothing the lattice law.** Take a feasible $`r>s`$ and set $`\beta=r/(r+b)`$. The generating function

```math
 R(r(w-1))=\frac{\sum_{j=0}^s d_j w^j}{(1-\beta w)^s}=\sum_{k\ge0}a_k w^k
```

has nonnegative coefficients by the derivative signs at $`-r`$. Its radius of convergence exceeds one. Its value and first two derivatives at one are $`1,r,r^2`$, so the law $`\Pr(N=k)=a_k`$ has mean and variance $`r`$. For this interpretation see also [Ait-Haddou, §1](https://arxiv.org/abs/2611.06941). For $`k\ge1`$,

```math
 a_k=\beta^k p(k),\qquad p(x)=\sum_{j=0}^s d_j\beta^{-j}\binom{x-j+s-1}{s-1}.
```

Indeed the binomial polynomial vanishes for $`1\le k< j\le s`$.

Add $`s`$ independent variables, independent of $`N`$, each with density $`c\beta^y`$ on $`[-1,0]`$, where $`c`$ normalizes the density. Write $`X`$ for the resulting sum including $`N`$. Then $`\mathbb E X\ge r-s`$ and $`\mathrm{Var}(X)\le r+s/4`$. If $`M_s`$ is the $`s`$-fold convolution of the interval indicator, the density on $`x>0`$ is

```math
 c^s\beta^x\sum_{k\in\mathbb Z}p(k)M_s(x-k).
```

The atom at zero in the lattice law cannot contribute here. The sum agrees almost everywhere with a single polynomial of degree at most $`s-1`$. Indeed for $`0\le j< s`$, periodizing $`y^j M_s(y)`$ gives a constant almost everywhere. All its nonzero Fourier coefficients vanish because the Fourier transform of $`M_s`$ is the $`s`$-th power of that of the interval indicator, with zeros of order $`s`$ at every nonzero integer. Expand $`p(k)`$ at $`x`$ to conclude. By continuity the polynomial is nonnegative on the positive half-line.

**A zero spacing bound.** Let $`\alpha=0,1`$ and $`k\ge2`$. If a nontrivial real combination of the two Laguerre polynomials $`p=L_{k-1}^\alpha`$, $`q=L_k^\alpha`$ has positive zeros $`a< b`$, then

```math
 \log(b/a)\ge \frac{\pi}{k+\alpha/2+1/2}.
```

Set $`x=e^t`$, use primes for derivatives in $`t`$, and put

```math
 \nu=k+\alpha/2,\quad \gamma=\sqrt{k(k+\alpha)},\quad h=x/2-\nu,\quad
 (U,V)=e^{(\alpha t-x)/2}(\sqrt{k+\alpha}\,p,\sqrt k\,q).
```

The normalization $`L_j^\alpha(x)=\sum_{i=0}^j(-x)^i\binom{j+\alpha}{j-i}/i!`$ gives
$`p'=(x-k-\alpha)p+kq`$, $`q'=-(k+\alpha)p+kq`$ by coefficient comparison. Hence

```math
 U'=hU+\gamma V,\qquad V'=-\gamma U-hV .
```

Moreover $`UV'-VU'<0`$. Indeed the diagonal Christoffel–Darboux identity for $`x^\alpha e^{-x}`$ gives

```math
 p\,\partial_x q-q\,\partial_x p
 =-\frac{\|p\|^2}{k}\sum_{j=0}^{k-1}\frac{L_j^\alpha(x)^2}{\|L_j^\alpha\|^2}<0.
```

Rotate to $`F=U\cos\theta+V\sin\theta,\ G=-U\sin\theta+V\cos\theta`$ so $`F`$ vanishes at both endpoints in the logarithmic variable. Put $`\xi=\cos(2\theta)`$, $`\eta=\sin(2\theta)`$, $`A=\gamma-\eta h`$, $`B=\gamma+\eta h`$, $`D=\xi h`$. Then $`F'=DF+AG,\ G'=-BF-DG`$. At either endpoint $`-AG^2=FG'-GF'<0`$. As $`A`$ is affine in $`x`$, it stays positive throughout.

Eliminating $`G`$ and setting $`F=\sqrt A\,f`$ gives $`f''+Wf=0`$. With $`T=h'/A>0,\ y=\eta T`$ and $`h''=h'=x/2`$,

```math
\begin{aligned}
 W&=AB-D^2-D'+DA'/A+A''/(2A)-3(A'/A)^2/4\\
  &=\gamma^2-h^2-\gamma\xi T-y/2-3y^2/4\\
  &\le\gamma^2+\nu+1/4-(h-(1+y)/2)^2-y^2/2
  \le(\nu+1/2)^2 .
\end{aligned}
```

Here $`\gamma T=\nu+h(1+y)`$ and $`-\xi\le1`$. Integration by parts gives $`\int(f')^2=\int Wf^2`$. The Dirichlet Poincaré inequality on $`[\log a,\log b]`$ yields the claimed spacing.

**From spacing to variance.** Set $`\delta=\tanh(\pi/(s+4))`$. For any density proportional to $`e^{-x}P(x)`$ on the positive half-line, with $`P\ge0`$ there of degree at most $`s-1`$, we claim that the standard deviation is at least $`\delta`$ times the mean. Write $`P`$ as a sum of terms $`x^\alpha g(x)^2`$, where $`2\deg g+\alpha\le s-1`$. Indeed factor the nonnegative polynomial $`P(t^2)=|H(t)|^2`$ using conjugate pairs and the even multiplicities of real roots. Split $`H`$ into even and odd parts, average at $`\pm t`$, and take real and imaginary parts.

For each $`\mu>0`$, minimize $`\|(x-\mu)g\|^2/\|g\|^2`$ for the weight $`x^\alpha e^{-x}`$ over nonzero real polynomials of degree at most $`m`$, where $`2m+\alpha\le s-1`$. Compactness gives a positive minimum $`\sigma^2`$. At a minimizer, $`((x-\mu)^2-\sigma^2)g`$ is orthogonal to all such polynomials by first variation. Its degree is at most $`m+2`$, hence it is a nonzero combination of $`L_{m+1}^\alpha,L_{m+2}^\alpha`$. If $`\sigma<\mu`$, the two zeros $`\mu\pm\sigma`$ give

```math
 2\mathop{\mathrm{arctanh}}\nolimits(\sigma/\mu)\ge
 \frac{2\pi}{2m+\alpha+5}\ge\frac{2\pi}{s+4}.
```

Thus $`\sigma\ge\delta\mu`$ in either case. Sum the inequalities over the square terms and take $`\mu`$ to be the mean.

Rescaling allows $`e^{-\lambda x}`$ for every $`\lambda>0`$. Apply this to $`X`$ conditioned on being positive, using $`\lambda=-\log\beta`$. Since its unconditional mean is positive,

```math
 \mathbb E X^2\ge(1+\delta^2)\frac{(\mathbb E[X\mathbf1_{\{X>0\}}])^2}{\Pr(X>0)}
 \ge(1+\delta^2)(\mathbb E X)^2.
```

Therefore $`r-9s/4\le(r-s)^2/(r+s/4)\le\delta^{-2}`$. The case $`r\le s`$ is immediate. Finally $`\coth^2 u\le1+1/u^2`$ and $`\pi^2>9`$ give the stated constant.
