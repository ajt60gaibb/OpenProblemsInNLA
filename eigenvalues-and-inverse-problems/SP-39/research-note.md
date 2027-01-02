# SP-39 — The rate for rectangular Fourier blocks

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`0<\beta<\alpha<1`$, take a contiguous $`\lfloor\alpha N\rfloor\times\lfloor\beta N\rfloor`$ block $`F_N`$ of the order-$`N`$ discrete Fourier matrix. Prove existence and find the value of $`\lim N^{-1}\log\kappa_2(F_N)`$ as a function of the two aspect fractions.

**Source.** Barnett (2020), §5.3. [*How exponentially ill-conditioned are contiguous submatrices of the Fourier matrix?*](https://arxiv.org/abs/2004.09643).

## Proposed solution

With natural logarithms the answer is

```math
\int_0^\beta \mathop{\mathrm{arctanh}}\nolimits 
\left(\frac{\cos(\pi\alpha/2)}{\cos(\pi s/2)}\right)\,ds.
```

The density constraint on interpolation nodes is essential. The associated equilibrium problem also occurs in [Geronimo and Liechty, Proposition 2.1](https://arxiv.org/abs/1901.03453). We derive the needed potential directly.

**Interpolation.** Put $`p=\lfloor\alpha N\rfloor`$, $`q=\lfloor\beta N\rfloor`$. Up to phases, conjugation and scaling the block evaluates polynomials of degree below $`q`$ at points $`X_N`$ with angles $`2\pi(j-(p-1)/2)/N`$ for $`0\le j< p`$. Put

```math
K_N=\sup_{P\ne0}\frac{\|P\|_{\infty,\mathbb T}}{\|P\|_{\infty,X_N}}.
```

Its logarithm differs from $`\log\kappa_2`$ by $`O(\log N)`$, since the circle norm is between one and $`\sqrt q`$ times the coefficient norm by Parseval and Cauchy–Schwarz, the sample norms differ by at most $`\sqrt p`$, and the largest singular value of evaluation lies between $`\sqrt p`$ and $`\sqrt{pq}`$. Choose $`Z_N\subset X_N`$ of size $`q`$ maximizing the product of pairwise distances. The Lagrange polynomial $`\ell_w(z)=\prod_{v\in Z_N\setminus\{w\}}(z-v)/(w-v)`$ has sample supremum one by replacing $`w`$ in the maximizing set. Interpolation gives

```math
\max_w\|\ell_w\|_{\infty,\mathbb T}\le K_N\le q\max_w\|\ell_w\|_{\infty,\mathbb T}.
```

**Continuum limit.** On $`|\theta|\le a=\pi\alpha`$ write $`d\sigma=d\theta/(2\pi)`$. The measures $`\mu_N=N^{-1}\sum_{v\in Z_N}\delta_v`$ converge to the maximizer of

```math
\mathcal E(\mu)=\iint\log|z-v|\,d\mu(z)d\mu(v),\qquad
0\le\mu\le\sigma,\quad \mu(\mathbb T)=\beta.
```

Indeed every limit satisfies the constraints. Conversely, to approximate any feasible measure, take cells of length $`2\pi/N`$ centered at the grid points. Select a point whenever the floor of $`N`$ times cumulative mass within successive cells increases. Increments are at most one. The missed end mass is below $`1/N`$, so adding at most one unused point suffices. The cumulative discrepancy is $`O(1/N)`$.

At a chosen point the other grid points in increasing distance are at least $`cj/N`$ away for index $`j\ge1`$. Consequently the sum of absolute logarithms within distance $`\eta<1/2`$, divided by $`N`$, is $`O(\eta(1+|\log\eta|))`$ uniformly. The same estimate holds for bounded limiting densities. Truncating the log kernel from below at $`\log\eta`$ therefore proves convergence of the off-diagonal energies along any weakly convergent subsequence, and passes maximality to the limit. For bounded real signed densities $`\xi`$ of mass zero the Fourier expansion gives

```math
\mathcal E(\xi)=-\sum_{j\ge1}\frac{|\int z^j\,d\xi|^2}{j}\le0
```

by radial regularization of the logarithm and passage in $`L^1`$. Equality forces $`\xi=0`$, proving uniqueness by strict concavity.

**An integral of arc measures.** For $`0< b<\pi`$ put $`B=\sin(b/2)`$ and take on $`|\theta|< b`$

```math
d\omega_b=\frac{\cos(\theta/2)\,d\theta}{2\pi\sqrt{B^2-\sin^2(\theta/2)}}.
```

In $`y=\sin(\theta/2)`$ this is the arcsine probability on $`[-B,B]`$. With $`U_\nu(z)=\int\log|z-v|\,d\nu(v)`$ and $`x=\sin(t/2)`$ we get

```math
U_{\omega_b}(e^{it})=\log B+
\begin{cases}0&|x|\le B,\\ \mathop{\mathrm{arcosh}}\nolimits (|x|/B)&|x|>B.\end{cases}
```

Pairing $`\theta,-\theta`$ gives distance product $`4|x^2-y^2|`$, so the integral is the arcsine average of $`\log(2|x-y|)`$. Substitute $`y=B\cos u`$ and apply the circle log mean to the two roots of $`z^2-2(x/B)z+1`$.

Let $`A=\cos(a/2)`$, define $`\cos(b(s)/2)=A/\cos(\pi s/2)`$, and put $`\mu=\int_0^\beta\omega_{b(s)}\,ds`$. For $`|\theta|< a`$ put $`D=\sqrt{1-A^2/\cos^2(\theta/2)}`$. Substituting $`u=\sin(\pi s/2)`$ yields

```math
\frac{d\mu}{d\sigma}=\frac2\pi
\int_0^{\min(D,\sin(\pi\beta/2))}\frac{du}{\sqrt{D^2-u^2}}.
```

The ratio is positive and at most one, equaling one on the outer parts $`|\theta|\ge b(\beta)`$. The potential attains its minimum $`L=\int_0^\beta\log\sin(b(s)/2)\,ds`$ on the central arc. Thus for any feasible $`\nu`$ we have $`\int(U_\mu-L)\,d(\nu-\mu)\le0`$, since any excess potential lies where the constraint is saturated. Adding the nonpositive quadratic term $`\mathcal E(\nu-\mu)`$ proves maximality.

**Extracting the rate.** The same truncation estimate gives

```math
N^{-1}\sum_{v\in Z_N\setminus\{w\}}\log|w-v|=U_\mu(w)+o(1)
```

uniformly in $`w\in Z_N`$, since the truncated kernel is uniformly continuous on the product circle. The smallest denominator exponent tends to $`L`$ by positive mass on the central arc. For the numerator the truncated kernel gives a uniform upper bound with limiting exponent at most $`\max U_\mu=U_\mu(-1)`$, since one omitted truncated term costs $`O_\eta(1/N)`$. Evaluation at $`-1`$, separated from the arc, attains that exponent uniformly in $`w`$. Hence the limit is $`U_\mu(-1)-L`$. The potential formula and $`\mathop{\mathrm{arcosh}}\nolimits (1/\sin(b/2))=\mathop{\mathrm{arctanh}}\nolimits (\cos(b/2))`$ give the integral above.
