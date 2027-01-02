# MD-19 — The second-moment exponent for Gaussian matrix discrepancy

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`A_i`$ be independent order-$`d`$ GOE matrices with off-diagonal variance $`1/d`$, $`N=\lfloor\tau d^2\rfloor`$, and $`Z_\kappa`$ the number of sign vectors satisfying $`\|\sum_i\sigma_i A_i\|_2\le\kappa\sqrt N`$. For $`\tau>0`$ and $`0<\kappa<2`$, compute $`\lim_{d\to\infty}d^{-2}\log\mathbb E Z_\kappa^2`$ in a form allowing one to decide when it equals twice the first-moment exponent.

**Source.** Maillard (2024), Open Question 1.1 and equation (34). [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

## Proposed solution

The equality region is a closed half-line in $`\tau`$. We give a variational formula with uniform error bounds for its evaluation. Only the second-moment threshold is considered here.

Use natural logarithms and put

```math
\begin{aligned}
 I&=-\kappa^4/128+\kappa^2/8-\tfrac12\log(\kappa/2)-3/8,\\
 A&=\tau\log2-I,\\
 D(q)&=\tfrac12[(1+q)\log(1+q)+(1-q)\log(1-q)].
\end{aligned}
```

Use $`0\log0=0`$. For the function $`J`$ computed below the answer is

```math
2A+\max_{0\le q\le1}\{J(q)+2I-\tau D(q)\}.
```

It equals $`2A`$ precisely when

```math
\tau\ge\max_{0\le q\le1}\mathcal R(q),\qquad
 \mathcal R(q)=\frac{J(q)+2I}{D(q)}\ (q>0),\qquad
 \mathcal R(0)=\tfrac12(1-\kappa^2/4)^4 .
```

**Overlap.** Write $`q=\cos\theta`$ and use the following maps on pairs of real symmetric matrices, with Euclidean norm given by the sum of squared Frobenius norms under a square root.

```math
R=\begin{pmatrix}1&0\\q&\sin\theta\end{pmatrix},\qquad
 K=\{(X,Y):\max(\|X\|,\|Y\|)\le\kappa\},\qquad B=I-\Pi_K .
```

Here $`\Pi_K`$ clips eigenvalues to $`[-\kappa,\kappa]`$. For an independent GOE pair $`Z`$, let $`J_d(q)=d^{-2}\log\Pr(RZ\in K)`$. A pair of sign vectors differing in $`j`$ places gives exactly this probability at $`q=|1-2j/N|`$ by sign symmetry. Its multiplicity is $`2^N\binom Nj`$. Uniform entropy bounds for the binomial coefficient and a maximum over this grid give the displayed exponent once $`J_d\to J`$ uniformly with continuous limit. By Maillard, Proposition 2.1, the first exponent is $`A`$, with $`J(0)=-2I,\ J(1)=-I`$.

**Removing the hard constraint.** For $`T>0`$ write

```math
F_{d,T}=d^{-2}\log\mathbb E\exp(-dT|B(RZ)|^2/4),\qquad
 b=1+10/(\kappa\sqrt T).
```

Then $`0\le F_{d,T}-J_d\le2\log b+d^{-2}\log2`$. Indeed an independent GOE pair $`G`$ has both operator norms at most ten with probability at least one half, by testing quadratic forms at level five on a $`1/4`$-net of size $`9^d`$ and using variance $`2/d`$. For fixed $`x`$, translate that event by $`-\sqrt T B(x)`$. Pairing opposite points in the Gaussian density bounds its translated mass below by $`\tfrac12 e^{-dT|B(x)|^2/4}`$, and on the translated event $`x+G/\sqrt T\in bK`$. Anderson's inequality therefore gives

```math
\tfrac12 e^{d^2F_{d,T}}\le\Pr(RZ+G/\sqrt T\in bK)
 \le\Pr(RZ\in bK)\le b^{d(d+1)}\Pr(RZ\in K).
```

The last step scales the independent inputs and works even at $`q=1`$.

**Finite evaluation of the soft constraint.** Use drift $`b_t(z)=z+tR^\top B(Rz)`$, $`0\le t\le T`$, and $`L=1+2T`$. This drift is strongly monotone with constant one and Lipschitz with constant $`L`$, by properties of metric projection. Denote by $`\mu_t`$ the probability density proportional to $`\exp(-d(|z|^2+t|B(Rz)|^2)/4)`$. Differentiation gives

```math
F_{d,T}=-\frac1{4d}\int_0^T\mathbb E_{\mu_t}|B(Rz)|^2\,dt .
```

Integration by parts gives $`\mathbb E_{\mu_t}|z|^2\le\mathbb E_{\mu_t}\langle z,b_t(z)\rangle=2(d+1)`$. Differentiating $`F_{d,T}`$ in $`\theta`$ and using $`\|R'\|\le1`$ bounds its absolute derivative by $`2\sqrt2 T`$.

For $`0<\eta\le L^{-2}`$, start at zero and iterate

```math
z_{j+1}=z_j-\eta b_t(z_j)+\sqrt{2\eta}\,G_j,
```

where $`G_j`$ are independent GOE pairs. Its distance at step $`m`$ from $`\mu_t`$ in root mean square divided by $`\sqrt d`$, under a coupling, is at most

```math
e=2e^{-m\eta/2}+8L\sqrt\eta .
```

Indeed couple to the stationary Langevin diffusion with drift $`-b_t`$ and Brownian coefficient $`2/\sqrt d`$, using its increments. The stated density is invariant by the gradient formula for the drift, with globally Lipschitz coefficients. Over time $`h\le\eta`$ the normalized increment is bounded by $`2Lh+\sqrt{8h}\le5\sqrt h`$ by the moment bound. Freezing the drift costs at most $`4L\eta^{3/2}`$ per step. The discrete map contracts by at most $`\sqrt{1-2\eta+L^2\eta^2}\le1-\eta/2`$. Summing proves the estimate. The error in the normalized squared observable is at most $`2(4+e)e`$ by Cauchy–Schwarz.

Now use the same finite iteration with all the noise matrices replaced by free standard semicircular elements. Let $`\varphi_2`$ denote the sum of the two normalized limiting traces, squaring componentwise. Set

```math
\mathcal J_{T,\eta,m}(q)=-\tfrac14\int_0^T\varphi_2\big(B(Rz_m)^2\big)\,dt .
```

For fixed parameters this is the limit of the corresponding finite-step integrals. For polynomials the Gaussian Wick expansion leaves exactly noncrossing pairings of equal noise labels in the normalized trace, since the surviving closed walks traverse each tree edge once in each direction. To pass to clipping, first bound all the finitely many noise norms by ten. On this event the operator norms at successive steps are bounded recursively by

```math
B_0=0,\qquad B_{j+1}=(1+\eta)B_j+2\eta T(2B_j+1)+10\sqrt{2\eta}.
```

The same holds for polynomial approximations to the scalar residual with uniform error $`\delta\le1`$ on $`[-2B_m-1,2B_m+1]`$. The complementary event gives vanishing contributions for any fixed polynomial and the actual iterates by the Gaussian net tail. Normalized trace mean-square errors in norm obey $`E_{j+1}\le(1+\eta L)E_j+2\eta T\delta,\ E_0=0`$. Indeed scalar 1-Lipschitz functions are 1-Lipschitz in tracial two-norm by the joint spectral measure of left and right multiplication. The final residual error is at most $`\sqrt2(E_m+\delta)`$, multiplied by at most $`2\sqrt2(2B_m+1)`$ for squared norms.

Thus the soft integrals have a limit by taking $`\eta`$ small and then $`m`$ large. Convergence is uniform by the angular derivative bound. The hard-constraint estimate now yields uniform convergence of $`J_d`$ as $`T`$ increases, with

```math
\sup_q|J(q)-\mathcal J_{T,\eta,m}(q)|
 \le 2\log b+T(4+e)e/2 .
```

This is a finite approximation prescription. Bernstein polynomials of degree $`k`$ on the stated interval have error at most $`(2B_m+1)/\sqrt k`$. After substitution, integrate powers of $`t`$ and count noncrossing pairings. No computational efficiency is asserted.

**The removable endpoint.** We give details since uniform error on $`J`$ alone does not control a quotient by $`D`$ near zero. Use $`\mathop{\mathrm{tr}}\nolimits=\mathop{\mathrm{Tr}}\nolimits/d`$, and let brackets denote expectation of the correlated pair conditioned on $`K`$. Put

```math
S=\mathop{\mathrm{tr}}\nolimits(X^2+Y^2),\qquad U=\mathop{\mathrm{tr}}\nolimits(XY),\qquad C=d^{-1}\|[X,Y]\|_F^2 .
```

For $`0\le q\le1/2`$, differentiation of the Gaussian density gives

```math
J'_d=\frac{d+1}{2d}\frac{q}{1-q^2}
 +\frac{(1+q^2)\langle U\rangle-q\langle S\rangle}{2(1-q^2)^2}.
```

Rotating $`Y`$ within $`K`$ gives

```math
\langle U\rangle=\langle\mathop{\mathrm{tr}}\nolimits X\,\mathop{\mathrm{tr}}\nolimits Y\rangle+
 \frac{q}{2(1-q^2)}\langle C\rangle .
```

Indeed in a basis diagonalizing $`X`$, the first and second plane-rotation derivatives of $`\mathop{\mathrm{Tr}}\nolimits(XY)`$ are $`2(x_i-x_j)Y_{ij}`$ and $`2(x_i-x_j)(Y_{jj}-Y_{ii})`$. Sum the integrals of the derivatives of the first derivative times the density over $`i< j`$.

The conditional Brascamp–Lieb variance bound is $`3\langle|\nabla f|^2\rangle/d`$, by the Hessian lower bound and convexity of $`K`$, or by smooth convex approximation of the constraint. Thus the trace product term is at most $`3/d^2`$ in magnitude by joint sign symmetry. The gradients of $`S,U,C`$ have norms at most $`6,3,100`$ respectively divided by $`\sqrt d`$, using $`\|X\|,\|Y\|\le2`$. The gradient of the log-density score in $`q`$ is at most $`8d^{3/2}`$. Differentiating expectations as covariances and using the variance bound shows that $`\langle S\rangle,\langle C\rangle`$ change by at most $`2400q`$ from zero overlap.

Write $`m_d=\langle\mathop{\mathrm{tr}}\nolimits X^2\rangle_0`$. At zero overlap the two expectations are $`2m_d`$ and $`2m_d^2+O(1/d)`$. For the latter use independence and invariance for $`\mathop{\mathrm{tr}}\nolimits X^2Y^2`$. In the eigenbasis of $`X`$ the second moments of $`Y_{ij}`$ are constant separately on and off the diagonal and at most $`3/d`$. Since $`\langle(\mathop{\mathrm{Tr}}\nolimits X)^2\rangle\le3`$, this gives $`\langle\mathop{\mathrm{tr}}\nolimits XYXY\rangle_0=O(1/d)`$. Maillard, Theorem 2.2, gives $`m_d\to\kappa^2/2-\kappa^4/16`$ by integrating the second moment of the confined law.

Substitution, using $`(1-q^2)^{-1}\le4/3`$, bounds the difference of $`J'_d`$ from $`q(1-m_d)^2/2`$ by $`10^5 q^2+O(1/d)`$. Integrating and passing to the limit gives

```math
\left|J(q)-J(0)-q^2(1-\kappa^2/4)^4/4\right|\le10^5q^3.
```

Since $`D(q)=q^2/2+O(q^4)`$, the quotient extends as claimed. This bound handles a short initial interval. On its complement the denominator is bounded away from zero and the uniform approximations above give the maximum to arbitrary accuracy. The criterion includes equality, without requiring a finite test for equality of arbitrary computable real numbers.
