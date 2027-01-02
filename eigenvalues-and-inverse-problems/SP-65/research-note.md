# SP-65 — Linear interpolation changes the iterated limit

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Let $`V_m`$ interpolate $`V(x)=i(x+x^2)`$ linearly on the uniform mesh of $`m`$ subintervals of $`[0,1]`$. Let $`\mu_N(W)`$ be the normalized eigenvalue measure of the Dirichlet tridiagonal with diagonal $`W(j/N)`$ for $`0\le j< N`$ and both off-diagonals one. Does

```math
\lim_{m\to\infty}\lim_{N\to\infty}\mu_N(V_m)=\lim_{N\to\infty}\mu_N(V)
```

hold, with all limits existing weakly?

**Source.** Shapiro (2026), §11, explicit quadratic test case. [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

## Proposed solution

Put $`q(x)=x+x^2`$ and let $`q_m`$ be its interpolant. All limits exist, but

```math
\lim_{m\to\infty}\lim_{N\to\infty}\mu_N(iq_m)
=M:=\mathrm{Law}(2\cos T+iq(X))\ne\lim_{N\to\infty}\mu_N(iq),
```

with $`T,X`$ independent uniforms on $`[0,\pi]`$ and $`[0,1]`$. We use Shapiro's Main Theorem only for the smooth potential.

**Exact solutions on a segment.** Write $`h=1/N`$, $`E=\tau+iy`$, excluding $`\tau=0`$ and heights $`y`$ equal to knot values. The monic characteristic polynomial is $`u_N`$ from

```math
u_{j+1}=(E-iq_m(jh))u_j-u_{j-1},\qquad (u_0,u_{-1})=(1,0).
```

On a segment $`[l,r]`$ use the affine extension $`q_m(x)=b+dx`$, $`d>0`$. Advance the state $`(u_j,u_{j-1})^T`$ from $`L=\lceil Nl\rceil`$ to $`R=\lceil Nr\rceil`$. Put $`\nu=N(b+iE)/d`$, $`t_j=\nu+j`$, $`z=2/d`$. Three solutions are

```math
U_j=(-i)^j K_{t_j}(Nz),\qquad B_j^\pm=i^j I_{\pm t_j}(Nz),\qquad
B_j^-=B_j^++cU_j,\quad c=(2/\pi)\sin(\pi\nu).
```

These follow from the order recurrences and connection identities for modified Bessel functions, including $`K_{-t}=K_t`$ ([DLMF §10.27](https://dlmf.nist.gov/10.27), [§10.29](https://dlmf.nist.gov/10.29)).

**Endpoint asymptotics.** For $`\Re w>0`$ define

```math
P=\sqrt{z^2+w^2},\quad \eta=\log((w+P)/z),\quad S=P-w\eta
```

using the square root with positive real part and principal logarithm. Then $`\Re\eta>0`$ by $`\sinh\eta=w/z`$ and $`|\Im\eta|<\pi/2`$. Also $`S_w=-\eta`$, $`S_{ww}=-1/P`$. Uniformly on compact subsets of this half-plane,

```math
\begin{aligned}
I_{Nw}(Nz)&=(2\pi N)^{-1/2}P^{-1/2}e^{NS}(1+O(h)),\\
K_{Nw}(Nz)&=(\pi/(2N))^{1/2}P^{-1/2}e^{-NS}(1+O(h)).
\end{aligned}
```

The relative errors have $`w`$ derivatives $`O(h)`$ as well.

To justify the complex orders, vary $`z=e^a`$ on the positive axis. The equation is $`F''(a)=N^2P^2 F`$ and $`\partial_a S=P`$, so $`\Re S`$ is strictly increasing. Put $`A=P^{-1/2}`$ and $`F=AG(S)`$. Then $`G_{SS}=(N^2+D)G`$, $`D=-A''/(AP^2)`$. The integral of $`|D||P|`$ over real $`a`$ is uniformly bounded, since $`A''/A=O(e^{2a})`$ at the negative end and $`O(1)`$ at the positive end where $`|P|\sim e^a`$. For $`\rho=1`$ start at $`a_*=-\infty`$, for $`\rho=-1`$ at $`a_*=+\infty`$. The decaying solution normalized by $`H=e^{-\rho NS}G\to1`$ there solves

```math
H(a)=1+\int_{a_*}^a
\frac{1-e^{-2\rho N(S(a)-S(v))}}{2\rho N}D(v)H(v)P(v)\,dv.
```

The fraction is bounded by $`1/N`$, so iteration gives $`H=1+O(h)`$. At the negative end $`S=w+w\log(z/(2w))+o(1)`$ and $`I_{Nw}(Nz)\sim(Nz/2)^{Nw}/\Gamma(1+Nw)`$. At the positive end $`S=z+o(1)`$ and $`K_{Nw}(Nz)\sim\sqrt{\pi/(2Nz)}e^{-Nz}`$. These fixed-order endpoint formulas ([DLMF §10.30](https://dlmf.nist.gov/10.30), [§10.40](https://dlmf.nist.gov/10.40)) identify the decaying solutions and yield the stated normalizations by Stirling's formula. Holomorphy and Cauchy estimates on slightly larger compact sets give the derivative bounds.

**Junctions.** Near either endpoint put $`s=q_m(jh)+iE`$, $`Q=\sqrt{4+s^2}`$ with $`\Re Q>0`$, $`\epsilon=\mathrm{sgn}\Re s`$, $`w=\epsilon s/d`$. Normalize the state of each solution by its current value, using $`U`$ for $`\rho=-1`$ and $`B^\epsilon`$ for $`\rho=1`$. The preceding-to-current ratio is

```math
a_{\rho,d}=a_\rho(s)\left[1+hd\left(\frac{s}{2Q^2}-\frac{\rho}{2Q}\right)+O(h^2)\right],
\qquad a_\rho(s)=-\frac i2(s+\rho Q).
```

Indeed the preceding order variable is $`w-\epsilon h`$, and the derivative bound makes the relative error quotient $`1+O(h^2)`$. The leading ratio is $`(i\rho)^{-1}e^{\rho\epsilon\eta}`$ and $`a_\rho'/a_\rho=\rho/Q`$.

At a junction $`x_*`$ let $`\delta=\lceil Nx_*\rceil-Nx_*`$, $`s_*=q_m(x_*)+iE`$, $`Q_*=\sqrt{4+s_*^2}`$. On each side $`s=s_*+d\delta h`$, so

```math
a_{\rho,d_L}-a_{\rho,d_R}
=h(d_L-d_R)a_\rho(s_*)\frac{\rho}{Q_*}
\left(\delta-\frac12+\frac{\rho s_*}{2Q_*}\right)+O(h^2).
```

The two slopes differ, and $`(s_*/Q_*)^2=1-4/(4+s_*^2)`$ is nonreal since both parts of $`s_*`$ are nonzero. Hence this difference has modulus comparable to $`h`$ uniformly in rounding. The normalized columns $`(1,a_{\rho,d})^T`$ in order $`U,B`$ form uniformly invertible endpoint matrices. The change of coordinates at a junction thus has diagonal entries $`1+O(h)`$ and both other entries of modulus comparable to $`h`$.

**Dominant entries.** Write each segment transfer as $`F_R M_{lr} F_L^{-1}`$ with the indicated endpoint frames. If $`y`$ does not cross the two endpoint values, $`M_{lr}`$ is diagonal with entries $`U_R/U_L,B_R^\epsilon/B_L^\epsilon`$. The larger exponential rate is uniquely

```math
\ell_{lr}=\int_l^r g(E,q_m(x))\,dx,\qquad
g(E,u)=\log\max\{|\lambda|:\lambda+\lambda^{-1}=E-iu\}.
```

Indeed along the segment $`dS/dx=-\epsilon\eta`$ with $`\Re\eta>0`$, and $`a_\rho`$ are the reciprocal roots with moduli $`e^{\rho\epsilon\Re\eta}`$.

There is at most one crossing segment $`q_m(l)< y< q_m(r)`$. On it the connection formula gives

```math
M_{lr}=\begin{pmatrix}U_R/U_L&cU_R/B_L^-\\0&B_R^+/B_L^-\end{pmatrix}.
```

Put $`s_L=\Re S(-(q_m(l)+iE)/d,z)`$ and $`s_R=\Re S((q_m(r)+iE)/d,z)`$. The three rates are

```math
s_L-s_R,\quad s_R-s_L,\quad \pi|\tau|/d-s_L-s_R.
```

The last uses $`\log|c|=N\pi|\tau|/d+O(1)`$. For fixed $`\tau\ne0`$, $`s_L`$ strictly decreases and $`s_R`$ strictly increases with $`y`$, by the derivative of $`S`$. Pairwise differences are strictly monotone, so the maximum $`\ell_{lr}`$ is unique outside a planar null set.

Every nonzero entry has modulus $`\exp(N\,\mathrm{rate}+O(1))`$, including the rounded endpoints. In the product choose the maximal entry in every segment. The connecting factors are bounded below in modulus by a constant times $`h`$ at every junction. Both final coefficients are one, and both initial coordinates in the first frame have nonzero limits because the two limiting ratios are distinct and nonzero. Thus this unique leading term has modulus at least

```math
C_{m,E} h^{m-1}\exp\left(N\sum_{[l,r]}\ell_{lr}\right).
```

Every other term has strictly smaller exponential rate. For fixed $`m`$ there are finitely many terms. Hence $`N^{-1}\log|u_N|\to F_m(E)=\sum\ell_{lr}`$ almost everywhere.

**Passing to the measures.** All eigenvalues lie in $`|\xi|\le4`$. Weak convergence on this disk implies local $`L^1`$ convergence of logarithmic potentials by truncating the kernel below at $`-K`$, with discarded plane integral $`O(e^{-2K})`$ uniformly in the center. Every weakly convergent subsequence therefore has a further subsequence with almost everywhere potential convergence. Since $`\Delta L_\nu=2\pi\nu`$, the almost everywhere limit $`F_m`$ determines a unique measure, proving existence of each inner limit.

Even on a crossing segment $`0\le\ell_{lr}\le(r-l)\log(|E|+4)`$ by the norm of the transfer, whose steps have determinant one and norm at most $`|E|+4`$, and bounded endpoint frames. Thus outside a countable union of null sets

```math
F_m(E)=\int_0^1g(E,q_m(x))\,dx+O_E(1/m)\longrightarrow\int_0^1g(E,q(x))\,dx.
```

The integrand is continuous by continuity of roots as a set. Jensen's formula gives $`g(E,u)=\pi^{-1}\int_0^\pi\log|E-iu-2\cos t|\,dt`$, so the limit is $`L_M`$. The same compactness and uniqueness argument proves convergence to $`M`$.

Finally $`V(z)=i(z+z^2)`$ satisfies Shapiro's (H1) and (H2) on $`\Re z>-1/2`$, since $`\Im V'=1+2\Re z>0`$ and the inverse $`(-1+\sqrt{1-4iw})/2`$ sends $`[-4,4]+i[0,2]`$ into that domain with compact image. The required vertical rectangle over $`[0,1]`$ is contained there. The Main Theorem (3.6) gives the smooth weak limit. On $`(-2,2)+i(0,2)`$ its potential is strictly below $`L_M`$ by (3.5)–(3.6). Both real segment costs are positive away from their endpoints, and the horizontal costs integrate over positive lengths with nonzero imaginary part of the inverse derivative. The two measures therefore differ.
