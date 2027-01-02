# SP-18 — Inverse powers and the transition at condition number four

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For integer $`q\ge2`$ and real SPD $`A`$ with $`\kappa_2(A)\le K`$, determine the sharp dependence on $`q,K`$ of the worst ratio of the $`k`$-step Lanczos error for $`A^{-q}b`$ to the best Euclidean error from $`\mathcal K_{k-q+1}(A,b)`$, over all $`k\ge q`$ and nonzero denominators.

**Source.** Amsel et al. (2023), Theorem 4, §§4.1 and 5. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

## Proposed solution

Let $`R(q,K)`$ be the supremum in the question, in exact arithmetic. There are no admissible nonzero denominators at $`K=1`$. For $`K>1`$ the following comparisons have absolute constants.

```math
R(q,K)\asymp
\begin{cases}
\dfrac{(K-1+1/q)\rho^{q-1}}{1+\sqrt q\,(4-K)^{3/4}}, & 1< K\le4,\\[6pt]
1+\sqrt{K/q}, & K\ge4,
\end{cases}
\qquad
\begin{aligned}
r&=\frac{\sqrt K-1}{\sqrt K+1},\\
s&=\frac{2r}{1-3r^2+\sqrt{(1-r^2)(1-9r^2)}},\\
\rho&=\frac{(r+s)^2}{s(1+rs)^2}.
\end{aligned}
```

The definitions of $`s,\rho`$ apply only in the first range. In particular $`\rho<1`$ below four and $`\rho=1`$ at four. We use the comparison space of dimension $`k-q+1`$ from [Amsel et al., Theorem 4 and §§4.1, 5](https://arxiv.org/pdf/2303.03358#page=4). In this repeated-pole case the product estimate $`qK^q`$ can be replaced by $`1+\mathrm e\sqrt{K/q}`$ throughout the range.

**A general upper bound.** Rescale to spectrum in $`[1,K]`$ and unit starting vector. In a full Lanczos basis on the cyclic subspace with alternating signs, $`A`$ is tridiagonal with off-diagonals $`-\beta_i<0`$ and start $`e_1`$. We may assume the cyclic dimension exceeds $`k`$ since otherwise the error vanishes. Write $`T_j`$ for the leading block of order $`j`$, $`T=T_k`$, and $`\iota_j`$ for zero extension. Put $`\ell=q-1`$, $`m=k-\ell`$ and

```math
u(z)=(A-zI)^{-1}e_1,\qquad
d(z)=u(z)-\iota_k(T-zI)^{-1}e_1,\qquad
v^{[h]}=[z^h]v(z).
```

The ratio is $`\|d^{[\ell]}\|/\|u_{>m}^{[\ell]}\|`$ since the first $`m`$ coordinates span the comparison space. Resolvent coefficients are entrywise nonnegative for every principal block $`M`$ by $`M^{-1}=K^{-1}\sum_{h\ge0}(I-M/K)^h`$ and positivity of its powers. Cutting the system at $`k`$ gives

```math
d_{\le k}(z)=\beta_k u_{k+1}(z)(T-zI)^{-1}e_k,\qquad
u_{k+1}(z)=
\frac{\prod_{i=1}^k\beta_i}{\det(T-zI)}[(A-zI)^{-1}]_{k+1,k+1}.
```

The second equality follows by applying the full resolvent to the residual of the truncated solve and expanding a cofactor. Thus $`0\le d^{[h]}\le u^{[h]}`$ entrywise. For $`\nu=\lambda_{\min}(T)`$, the series $`(1-z/\nu)u_{k+1}(z)`$ still has nonnegative coefficients, so $`d_j^{[\ell-a]}\le\nu^a d_j^{[\ell]}`$ for $`j\le k`$, $`0\le a\le\ell`$.

Take $`\zeta=(1-1/q)\nu`$ and $`v=(T-\zeta I)^{-1}e_k`$. For $`m< j\le k`$ the first $`j-1`$ equations give $`d_{< j}=\beta_{j-1}(T_{j-1}-zI)^{-1}e_{j-1}d_j`$. Using $`\nu^a\le\mathrm e\,\zeta^a`$ for the indicated indices, then summing the full nonnegative series at $`\zeta`$, gives $`d_i^{[\ell]}\le\mathrm e(v_i/v_j)d_j^{[\ell]}`$ for $`i\le m`$, by the same equations for $`v`$. Multiply by $`v_j`$ and sum squares over $`i,j`$ to obtain

```math
\frac{\|d_{\le m}^{[\ell]}\|}{\|u_{>m}^{[\ell]}\|}
\le \mathrm e \frac{\|v_{\le m}\|}{\|v_{m+1:k}\|}.
```

Let $`P`$ be the Chebyshev polynomial of degree $`\ell`$ on $`[\nu,K]`$ normalized at $`\zeta`$ to equal one. Its maximum modulus there is $`1/\cosh(\ell\gamma)`$ with $`\cosh\gamma=1+2\nu/(q(K-\nu))`$. The vector $`v-P(T)v`$ is a polynomial of degree at most $`\ell-1`$ in $`T`$ applied to $`e_k`$, so its first $`m`$ coordinates vanish. Thus

```math
\frac{\|v_{\le m}\|}{\|v_{m+1:k}\|}
\le \frac1{\sinh(\ell\gamma)}
\le\frac{\sqrt{qK}}{2(q-1)}\le\sqrt{K/q}.
```

The remaining coordinates have error at most the denominator, proving the general upper bound.

**Large condition numbers.** For $`K\ge100q`$ take $`k=q`$ and a diagonal example on $`q+1`$ nodes. Write $`\sigma=1/q`$, $`B=K-1-\sigma`$, $`t_j=\cos(j\pi/(2q-1))`$ and $`y_j=1+\sigma+Bt_j^2`$ for $`0\le j< q`$. Let $`c_j`$ be the Lagrange coefficients for evaluation at one from these nodes, and set

```math
Z=\sum_j \frac{|c_j|}{\sqrt{B}t_j},\qquad
\mu_j=\frac{|c_j|}{Z\sqrt B t_j}.
```

For $`\deg p\le q-1`$, interpolation and Cauchy–Schwarz give $`\sum_j\mu_j(y_j-1-\sigma)|p(y_j)|^2\ge |p(1)|^2/Z^2`$. Moreover

```math
Z=\frac{\sinh((2q-1)\mathop{\mathrm{arsinh}}\nolimits\sqrt{\sigma/B})}{\sqrt{\sigma}} .
```

Indeed $`T_{2q-1}(t)/t`$ for the ordinary Chebyshev polynomial is a polynomial in $`t^2`$ taking values $`(-1)^j/t_j`$. The $`c_j`$ alternate in sign. Interpolate at $`t=\mathrm i\sqrt{\sigma/B}`$ and divide the modulus by $`\sqrt B`$.

Use mass $`1-\eta`$ at one and $`\eta\mu_j`$ at $`y_j`$, with $`\eta=\sigma Z^2/(1+\sigma Z^2)\le4q/B`$ by the hyperbolic formula. The start has entries equal to the square roots of the masses. The preceding quadratic inequality makes the smallest Ritz value at least $`1+\sigma`$. Thus the true vector has norm at least $`\sqrt{1-\eta}`$ whereas the output has norm at most $`(1+1/q)^{-q}\le4/9`$. The numerator is at least $`1/2`$ and the constant approximant one gives denominator at most $`\sqrt\eta`$. Hence $`R\gtrsim\sqrt{K/q}`$.

**A scalar lower bound.** Define

```math
W(x)=\sum_{j=1}^q K^{j-1}x^{-j},\qquad
\Delta=\min_{\deg p\le q-2}\max_{1\le x\le K}|1-p(x)/W(x)|.
```

By weighted Chebyshev alternation there are $`q`$ successive alternating extrema $`x_i`$ of a best error with polynomial $`p_*`$. Set $`a_i=\prod_{h\ne i}(x_i-x_h)^{-1}`$. With probability weights proportional to $`|a_i|/W(x_i)`$, the error $`W-p_*`$ is orthogonal to all polynomials of degree at most $`q-2`$ since $`\sum_i a_i p(x_i)=0`$ for these polynomials. Thus for $`D=\mathop{\mathrm{diag}}\nolimits(x_i)`$ and the unit vector $`w`$ of square roots of the weights,

```math
\mathop{\mathrm{dist}}\nolimits(W(D)w,\mathcal K_{q-1}(D,w))=\Delta\|W(D)w\|.
```

Take $`k=q`$ and start $`e_1`$ for the matrix with diagonal blocks $`K',D`$ and lower cross block $`-\beta w`$. First perturb $`K'=K`$ and the diagonal of $`D`$ slightly into the interval so that all sufficiently small $`\beta>0`$ preserve the spectral constraint. As $`\beta\downarrow0`$ the tail of $`A^{-q}e_1`$ divided by $`\beta`$ tends to

```math
[z^{q-1}]\,(K'-z)^{-1}(D-zI)^{-1}w
=(K')^{-q}\sum_{j=1}^q(K')^{j-1}D^{-j}w.
```

The denominator is the tail norm, and the Lanczos tail lies in $`\mathcal K_{q-1}(D,w)`$. Undoing the diagonal perturbations preserves continuity of this projection by distinctness and positive weights. Thus $`R\ge\Delta`$.


**Two interpolation bounds for $`1< K\le4`$.** For $`V(x)=\sum_{j=1}^q c_j x^{-j}`$ with $`0< c_{j+1}\le Kc_j`$ and $`c_1>0`$, we claim relative uniform error at most $`\Delta`$ in degree $`\ell-1`$ and at most $`\epsilon=\min(q\Delta^2,4(0.98)^\ell)`$ in degree $`2\ell-1`$.

For $`d`$ nodes $`\xi_i\in[1,K]`$ with multiplicity, put $`P(x)=\prod_i(1-x/\xi_i)`$ and $`1/P(x)=\sum_{a\ge0}h_a x^a`$ near zero. All $`h_a`$ are nonnegative. The degree $`\le d-1`$ interpolant $`p_j`$ of $`x^{-j}`$ satisfies

```math
1-x^j p_j(x)=P(x)\sum_{a=0}^{j-1}h_a x^a,
```

since the right side is $`1+O(x^j)`$ and vanishes at all nodes with multiplicity. The relative errors $`1-x^jp_j(x)`$ at fixed $`x`$ have a common sign and nondecreasing moduli $`R_j`$. Choose one zero of $`W-p_*`$ in each gap of the alternating extrema. This gives $`\ell`$ nodes and the interpolant of $`W`$ is $`p_*`$. The relative error modulus for $`W`$ is the average of $`R_j`$ with weights $`K^{j-1}x^{-j}`$. Reweighting by the nonincreasing sequence $`c_j/K^{j-1}`$ can only decrease that average. Also $`R_q\le q\Delta`$ since the last weight is largest. Doubling every node replaces $`P`$ by $`P^2`$ and the coefficients by their convolution. The new modulus is at most $`R_j^2`$ by positivity, giving the bound $`q\Delta^2`$ after averaging.

Alternatively use $`\lfloor q/2\rfloor`$ nodes at $`K`$ and the remaining $`b=2\ell-\lfloor q/2\rfloor`$ at the shifted Chebyshev roots of degree $`b`$. Put $`z_0=(9-K)/8`$, mapped to $`-5/4`$ on the standard interval. The Chebyshev modulus there is $`(2^b+2^{-b})/2`$. Thus

```math
R_j(x)\le\frac{|P(x)|}{P(z_0)}(x/z_0)^\ell
\le 4\left(\frac{x}{2^{3/2}z_0}\sqrt{\frac{K-x}{K-z_0}}\right)^\ell .
```

Here $`\lfloor q/2\rfloor\ge\ell/2`$ and $`b\ge3\ell/2-1/2`$. The base is maximized at $`x=\max(1,2K/3)`$. For $`K\le3/2`$ it is below $`0.36`$, and otherwise its square $`K^3/(54z_0^2(K-z_0))`$ increases up to a value below $`0.98^2`$ at four. This proves both bounds. Their geometric mean gives $`qK\epsilon\lesssim q^{3/2}(0.98)^{\ell/2}\Delta\lesssim\Delta`$.

**Reduction of the upper bound to $`\Delta`$.** In the tridiagonal coordinates let $`D=A_{>m,>m}`$ with leading block $`D_\ell`$, and set

```math
y=(D-zI)^{-1}e_1,\quad
\tilde y=\iota_\ell(D_\ell-zI)^{-1}e_1,\quad
\Gamma=\beta_m u_m,\quad b=\Gamma(y-\tilde y).
```

The tail equations give $`u_{>m}=\Gamma y`$. Replacing that tail by $`\Gamma\tilde y`$ gives right-hand side $`e_1+\beta_m b_1 e_m`$ in the leading system, so

```math
d=\binom{0}{b}+\beta_m b_1\,\iota_k(T-zI)^{-1}e_m .
```

Take $`c_j=\Gamma^{[q-j]}`$ in $`V`$. The inverse is positive with diagonal at least $`1/K`$, hence $`\Gamma^{[a+1]}\ge\Gamma^{[a]}/K`$ as required. We have $`u_{>m}^{[\ell]}=V(D)e_1`$ and $`b^{[\ell]}=V(D)e_1-\iota_\ell V(D_\ell)e_1`$. The subtracted vector lies entrywise between zero and the first vector by restricting the nonnegative inverse expansions to walks within the leading block. The polynomial version of this difference vanishes through degree $`\ell-1`$, and its first entry vanishes through degree $`2\ell-1`$ since a walk leaving and returning requires $`2\ell`$ steps. With $`L=\|V(D)e_1\|`$, the spectral theorem and the two interpolation bounds give

```math
\|b^{[\ell]}\|\le2\Delta L,\qquad 0\le b_1^{[\ell]}\le2\epsilon L .
```

To bound the second term in $`d`$, write $`S=(T-zI)^{-1}`$ and $`\delta=y_1-\tilde y_1`$. Cutting twice at the last edge of the truncated solve and using the leading equation at $`m`$ gives

```math
\delta=\beta_k^2[(D_\ell-zI)^{-1}]_{1\ell}^{\,2}[(D-zI)^{-1}]_{\ell+1,\ell+1},
\qquad
\Gamma=\frac{\beta_m S_{m1}}{1-\beta_m^2\delta S_{mm}} .
```

The denominator at zero is positive since $`\Gamma(0),S_{m1}(0)>0`$, so its reciprocal has nonnegative coefficients. Cofactor expansion gives

```math
S_{m1}=\frac{\big(\prod_{i< m}\beta_i\big)\det(D_\ell-zI)}{\det(T-zI)},
\qquad
[(D_\ell-zI)^{-1}]_{1\ell}=
\frac{\prod_{m< i< k}\beta_i}{\det(D_\ell-zI)} .
```

Hence $`b_1=\Gamma\delta`$ contains reciprocal determinants of $`T-zI`$ and $`D_\ell-zI`$ once each, with remaining factors having nonnegative coefficients. Removing $`(1-z/\nu)^{-1}`$ still leaves nonnegative coefficients. Thus $`b_1^{[\ell-a]}\le\nu^a b_1^{[\ell]}`$ and the second term contributes at most $`\beta_m\sum_{a=0}^{\ell}\nu^a\|T^{-a-1}\| b_1^{[\ell]}\le qK b_1^{[\ell]}`$. This proves $`R\asymp\Delta`$ for $`1< K\le4`$.


**Evaluation of the scalar error.** Assume $`1< K\le4`$ throughout this step. Write

```math
F(z)=\frac{r+z}{1+rz},\quad f_{m,i}=[z^i]F(z)^m,\quad
H_{m,j}=\sum_{0\le i< j}f_{m,i}.
```

Here the indices are independent of the earlier matrix sizes. For $`m,j\ge1`$ and $`m\ge2j-2`$, the coefficients through index $`j`$ are positive, nondecreasing and log-concave. Indeed, writing $`f_i=f_{m,i}`$ and $`f_{-1}=0`$, differentiation gives

```math
r(i+1)f_{i+1}=[m(1-r^2)-(1+r^2)i]f_i-r(i-1)f_{i-1}.
```

For $`i\le j-1`$ use $`m(1-r^2)\ge(1+r)^2i`$ and $`f_1/f_0=m(1-r^2)/r>1`$ to induct on monotonicity. Dividing by $`r(i+1)f_i`$ also shows the successive ratios decrease, since the first coefficient decreases and $`(i-1)f_{i-1}/((i+1)f_i)`$ is nondecreasing inductively from $`i=1`$. The identity $`(1+rz)F^{m+1}=(r+z)F^m`$ gives, with $`D_j=H_{m,j}-H_{m+1,j}`$,

```math
D_j+r D_{j-1}=(1-r) f_{m,j-1},\qquad
(1-r)^2 f_{m,j-1}\le D_j\le(1-r) f_{m,j-1}.
```

The inequalities follow by induction from $`D_0=0`$. Thus $`rH_{m,j}\le H_{m+1,j}\le H_{m,j}`$ and $`\sum_{a\ge m} f_{a,j-1}\le H_{m,j}/(1-r)^2`$.

For $`m\ge j`$ in this range we claim

```math
H_{m,j}/8\le E_{m,j}:=\min_{\deg p\le m-j}\max_{1\le x\le K}|1-x^jp(x)|
\le9H_{m,j}.
```

Put $`C=(\sqrt K+1)^2/4`$ and $`x(z)=C(1+rz)(1+r/z)`$, which traces $`[1,K]`$ on the unit circle. The polynomial $`G(z)=z^m(1-x(z)^jp(x(z)))`$ satisfies $`G(-F(w))\equiv(-F(w))^m\bmod w^j`$ since $`x(-r)=0`$. Multiplication by $`G(-F(w))`$ compressed to $`1,w,\ldots,w^{j-1}`$ in circle $`L^2`$ has norm at most the uniform error. Up to sign this is the lower triangular Toeplitz matrix with coefficients $`f_{m,0},\ldots,f_{m,j-1}`$. Let the last $`h`$ coefficients be those at least half the last value $`M`$. Log-concavity makes each step of $`h`$ indices backwards decrease the coefficient by at least a factor two, so $`H_{m,j}\le2hM`$. The lower left square of size $`\lceil h/2\rceil`$ has entries at least $`M/2`$, giving norm at least $`hM/4`$.

For the upper bound take $`H=H_{m,j}\le1/3`$ since otherwise zero suffices. Let $`J,T`$ denote Taylor truncation to degrees $`< j`$ and $`\le m`$ respectively. For a real coefficient vector $`y`$ put

```math
Q_y(z)=\sum_{i< j}y_i(-F(z))^i,\qquad
Ly=J[(TQ_y)(-F(w))].
```

Without $`T`$ this map is the identity since $`-F(-F(w))=w`$. For $`a>m`$ and $`1\le i< j`$ we have $`f_{i,a}=(-1)^{a+i}(i/a) f_{a,i}`$. Indeed, integrate the coefficient formula by parts and substitute $`v=F(z)`$ to get $`i/a`$ times the residue at $`v=r`$ of $`v^{i-1}((1-rv)/(v-r))^a`$. Its Laurent coefficient of $`v^{-1}`$ at infinity gives the stated identity. The constant term power has no tail. Hence in the coefficient $`\ell^1`$ norm

```math
\|I-L\|_1\le \max_{i< j}\sum_{a>m}|f_{i,a}|H_{a,j}
\le H^2/(1-r)^2\le1/4,
```

using $`f_{a,i}\le f_{a,j-1}`$. Solve $`Ly=J[(-F(w))^m]`$ with $`\|y\|_1\le4H/3`$. The same tail bound gives $`G=TQ_y`$ of circle norm at most $`\|y\|_1(1+H/(1-r)^2)\le3H`$. Also $`G(z)-z^m`$ vanishes to order at least $`j`$ at $`-r`$. Consequently

```math
A(z)=1-z^m G(1/z)=(1+rz)^j B(z),\qquad \deg B\le m-j.
```

On the circle $`|A|^2=x^j C^{-j}B(z)B(1/z)`$. The last product is a polynomial in $`z+1/z`$, hence in $`x`$, of degree at most $`m-j`$. Since $`|1-|A|^2|\le(2+3H)3H\le9H`$, the claim follows.

Now let $`H=H_{2q-2,q}`$. We show $`\Delta\asymp(r+1/q)H`$. First $`(K-x)W=(K/x)^q-1`$ gives $`\Delta\ge E_{2q-1,q}\ge rH/8`$ by taking $`P=K^{-q}(1+(K-x)p_*)`$. Next use the $`q`$ alternating extrema for $`E_{2q-2,q}`$ and corresponding divided-difference coefficients $`a_i`$ as above. The sums $`\sum_i a_i x_i^{-j}`$ all have sign $`(-1)^{q-1}`$ by the divided-difference mean value theorem. Since $`K^{q-1}x^{-q}\le W\le qK^{q-1}x^{-q}`$,

```math
\Delta\ge\frac{|\sum_i a_i W(x_i)|}{\sum_i |a_i| W(x_i)}
\ge\frac{E_{2q-2,q}}q\ge\frac{H}{8q}.
```

For the converse let $`h_j=H_{q+j-2,j}`$. For $`j< q`$ and $`m=q+j-2`$, the identity for $`F^{m+1}`$ gives $`h_{j+1}=h_j+r(H_{m,j+1}-H_{m+1,j})\ge h_j+r f_{m,j}`$. Approximating each summand of $`W`$ separately therefore gives $`\Delta\le9H`$, sufficient for $`r\ge1/4`$. If $`r\le1/4`$, then $`m\ge2j-1`$ and the recurrence gives for $`1\le i\le j`$

```math
ri f_{m,i}\ge[m(1-r^2)-(1+r^2+r)(i-1)] f_{m,i-1}
\ge (9/16)i f_{m,i-1}.
```

Thus $`h_j\le2 f_{m,j-1}`$ and $`h_{j+1}\ge(1+9/32)h_j`$, so $`\sum_{j=1}^q h_j\lesssim H`$. The largest summand of $`W`$ accounts for a fraction at most $`(1-K^{-1})/(1-K^{-q})\le 1-K^{-1}+1/q`$ by Bernoulli's inequality. Summing the individual errors yields the desired upper bound.


**Uniform coefficient estimate.** Write $`n=q-1`$, so that $`H=[z^n]F(z)^{2n}/(1-z)`$. For $`0< r<1/3`$ the stated $`s`$ is the root in $`(0,1)`$ of $`2sF'(s)/F(s)=1`$, or $`rs^2-(1-3r^2)s+r=0`$. Thus $`\rho=F(s)^2/s`$ minimizes $`F(x)^2/x`$ on $`(0,1]`$ and is less than one. Define

```math
B=\left.x\frac{d}{dx}\frac{2xF'(x)}{F(x)}\right|_{x=s}
=\frac{r(1-s^2)}{(r+s)(1+rs)}
=\frac12\sqrt{\frac{1-9r^2}{1-r^2}},
\qquad D=\sqrt{nB}\,(1-s).
```

Since $`1/3\le r/s\le1`$, we have $`B\asymp1-s\asymp\sqrt{4-K}`$. We prove $`H\asymp\rho^n/(1+D)`$, including the endpoint by $`s=\rho=1`$ and $`D=0`$.

Cauchy's formula gives for $`s<1`$

```math
\frac{H}{\rho^n}=\frac1{2\pi}\int_{-\pi}^\pi
\left(\frac{F(se^{it})}{F(s)}\right)^{2n}
\frac{e^{-int}}{1-se^{it}}\,dt,\qquad
\frac{|F(se^{it})|^2}{F(s)^2}
=1-\frac{B(1-\cos t)}{1-\frac{2rs}{(1+rs)^2}(1-\cos t)}.
```

Multiply by $`D`$ and change variables to $`u=\sqrt{nB}\,t`$. The integrand is bounded in modulus by $`\exp(-2u^2/\pi^2)`$ since $`|(1-s)/(1-se^{it})|\le1`$. Near zero,

```math
2\log(F(se^{it})/F(s))-it=-Bt^2/2+O(|t|^3)
```

uniformly, since $`(r/s+e^{it})/(r/s+1)`$ and $`(1+rs e^{it})/(1+rs)`$ stay bounded away from zero in a fixed neighborhood. Along any sequence with $`D\to\infty`$, for fixed $`u`$ we have $`n|t|^3=O(|u|^3/D)`$ and $`(1-s)/(1-se^{it})\to1`$. Dominated convergence yields $`DH/\rho^n\to1/\sqrt{2\pi}`$. This proves the comparison above some absolute $`D_0>1`$.

For $`D\le D_0`$ and sufficiently large $`n`$ we have $`s\ge1/2`$. On $`[s,1]`$ the logarithmic derivative of $`F(x)^2/x`$ is a bounded factor times $`(x-s)(1/s-x)`$. Thus $`-\log\rho=O((1-s)^3)`$ and $`\rho^n\ge\exp(-C D_0^2)`$. We have $`H\le8`$ by the zero approximant. For a lower bound differentiate using $`\partial_r F^m=(1-z^2)\partial_z F^m/(1-r^2)`$, giving

```math
\partial_r H_{m,j}=\frac{j f_{m,j}+(j-1)f_{m,j-1}}{1-r^2}>0.
```

As $`r\downarrow0`$, $`D\to\sqrt{n/2}>D_0`$ for sufficiently large $`n`$. There is therefore some $`r'\le r`$ with $`D=D_0`$. The preceding comparison at that point and monotonicity bound $`H`$ below by an absolute positive constant, including at $`r=1/3`$. For the remaining finitely many $`n`$ use continuity and positivity together with $`s\sim r`$, $`\rho\sim4r`$ and $`H\sim\binom{2n}{n}r^n`$ as $`r\downarrow0`$.

Finally $`r\asymp K-1`$ and $`D\asymp\sqrt q(4-K)^{3/4}`$ in this range. This gives the first formula. The positive absolute lower bound at four persists for larger $`K`$ by nesting of the admissible inputs. Combined with the large-condition-number example and the general upper bound it gives the second formula.
