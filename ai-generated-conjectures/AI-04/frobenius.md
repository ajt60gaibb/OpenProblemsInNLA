# One extra real column and the mean squared Frobenius error

[Back to AI-04](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

Let $`H=\mathop{\mathrm{diag}}\nolimits(h_1,\ldots,h_n)>0`$ and $`1\le p\le n-2`$.
Let $`X`$ be $`n\times p`$ standard real Gaussian and $`Z`$ be $`n\times(p+1)`$ standard circular complex Gaussian, with all entries independent and $`\mathbb E|Z_{ij}|^2=1`$.

**Claim.** With $`R=\mathbb E\mathop{\mathrm{tr}}\nolimits(X^T H X)^{-1}`$ and $`C=\mathbb E\mathop{\mathrm{tr}}\nolimits(Z^*H Z)^{-1}`$,

```math
\frac R p\le \frac C{p+1}.
```

Equality holds exactly for scalar $`H`$.

For a real nonsingular diagonal input $`D`$, set $`H=D^{-2}`$ and $`k=n-p-1`$. The expected squared Frobenius residuals with $`k+1`$ real sketch columns and $`k`$ complex sketch columns are $`k R`$ and $`k C`$, respectively. Indeed the orthogonal complement of the range of $`D\Omega`$ has the law of the range of $`D^{-1}U`$, where $`U`$ is an independent Haar frame of the complementary dimension. The residual squared consequently has the law of $`\mathop{\mathrm{tr}}\nolimits(U^*H U)^{-1}`$. In the polar decomposition of a standard Gaussian matrix $`Y=U(Y^*Y)^{1/2}`$, $`U`$ is independent of $`Y^*Y`$ and $`\mathbb E(Y^*Y)^{-1}=I/k`$ in both of these dimensions. This last identity also follows from the one-column Schur complement, a chi-square variable with $`k+2`$ real degrees of freedom or a gamma variable with shape $`k+1`$ and unit scale. The endpoint $`p=0`$ is immediate in the original sketch formulation.

## 1. Common notation

For $`u>0`$ put

```math
q_i(u)=\frac1{1+uh_i},\qquad r_i(u)=1-q_i(u),\qquad
F_S(u)^2=\prod_{i\in S}r_i(u)\prod_{i\notin S}q_i(u).
```

Use the positive square root. Set

```math
a_S(u)=\sum_{i\in S}q_i(u),\qquad b_S(u)=\sum_{i\notin S}r_i(u).
```

Then $`2uF'_S=(a_S-b_S)F_S`$. For $`|T|=p`$ write

```math
f_T(t)=e^{t/2}F_T(e^t),\quad f(t)^2=\sum_{|T|=p}f_T(t)^2,\qquad
\mu(T)=\frac{\prod_{i\in T}h_i}{e_p(h_1,\ldots,h_n)},
```

where $`e_p`$ denotes the elementary symmetric polynomial. Thus $`f_T(t)=\sqrt{\mu(T)}f(t)`$, with

```math
2(\log f)'(t)=1+a_T(e^t)-b_T(e^t)=p+1-\sum_i r_i(e^t).
```

In particular $`f`$ decays exponentially on both sides and is strictly log-concave. Define $`A(t)=\sum_T\mu(T)a_T(e^t)`$.

## 2. Complex integral

Cauchy–Binet applied to the sum of the principal cofactors of $`W=Z^*HZ`$, followed by

```math
\frac1{\det W}=\pi^{-(p+1)}\int_{\mathbb C^{p+1}} e^{-y^*Wy}\,dy,
```

gives

```math
 C=\sum_{|T|=p}\int_0^\infty F_T(u)^2(1+a_T(u))\,du
   =\int_{\mathbb R}f(t)^2(1+A(t))\,dt. \tag{1}
```

In detail, $`u=\|y\|^2`$ has radial integration factor $`u^p/p!`$. By right invariance take $`y=\sqrt u e_1`$. Tilting the Gaussian density contributes $`\prod_i q_i(u)`$ and changes the first column variances to $`q_i(u)`$. For rows $`T`$ the squared determinant expectation for the minor omitting this first column is $`p!`$. The other $`p`$ minors each contribute $`(p-1)!a_T(u)`$. Every term has the row factor $`\prod_{i\in T}h_i`$. These determinant expectations follow by the permutation expansion and independence.

## 3. Real integral

First assume $`p\ge2`$. For $`W=X^T H X`$ use

```math
\frac1{\det W}=(2\pi)^{-p}\int_{\mathbb R^{p\times2}} e^{-\mathop{\mathrm{tr}}\nolimits(Y^T W Y)/2}\,dY.
```

The ordered eigenvalues $`u>v>0`$ of $`Y^T Y`$ have radial integration factor

```math
\frac{(uv)^{(p-3)/2}(u-v)}{4(p-2)!}\,du\,dv.
```

For verification, under the standard Gaussian law the $`2\times2`$ Gram matrix $`G`$ has density
$`e^{-\mathop{\mathrm{tr}}\nolimits(G)/2}\det(G)^{(p-3)/2}/(2^p\Gamma_2(p/2))`$, where $`\Gamma_2(x)=\sqrt\pi\,\Gamma(x)\Gamma(x-1/2)`$. Integrating the eigenvector angle contributes $`\pi(u-v)`$, and the duplication identity gives the factor displayed above after removing the Gaussian weight.

By orthogonal invariance the first two columns now have tilted variances $`q_i(u)`$ and $`q_i(v)`$, with prefactor $`\prod_i\sqrt{q_i(u)q_i(v)}`$. For each row set $`S`$ of size $`p-1`$, suppress the subscript $`S`$. The sum of the expected squared minors, excluding the row factor $`\prod_{i\in S}h_i`$, is

```math
 (p-2)!\left[a(u)+a(v)+a(u)a(v)-\sum_{i\in S}q_i(u)q_i(v)\right].
```

The first two terms omit a tilted column. The other terms assign distinct rows to the two tilted columns. For $`p=2`$ the last two terms cancel.

Write $`F=F_S`$, $`P=aF`$, $`Q=bF`$, and define

```math
 L(V)=\iint_{u>v>0}(1/v-1/u)V(u)V(v)\,du\,dv,
```


```math
 J(V)=\iint_{u>v>0}\left[F(u)V(v)/v-V(u)F(v)/u\right]du\,dv.
```

Use $`(u-v)q_i(u)q_i(v)=u q_i(u)-v q_i(v)`$ to obtain

```math
4R=\sum_{|S|=p-1}\big[L(P)+J(P)\big].
```

The identity $`P-Q=2uF'`$ implies

```math
 L(P)-L(Q)=-J(P+Q)-F(0)\int_0^\infty(P+Q)\,du. \tag{2}
```

Indeed $`P(u)P(v)-Q(u)Q(v)=uF'(u)(P+Q)(v)+(P+Q)(u)vF'(v)`$. Integrating each derivative against the kernel gives (2). The diagonal contribution vanishes, $`F=O(u^{(p-1)/2})`$ at zero and $`F=O(u^{-(n-p+1)/2})`$ at infinity. As $`n-p\ge2`$, all boundary terms at infinity vanish. Thus

```math
4R=\sum_{|S|=p-1}\big[L(Q)-J(Q)\big]. \tag{3}
```

For $`p=1`$, take $`S=\varnothing`$ in (2), so $`P=0`$, $`F(0)=1`$ and $`Q=-2uF'`$. The right side of (3) is $`\int Q=2\int F=4R`$ by the scalar Laplace transform of the reciprocal Gaussian quadratic form. Thus (3) also holds for $`p=1`$.

In (3), $`r_i(v)/v-r_i(u)/u=(1/v-1/u)r_i(u)r_i(v)`$. Consequently the integrand becomes

```math
 (1/v-1/u)F_S(u)F_S(v)\sum_{i\ne j,\ i,j\notin S}r_i(u)r_j(v).
```

Put $`u=e^t`$, $`v=e^s`$ and, for each summand, put $`T=S\cup\{i\}`$. Since $`F_T(u)=\sqrt{uh_i}F_S(u)`$, this gives

```math
4R=\sum_T\iint_{s< t} f_T(t)f_T(s)(e^{t-s}-1)a_T(e^t)b_T(e^s)\,ds\,dt.
```

For each $`i\in T`$, $`j\notin T`$, exchanging $`i`$ and $`j`$ changes the probability $`\mu(T)`$ by $`h_j/h_i`$. Together with $`r_i(u)=uh_i q_i(u)`$, this gives the exact identity

```math
 e^{t-s}\sum_T\mu(T)a_T(e^t)b_T(e^s)=\sum_T\mu(T)a_T(e^s)b_T(e^t).
```

Subtract the unscaled term, use $`b_T(e^t)=1+a_T(e^t)-2f'(t)/f(t)`$ and integrate the derivatives with respect to $`t`$ and $`s`$ on $`s< t`$. The diagonal contributes $`4\int f^2 A`$, giving

```math
 R=\int f^2 A+\tfrac14\iint_{s< t}f(s)f(t)\big[A(s)-A(t)\big]\,ds\,dt. \tag{4}
```

## 4. Comparison

Let $`I=\int f^2`$, $`\pi_i=\sum_{T\ni i}\mu(T)`$, and define

```math
 D_i=\int f(t)^2r_i(e^t)\,dt,\qquad
 J_i=\tfrac14\iint_{s< t}f(s)f(t)\big[r_i(e^t)-r_i(e^s)\big]\,ds\,dt.
```

The formula for $`2(\log f)'`$ gives $`\sum_i D_i=(p+1)I`$ and $`\sum_i J_i=I`$. For the second identity, the integrand after summation is $`(f'(s)f(t)-f(s)f'(t))/2`$, whose integral is $`I`$.

By (1) and (4),

```math
 C=(p+1)I-\sum_i\pi_i D_i,\qquad R=pI-\sum_i\pi_i D_i+\sum_i\pi_i J_i.
```

The desired comparison reduces to

```math
 \sum_i\pi_i J_i\le\frac1{p+1}\sum_i\pi_i D_i. \tag{5}
```

Indeed $`\pi_i`$ is strictly increasing in the ordering by $`h_i`$ since
$`\pi_i-\pi_j=(h_i-h_j)e_{p-1}(h_{-i,-j})/e_p(h)`$.
In the opposite direction, $`J_i/D_i`$ is the expectation under density $`f(t)^2r_i(e^t)/D_i`$ of

```math
 M(t)=\frac{\int_{-\infty}^t f(s)\,ds-\int_t^\infty f(s)\,ds}{4f(t)}.
```

This function is strictly increasing. For each $`x>0`$, $`f(t-x)/f(t)`$ strictly increases and $`f(t+x)/f(t)`$ strictly decreases by strict log-concavity, and integration gives the assertion. When $`h_i>h_j`$, the density ratio is strictly decreasing in $`t`$ since $`r_i(e^t)/r_j(e^t)=(h_i/h_j)(1+e^t h_j)/(1+e^t h_i)`$. Consequently $`J_i/D_i< J_j/D_j`$ by the covariance inequality for oppositely ordered functions.

Finally apply the same covariance inequality to $`\pi_i`$ and $`J_i/D_i`$ with weights $`D_i/\sum D_i`$. Their weighted means give (5), strictly unless all $`h_i`$ coincide. This completes the proof.
