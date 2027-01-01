# MI-37 — A determinant bound under a total budget of ones

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For integers $`r\ge15`$ and $`n\ge1`$, let $`v=r^2-r+1`$. Must every binary $`n\times n`$ matrix with at most $`rn`$ ones satisfy $`|\det A|\le [r(r-1)^{(v-1)/2}]^{n/v}`$?

**Source.** Tripodo (2026), Cor. 2 and Remark 7, extension to larger sparsity budgets. [*Projective-plane determinant bounds for sparse binary matrices*](https://hexagonmath.org/pdf/2610.00457v2).

## Proposed solution

Yes. We use degree normalization, as in [Tripodo](https://hexagonmath.org/2610.00457v2) for smaller integer budgets. The point here is a uniform bound on the cost of unequal degrees. For a nonsingular matrix with mean degree $`R\ge14`$ we prove

```math
n^{-1}\log\det(AA^\top)\le F(R)
 =\log(R-1)+\frac{\log(R^2/(R-1))}{R^2-R+1}.
```

**Two local moments.** Choose a one uniformly among the $`m=nR`$ ones. Write $`s=s_i,t=t_j`$ for the reciprocals of its row and column degrees. Both means equal $`u=1/R`$. Let $`B_{ij}=\sqrt{s_it_j}A_{ij}`$. Cauchy–Schwarz on each row gives $`\|B\|\le1`$. In $`X=BB^\top`$ set $`z_i=X_{ii}=\mathbb E(t\mid i)`$ and $`V_i=(X^2)_{ii}-z_i^2`$. Use primes for the corresponding column quantities from $`B^\top B`$.

Keeping just the squares of individual terms in $`\sum_{\ell\ne i}X_{i\ell}^2`$ gives

```math
V_i\ge s_i\sum_{j:A_{ij}=1}t_j(z'_j-s_it_j).
```

After averaging this gives $`\mathbb E V_i\ge\mathbb E[st(1-t)]`$. Set $`v_0=u^2(1-u)`$ and $`V_*=(\mathop{\mathrm{Var}}\nolimits s+\mathop{\mathrm{Var}}\nolimits t)/2`$. Including the transpose gives

```math
(\mathbb E V_i+\mathbb E V'_j)/2\ge v_0-(1-u+u^2)V_*.
```

Indeed, subtract the tangent plane at $`(u,u)`$ from $`st(1-(s+t)/2)`$ and add $`(1-u+u^2)(x^2+y^2)/2`$, where $`x=s-u,y=t-u`$. Twice the result is

```math
(1-2u)(x+y)^2-xy(x+y)+u^2(x^2+y^2)\ge0.
```

For $`xy\ge0`$ use $`xy\le(x+y)^2/4`$ when $`x+y>0`$. For $`xy<0`$ use $`|xy|\le u\sqrt{x^2+y^2}`$ and $`1-2u\ge1/4`$.

**A scalar estimate.** For $`0< z<1,\ 0\le V< z(1-z)`$, put

```math
a=z-\frac{V}{1-z},\qquad f(a)=\frac{-\log a}{1-a},\qquad h(z,V)=e^{-(1-z)f(a)}.
```

Set $`h(1,0)=1`$. For any law on $`(0,1]`$ with mean $`z`$ and variance $`V`$, Jensen applied to the convex function $`f`$ with weights proportional to $`1-\lambda`$ gives $`\mathbb E\log\lambda\le\log h(z,V)`$. The new mean is exactly $`a`$. We will prove below that

```math
z-h(z,V)+\tfrac12 z\log z\quad\text{is convex in }(z,V).
```

**Degree fluctuations.** Apply the logarithm bound to each coordinate spectral measure of $`X`$. Undoing the normalization, and using the sampling weights of the rows, gives

```math
m^{-1}\log\det(AA^\top)
 \le\mathbb E[s\log(h(z_i,V_i)/s)-t\log t].
```

Write $`a_0=u-u^2,\ h_0=h(u,v_0),\ \alpha=h_0/u,\ \beta=-h_V(u,v_0)>0`$. For a variable of mean $`u`$ put $`\mathcal E(t)=\mathbb E(t\log t)-u\log u`$ and average the two entropies to obtain $`\mathcal E_*`$. The tangent plane in the convexity assertion and conditional Jensen give

```math
\mathbb E h(z_i,V_i)-h_0
 \le-\beta(\mathbb E V_i-v_0)+\tfrac12\mathcal E(t).
```

Use $`\log x\le x-1`$ on $`h/(\alpha s)`$, average with the transpose, and apply the variance bound. The result is

```math
m^{-1}\log\det(AA^\top)
 \le u\log(h_0/u^2)+
 \frac{\beta(1-u+u^2)V_*-(\alpha-1/2)\mathcal E_*}{\alpha}.
```

For $`u\le1/14`$ we have

```math
\alpha>\frac1{1+u},\qquad \beta/\alpha\le 1-u/2,\qquad
 \mathcal E_*\ge2(1-u/3)V_*.
```

Indeed $`\alpha=(1-u)\exp(u^2\log(1/a_0)/(1-a_0))`$. Use $`\log(1/a_0)\ge\log14>21/8`$ and $`-\log(1-u^2)\le u^2/(1-u^2)`$. Also

```math
\frac{\beta}{\alpha}=\frac{1-a_0-a_0\log(1/a_0)}{(1-u)(1-a_0)^2}.
```

The numerator is at most $`1-2a_0-3u/2`$ by $`a_0(\log(1/a_0)-1)>3u/2`$, and the denominator times $`1-u/2`$ is at least this large. Finally, for $`0< x\le1`$,

```math
\frac{x\log(x/u)-x+u}{(x-u)^2}=\int_0^1\frac{1-b}{u+b(x-u)}\,db
 \ge\frac{\log(1/u)-1+u}{(1-u)^2}\ge2(1-u/3).
```

The last inequality follows by clearing the denominator. The difference decreases up to $`1/14`$ and is positive there. Take expectations at $`s,t`$. Since $`(1-u/2)(1-u+u^2)\le(1-u)(1-u/3)`$, the correction in the determinant bound is nonpositive. Now $`mu=n`$ and $`\log(h_0/u^2)=F(R)`$.

For $`R\le r-1`$ Hadamard and the arithmetic–geometric mean inequality give $`\det(AA^\top)\le R^n`$. Otherwise $`R>r-1\ge14`$. For $`b=R^2-R+1`$, differentiation gives $`b^2F'=b(R+2/R)-(2R-1)\log(R^2/(R-1))>0`$ using $`b>4R`$ and $`\log(R^2/(R-1))<2R`$. Thus $`F(R)\le F(r)`$, as required. Singular matrices are immediate.

**Proof of the scalar convexity assertion.** Write $`w=1-z,\ g=-f'(a)>0,\ L=z-h`$. Along a line in $`(z,V)`$, use $`V=w(1-w-a)`$ to obtain

```math
\ddot L/h=2g\dot w^2+wf''\dot a^2-(f\dot w-wg\dot a)^2.
```

We verify

```math
2g\ge f^2,\qquad f''\ge(1+a)g^2,\qquad
 \frac{z}{z+a}h(f^2-2zg)\le\tfrac12 .
```

These suffice by completing the square. In fact the coefficient of $`\dot a^2`$ is positive and

```math
zh\left(\frac{f^2 f''}{f''-wg^2}-2g\right)
 \le zh\left(\frac{(1+a)f^2}{z+a}-2g\right)\le\tfrac12.
```

This yields $`\ddot L+\dot z^2/(2z)\ge0`$. Include $`V=0`$ by continuity and $`(1,0)`$ by approximation along $`V=0`$ in the convexity inequality.

The integral $`f=\int_0^1(1-(1-a)t)^{-1}\,dt`$ shows convexity of $`f`$, and Cauchy–Schwarz gives $`f^2\le1/a`$. The increasing functions $`t`$ and $`(1-(1-a)t)^{-2}`$ have nonnegative covariance, so $`g\ge1/(2a)`$.

In powers of $`1-a`$, the coefficients of $`g,f''`$ are $`b_j=(j+1)/(j+2)`$ and $`d_j=(j+1)(j+2)/(j+3)`$. For the convolution $`c_j=\sum_{i=0}^jb_ib_{j-i}`$, concavity of $`\log((x+1)/(x+2))`$ gives $`c_j\le(j+1)((j+2)/(j+4))^2`$. Differencing one factor gives $`c_j-c_{j-1}\le b_0+\sum_{i=1}^j(b_i-b_{i-1})\le1`$, with $`c_{-1}=0`$. For $`j\ge2`$,

```math
d_j-c_j\ge\frac{(j+1)(j+2)(3j+10)}{(j+3)(j+4)^2}\ge1.
```

For $`j=0,1`$ check $`d_j\ge2c_j-c_{j-1}`$ directly. This proves the second inequality.

Hold $`a`$ fixed, put $`x=-\log a`$, and let $`H(z)=h(f^2-2zg)`$ with $`h=e^{-(1-z)f(a)}`$. It decreases for $`z\ge a`$ because $`f^3\le2g(1+af)`$. After substitution this is $`x^3e^x\le2((e^x-1)^2-x^2)`$, by $`j(j-1)(j-2)\le2(2^j-2)`$ for $`j\ge3`$. Similarly

```math
H(a)=\frac{x^2e^x-2(e^x-1-x)}{(e^x-1)^2}\le5/7
```

by $`j(j-1)-2\le(5/7)(2^j-2)`$ for $`j\ge2`$. Both coefficient bounds follow by checking through six and comparing successive ratios. This suffices for $`z\le2a`$.

For $`z\ge2a`$ it suffices to show $`H(2a)\le1/2`$. As $`e^{af}\le1/(1-af)`$, it is enough that $`2a(f^2-4ag)\le1-af`$. The difference of right and left sides times $`(e^x-1)^2`$ has coefficients $`2^j+6+j-2j^2`$ in $`x^j/j!`$ from $`j=2`$ on, positive for $`j\ge6`$. After division by $`x^2`$, truncation at $`j=8`$ gives the lower bound

```math
2-x/6-x^2/4-7x^3/120+x^4/180+43x^5/5040+71x^6/20160 .
```

On $`[0,2]`$ the negative terms alone cost at most $`9/5`$. At $`x=2+y,\ y\ge0`$, the constant, linear and quadratic coefficients are $`248/315,-104/315,191/180`$ and the rest are positive, so the polynomial dominates $`(1-y+y^2)/2`$. This proves the last scalar bound and completes the argument.
