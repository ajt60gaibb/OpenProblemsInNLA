# IE-31 — Adaptive products with unbounded small outliers

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`0\le\ell< n`$, $`\sigma_1(A)/\sigma_{n-\ell}(A)\le K`$ and $`A`$ nonsingular of order $`n`$, determine the minimax number of adaptive products with $`A,A^*`$ needed to solve $`Ax=b`$ to relative residual $`\varepsilon`$ with probability at least $`2/3`$. In particular, for $`\ell\ge1`$, is the multiplicative $`\ell K`$ dependence sharp up to logs before saturation at $`n`$?

**Source.** Amsel et al. (2026), Simons workshop, Problem 2.7. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

## Proposed solution

Count one exact product by either $`A`$ or $`A^*`$ as one query. The algorithm has $`n,\ell,K,\varepsilon,b`$ and this oracle, with arbitrary measurable computations and independent randomization. Success is required on each fixed input, and the query budget is worst case. In particular no bound on the full condition number is supplied when $`\ell>0`$. For $`K\ge1`$, $`b\ne0`$, $`0<\varepsilon<1`$, the minimax budget satisfies, with absolute constants,

```math
Q\asymp
\begin{cases}
\ell+1 & K=1,\\
n & K>1,\ \ell\ge1,\\
\min\{n,\,1+\mathop{\mathrm{arcosh}}\nolimits (1/\varepsilon)/\log((K+1)/(K-1))\}
   &K>1,\ \ell=0 .
\end{cases}
```

The second line is exactly $`n`$ for real queries on real matrices or complex queries on complex matrices. The rates persist for complex probes of real matrices by splitting into two real probes. At $`\varepsilon=0`$ take the limiting rates. At $`\varepsilon\ge1`$ or $`b=0`$ return zero.

Thus saturation can already occur for one outlier. Bounds hiding logarithms of a separately controlled full condition number address a different regime. For related lower bounds see [Dereziński, Epperly and Meyer](https://arxiv.org/abs/2602.04842) and [Shamir](https://arxiv.org/abs/2609.10874).

**Upper bounds.** Reading all columns costs $`n`$. With $`H=AA^*`$, minimize the residual over $`x=A^*p(H)b`$, $`\deg p< r`$, using at most $`2r`$ products to form the needed vectors. For $`K=1`$ there are at most $`\ell+1`$ distinct eigenvalues of $`H`$, so exact interpolation suffices. For $`\ell=0`$, comparison with the degree-$`r`$ Chebyshev polynomial $`1-tp(t)`$ on $`[\sigma_n^2,\sigma_1^2]`$ normalized at zero bounds the relative residual by

```math
\mathop{\mathrm{sech}}\nolimits \big(r\log((K+1)/(K-1))\big).
```

The comparison needs no prior endpoint information. A singleton interval gives exactness in one step. At least one query is necessary since $`I`$ and $`-I`$ have disjoint success sets.

**Outliers and a singular limit.** For an $`m\times(m-1)`$ standard real or circular complex Gaussian matrix $`G`$ put $`B_\delta=GG^*+\delta I`$. Any fixed algorithm using at most $`m-1`$ queries, without knowing $`\delta`$, has transcript laws converging in total variation to the law for $`B_0`$ as $`\delta\downarrow0`$. Include the random seed and extend the algorithm measurably to unused histories. Both oracle directions coincide. Orthogonalize against known inputs and pad to $`m-1`$ orthonormal queries as needed.

After $`i`$ queries write the matrix in the queried basis and a measurable orthonormal completion as $`\left(\begin{smallmatrix}C&F^*\\F&H\end{smallmatrix}\right)`$ with $`C,F`$ known. Conditionally,

```math
H=\delta I+F(C-\delta I)^{-1}F^*+ZZ^*,
```

where $`Z`$ is standard Gaussian of size $`(m-i)\times(m-1-i)`$, omitting the middle term at $`i=0`$. To verify induction rotate the next direction to the first remaining coordinate. If $`z`$ is the first row of $`Z`$ and $`W`$ the rest, the new random data are $`a=zz^*`$ and $`u=Wz^*`$. Here $`a>0`$ has a density and $`u/\sqrt a`$ is an independent standard Gaussian. Projecting the other rows off $`z`$ gives an independent standard Gaussian array in one fewer column. Its Gram matrix is the Schur complement, proving the formula by successive elimination on $`B_\delta-\delta I`$.

On a fixed history under $`B_0`$, $`C`$ is almost surely positive definite when nonempty, by these positive pivots. The new random data have a common density translated by a term continuous in $`\delta`$ at zero. Thus the next conditional laws converge in total variation by translation continuity in $`L^1`$. The next transcript distance is at most the previous one plus the conditional distance averaged under the zero-shift history. Bounded convergence gives the assertion by induction. This argument does not require continuity of the strategy. For $`m=1`$ there are no queries.

Take $`m=n`$, $`K>1`$, $`\ell\ge1`$, $`b=e_1`$, and $`0<\eta<1-\varepsilon`$. On a positive-probability neighborhood of $`G=[e_2,\ldots,e_n]`$, the nonzero eigenvalues of $`GG^*`$ have ratio below $`K`$ and its unit null vector $`u`$ satisfies $`|u^*b|>\varepsilon+\eta`$. All positive shifts are admissible there. Success forces $`\delta\|x\|\ge |u^*b|-\varepsilon>\eta`$. But total variation convergence makes the unconditional probability of $`\|x\|>\eta/\delta`$ tend to zero by tightness of the limiting output, contradicting a lower bound of two thirds times the probability of the neighborhood. Hence $`n`$ queries are necessary.

For $`K=1,\ell\ge1`$ take $`m=\ell`$ and append $`2I_{n-m}`$ to $`B_\delta`$. Require instead $`\|GG^*\|<1`$ and the same null-vector condition, possible with positive probability by scaling the example. Then $`0<\delta<1`$ gives equal top $`n-\ell`$ singular values. Each query uses one block query, so at least $`\ell`$ are necessary.

**A Haar estimate for the case without outliers.** Let $`U`$ be Haar unitary of order $`m`$, fix a unit $`b`$ and $`0< a<1`$. Adaptive products by $`U,U^*`$ reveal paired orthonormal columns $`US_i=T_i`$, after orthogonalization and padding. Conditionally the unobserved map is a uniform isometry between the complements by left and right invariance. Thus the next pair $`(s,t)`$ has either $`s`$ specified and $`t`$ uniform on the unit sphere of $`T_i^\perp`$, or $`t`$ specified and $`s`$ uniform in $`S_i^\perp`$. This remains true after conditioning on the seed.

We show that for $`j\le c_0m`$ with sufficiently small absolute $`c_0`$, with probability at least $`0.9`$ there is $`y`$ satisfying

```math
y\perp(I-aU)S_j,\qquad \|y\|\le(1-a^2)^{-1/2},\qquad |b^*y|\ge c a^{Cj}.
```

At step $`i`$ abbreviate $`S=S_i`$, $`T=T_i`$, $`P=I-SS^*`$, $`Q_0=I-TT^*`$. For $`|z|<1`$ put

```math
L(z)=(I-zST^*)^{-1}|_{S^\perp},\qquad B(z)=zQ_0L(z).
```

The vector $`y=L(z)x`$ satisfies $`Py=x`$, $`S^*y=zT^*y`$. Orthogonal decomposition gives

```math
\|x\|^2=(1-|z|^2)\|L(z)x\|^2+\|B(z)x\|^2,\qquad\|B(z)\|\le|z|.
```

At $`z=a`$ write $`L,B`$ and put $`w_i=L^*b`$, with $`w_0=b`$. It suffices to bound $`\|w_j\|`$ below and use $`x=w_j/\|w_j\|`$.

**Average loss.** Let $`H=T^*S`$, $`F_i(z)=\det(I_i-zH)`$, $`F_0=1`$. A Schur complement gives

```math
F_{i+1}/F_i=1-\xi(z),\qquad \xi(z)=t^*B(z)s .
```

Conditional on the current history and query choice, a phase rotation of the uniform vector multiplies $`\xi`$ and $`\xi'`$ by the same phase. Hence $`\mathbb E_i[\xi'(a)/(1-\xi(a))]=0`$ by geometric expansion, since $`|\xi(a)|\le a<1`$. Differentiation keeps the realized columns fixed. Summing logarithmic derivatives gives $`\mathbb E\mathop{\mathrm{tr}}\nolimits R=i`$ for $`R=(I_i-aH)^{-1}`$. With $`d=m-i`$, $`Lx=x+aSRT^*x`$ gives

```math
\begin{aligned}
\mathop{\mathrm{tr}}\nolimits L^*L
&=d+a^2\mathop{\mathrm{tr}}\nolimits R(I_i-HH^*)R^*\\
&=d+2\Re\mathop{\mathrm{tr}}\nolimits R-i-(1-a^2)\mathop{\mathrm{tr}}\nolimits RR^*.
\end{aligned}
```

Consequently $`\mathbb E\mathop{\mathrm{tr}}\nolimits _{T^\perp}(I-BB^*)\le m(1-a^2)`$.

**One-step control.** Write $`g=B^*t`$, $`X=s^*g`$, $`\delta=1-\|g\|^2`$, $`u=w_i/\|w_i\|`$, $`\alpha=s^*u`$, $`Y=\alpha u^*g`$, using any unit $`u\in S^\perp`$ on a zero history. The new equation on $`x`$ is $`s^*x=g^*x`$. Substituting $`x=x'+s g^*x'/(1-g^*s)`$ for $`x'\perp S_{i+1}`$ gives, when $`w_i\ne0`$,

```math
\begin{aligned}
w_{i+1}/\|w_i\|&=(I-ss^*)\big(u+\alpha g/(1-X)\big),\\
D_i:=\|w_{i+1}\|^2/\|w_i\|^2
&=1+2\Re(Y/(1-X))-|\alpha|^2\delta/|1-X|^2 .
\end{aligned}
```

Isotropy gives $`\mathbb E_i Y=0`$ and $`\mathbb E_i|Y|^2,\mathbb E_i|X|^2\le1/d`$. Forward queries have $`\mathbb E_i\delta=\mathop{\mathrm{tr}}\nolimits (I-BB^*)/d`$, reverse queries $`\mathbb E_i|\alpha|^2=1/d`$. Since the trace is nonnegative we may bound its expectation on forward histories by its unconditional expectation. Thus $`\mathbb E|\alpha|^2\delta\le2(1-a^2)+2/m`$ for $`i\le m/2`$.

Require forward steps to satisfy

```math
|X|\le a/16,\quad |(u-\alpha s)^*g|\le a\|u-\alpha s\|/16,\quad \|g\|^2\ge15a^2/16,
```

and reverse steps $`|\alpha|,|X|\le1/16`$. Each linear test fails with probability at most $`256/d`$ by isotropy. On $`W=S^\perp\cap T^\perp`$ the map $`B`$ is $`aI`$, so $`\|g\|\ge a\|\mathrm{proj}_W t\|`$. The complementary squared projection inside $`T^\perp`$ has mean at most $`i/d`$ and variance at most $`1/d`$ by the beta law of a uniform complex sphere projection. For $`i/d\le1/32`$ its chance to exceed $`1/16`$ is at most $`1024/d`$. A union bound gives all tests with probability at least $`0.98`$ by choosing $`c_0`$ small.

For $`a<0.99`$, on forward steps the second vector $`\alpha(I-ss^*)g/(1-X)`$ has norm at least $`0.9a|\alpha|`$ and cross term with $`u-\alpha s`$ bounded by $`2a|\alpha|\|u-\alpha s\|/15`$. Hence $`D_i\ge a^2/2`$. Reverse steps give the same bound by norms at least $`\sqrt{255/256}`$ and at most $`1/15`$ respectively. Thus $`\|w_j\|\ge(a/\sqrt2)^j\ge a^{Cj}`$.

For $`a\ge0.99`$ the tests imply $`|X|\le1/16`$, $`|Y|\le1/8`$, $`|\alpha|^2\delta\le1/8`$, hence $`|D_i-1|<1/2`$. Taylor's inequality gives

```math
\log D_i\ge 2\Re Y-C(|X|^2+|Y|^2+|\alpha|^2\delta).
```

Before restriction to the tests, orthogonality of martingale differences gives $`\mathbb E|\sum_iY_i|^2\le2j/m`$, and the expected sum in parentheses is at most $`2j(1-a^2)+6j/m`$. Markov's inequality bounds the first absolute sum by a constant and the second sum by $`C(1+j(1-a^2))`$ simultaneously with probability $`0.96`$ or more. Intersecting with the tests and summing proves the Haar estimate since $`1-a^2\le-2\log a`$.

**Conversion to the residual.** Take $`D=I+(h-1)bb^*`$ with $`0< h\le1`$, $`A=D(I-aU)`$. Each oracle product uses one unitary product. Query the algorithm's output once more, making $`j=Q+1`$ so that $`x\in\mathrm{range}\,S_j`$. The vector $`D^{-1}y`$ is perpendicular to $`Ax`$, hence on the Haar event

```math
\|Ax-b\|\ge\frac{|b^*y|/h}{\sqrt{\|y\|^2+(h^{-2}-1)|b^*y|^2}}
\ge\left(1+\frac{Ch^2}{(1-a^2)a^{C'j}}\right)^{-1/2}.
```

Also $`\|A\|\le1+a`$ and

```math
\|A^{-1}\|\le(1-a)^{-1}+(h^{-1}-1)\|(I-aU)^{-1}b\|.
```

Phase invariance kills cross terms in the Neumann series for the last squared norm, giving expectation $`1/(1-a^2)`$.

For $`K\ge1600`$ choose $`1-a=\max(4/K,1/(j+1))`$, $`h=40/(K\sqrt{1-a^2})\le1`$. With probability at least $`0.99`$ the last norm is at most $`10/\sqrt{1-a^2}`$, giving $`\|A^{-1}\|\le K/2`$. Using $`a\ge1/2`$, $`-\log a\le2(1-a)`$ and $`(1-a^2)^{-1}\le j+1`$, the residual bound is at least

```math
(1+C(j/K)^2 e^{Cj/K})^{-1/2}\ge\mathop{\mathrm{sech}}\nolimits (C''j/K),
```

by the addition formula for hyperbolic sine with a large enough constant. For $`1< K<1600`$ use $`a=(K-1)/(K+1)`$, $`h=1`$. Then admissibility always holds and the residual bound is at least $`a^{Cj}`$ since $`a\le1599/1601`$.

Take $`m=n`$ over the complex field. Over the reals take $`m=\lfloor n/2\rfloor`$, represent complex vectors by real and imaginary parts and append a unit scalar if needed, placing $`b`$ in the main block. This preserves the norm bounds and simulates transpose by adjoint. Order one is immediate. If $`j>c_0m`$ we already have $`Q=\Omega(n)`$ since $`j\le2Q`$. Otherwise the residual bound and admissibility coincide with probability at least $`0.89`$ over inputs and seeds. A strict bound above $`\varepsilon`$ would contradict per-input success. For large $`K`$ this forces $`j\gtrsim K\mathop{\mathrm{arcosh}}\nolimits (1/\varepsilon)`$. For bounded $`K`$ it forces $`j\gtrsim\log(1/\varepsilon)/\log((K+1)/(K-1))`$. Since $`\mathop{\mathrm{arcosh}}\nolimits (1/\varepsilon)\le\log(1/\varepsilon)+\log2`$ and $`Q\ge1`$, these are the claimed lower bounds in the two regimes.
