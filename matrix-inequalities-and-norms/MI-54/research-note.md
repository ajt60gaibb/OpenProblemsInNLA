# MI-54 — Sharp decay of the permanent in the trace deficit

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** How large can $`c`$ be if $`\mathop{\mathrm{per}}\nolimits A\le\exp(-c\,\mathop{\mathrm{tr}}\nolimits(I-A))`$ must hold for every complex Hermitian contraction $`0\preceq A\preceq I`$?

**Source.** Kripner et al., [*Linear Trace-Deficit Decay for Permanents of Positive Semidefinite Contractions*](https://hexagonmath.org/pdf/2610.00270v1), Theorem 1.3 and Example 6.2, prove the bound with $`c=1/68`$ and show $`c\le\log 2`$. The proof below is adapted from an earlier AI-assisted draft dated 31 December 2026.

## Proposed solution

The best constant is $`\log 2`$. We prove the stronger determinant inequality

```math
\mathop{\mathrm{per}}\nolimits(I-B)\det(I+B)\le 1
\qquad(0\preceq B\preceq I).
```

Indeed, take $`B=I-A`$ and sum $`\log(1+x)\ge x\log 2`$ over its eigenvalues. The projection of order two with every entry $`1/2`$ has permanent $`1/2`$ and trace deficit one, giving sharpness.

A standard complex Gaussian $`Z`$ has density $`\pi^{-1}e^{-|z|^2}`$. If $`X`$ has independent such coordinates and $`Y=MX`$, then

```math
\mathbb E\prod_i |Y_i|^2=\mathop{\mathrm{per}}\nolimits(MM^*).
```

On expanding the product, $`\mathbb E Z^j\overline Z^{\,k}=\mathbf1_{j=k}j!`$ counts the pairings of like coordinates with their conjugates. This gives the permanent even for singular covariance.

We induct on the order, with the empty product equal to one. Put $`R=B(I+B)^{-1}`$, so $`0\preceq R\preceq I/2`$.

**Elimination when a diagonal entry of $`R`$ is at least $`1/4`$.** Permute that entry to the first position. Then $`q=B_{11}\ge R_{11}>0`$. If $`q=1`$, the first row of $`I-B`$ vanishes. Otherwise write

```math
B=\begin{pmatrix}q&\sqrt q\,v^*\\ \sqrt q\,v&B_0+vv^*\end{pmatrix},
 \qquad D=I-B_0,\qquad h=v^*(I+B_0)^{-1}v.
```

The Schur complements in $`B`$ and $`I-B`$ give $`0\preceq B_0\preceq I`$ and $`vv^*\preceq(1-q)D`$. Hence $`h\le\|v\|^2\le1-q`$. The rank-one update of $`\mathop{\mathrm{diag}}\nolimits(1,I+B_0)`$ by $`aa^*`$ with $`a=\binom{\sqrt q}{v}`$ gives

```math
\frac{\det(I+B)}{\det(I+B_0)}=1+q+h,\qquad R_{11}=\frac{q}{1+q+h}.
```

Put $`w=v/\sqrt{1-q}`$ and take $`Y`$ to be a complex Gaussian of covariance $`D-ww^*`$ obtained as above, independent of $`Z`$. Let $`p_j`$ be $`j!`$ times the expected squared modulus of the coefficient of $`z^j`$ in $`\prod_i(Y_i+w_i z)`$. Since $`Y+wZ`$ has covariance $`D`$, we have $`\sum p_j=\mathop{\mathrm{per}}\nolimits D`$ with $`p_j\ge0`$. The vector with first entry $`\sqrt{1-q}\,Z`$ and remaining entries $`Y-\sqrt q\,wZ`$ has covariance $`I-B`$. The extra factor $`|Z|^2`$ changes $`j!`$ to $`(j+1)!`$, giving

```math
\mathop{\mathrm{per}}\nolimits(I-B)=(1-q)\sum_{j\ge0}(j+1)q^j p_j
\le \frac{\mathop{\mathrm{per}}\nolimits D}{1+q+h}.
```

For $`q<1/2`$ this follows from $`(j+1)q^j\le1`$ and $`1+q+h\le4q`$. For $`q\ge1/2`$ we have $`1+q+h\le2`$. The factor $`(1-q)(j+1)q^j`$ is at most $`1/2`$ for $`j=0`$, and for $`j\ge1`$ its maximum over $`[0,1]`$ is $`(j/(j+1))^j\le1/2`$. Multiplication by $`\det(I+B)`$ now reduces the assertion to the induction hypothesis for $`B_0`$.

**An exponential moment.** For $`T=|Z|^2`$ and real $`p\ge2`$ we claim $`J(p)=\mathbb E|1-T/p|^p\le1/2`$. The density of $`T`$ is $`e^{-t}`$ on the positive half-line. Set $`H(x)=x-\log(1-x)`$ for $`0\le x<1`$. Split the integral at $`p`$, substitute $`x=t/p`$ and integrate the first part by parts with $`1/H'=(1-x)/(2-x)`$. This gives

```math
\begin{aligned}
J(p)&=\tfrac12-G(p)+K(p),\\
G(p)&=\int_0^1\frac{e^{-pH(x)}}{(2-x)^2}\,dx,\qquad
K(p)=p\int_0^\infty e^{-p(1+y-\log y)}\,dy .
\end{aligned}
```

Since $`J(2)=1/2`$, we have $`G(2)=K(2)=e^{-2}/2`$. Now $`1+y-\log y\ge2`$, so $`K(p)/K(2)\le(p/2)e^{-2(p-2)}\le e^{-3(p-2)/2}`$. Under the probability density given by the integrand of $`G(2)`$ divided by $`G(2)`$, the mean of $`H`$ is less than one. Indeed $`u=H(x)`$ gives

```math
\int_0^1 H(x)\frac{e^{-2H(x)}}{(2-x)^2}\,dx
\le \frac14\int_0^\infty ue^{-2u}\,du=\frac1{16}< G(2)
```

because $`(1-x)/(2-x)^3\le1/4`$. Jensen's inequality gives $`G(p)/G(2)\ge e^{-(p-2)}`$, proving the claim.

**Small diagonal entries.** Suppose every $`R_{ii}<1/4`$. Expanding the permanent about the identity and applying the Gaussian formula to the principal submatrices of $`B`$ gives

```math
\mathop{\mathrm{per}}\nolimits(I-B)=\mathbb E\prod_i(1-|(B^{1/2}X)_i|^2).
```

Weight the Gaussian density by $`e^{-X^*BX}`$. Its total mass is $`1/\det(I+B)`$ and its normalized covariance is $`(I+B)^{-1}`$. Compensating inside the expectation gives, with $`Y=R^{1/2}X`$,

```math
\mathop{\mathrm{per}}\nolimits(I-B)\det(I+B)=\mathbb E\prod_i \left[(1-|Y_i|^2)e^{|Y_i|^2}\right].
```

Discard zero rows and write $`Y_i=\sqrt{r_i}\,u_i^*X`$, with $`r_i=R_{ii}`$ and $`\|u_i\|=1`$. Set $`c_i=2r_i`$. Then $`\sum_i c_i u_i u_i^*=2R\preceq I`$. The Gaussian Brascamp–Lieb inequality in this normalization reads

```math
\mathbb E\prod_i f_i(u_i^*X)^{c_i}\le\prod_i(\mathbb E f_i(Z))^{c_i}.
```

Taking absolute values and using $`f_i(z)=\big|1-r_i|z|^2\big|^{1/(2r_i)}e^{|z|^2/2}`$ finishes the proof, since

```math
\mathbb E f_i(Z)=\int_0^\infty |1-r_i t|^{1/(2r_i)}e^{-t/2}\,dt
=2J(1/(2r_i))\le1 .
```

**Gaussian inequality used above.** In real coordinates rescaled to variance one, the maps $`L_i`$ representing $`u_i^*`$ satisfy $`L_iL_i^*=I_2`$ and $`\sum c_i L_i^* L_i\preceq I`$. For smooth positive functions bounded above and away from zero with bounded derivatives, set $`g_i(x,t)=\log\mathbb E f_i(e^{-t}x+\sqrt{1-e^{-2t}}\,G)`$ for a standard real Gaussian $`G`$ in two dimensions, absorbing the rescaling into the functions. Gaussian integration by parts gives $`\partial_t g_i=(\Delta-x\cdot\nabla)g_i+|\nabla g_i|^2`$. For $`F=\sum c_i g_i\circ L_i`$ and $`v_i=(\nabla g_i)\circ L_i`$, integrating by parts under the standard real Gaussian measure gives

```math
\frac{d}{dt}\mathbb E e^F
=\mathbb E\left[e^F\left(\sum_i c_i|v_i|^2-
\left|\sum_i c_i L_i^*v_i\right|^2\right)\right]\ge0 .
```

The inequality follows because the block row with blocks $`\sqrt{c_i}L_i^*`$ is contractive. Compare time zero with the limit at infinity. For continuous nonnegative functions first truncate from above, add a positive constant and smooth by the same Gaussian averaging at positive time. Dominated convergence removes the smoothing and constant, then monotone convergence removes the truncation.
