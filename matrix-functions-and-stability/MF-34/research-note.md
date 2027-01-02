# MF-34 — A nonsemialgebraic boundary in order five

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`a_0=0`$ and $`a_1,\ldots,a_4\in\mathbb R`$, is the set where $`[e^{-t a_{|i-j|}}]_{i,j=1}^5`$ has every minor strictly positive for every $`t>0`$ describable by a finite Boolean combination of polynomial inequalities in $`a_1,\ldots,a_4`$?

**Source.** Fallat, Manjegani and Saeidi Dahaki (2026), §11.4, editorial semialgebraic formulation. [arXiv 2610.38757](https://arxiv.org/abs/2610.38757).

## Proposed solution

The set in the question is not semialgebraic, even allowing real coefficients. The obstruction is a boundary arc on which a nonprincipal minor has a double zero at positive time. We use the solid-minor criterion for strict total positivity as in [Fallat, Manjegani and Saeidi Dahaki, §§11.3–11.4](https://arxiv.org/pdf/2610.38757#page=20).

**An affine slice.** Fix $`x=9/10`$ and take

```math
 (a_1,a_2,a_3,a_4)=(1/2,1+x,3/2+2x+y,2+3x+2y+z).
```

The second differences of the even sequence are $`(\tau_0,\ldots,\tau_3)=(1,x,y,z)`$. Work near the arc

```math
 z=w(y)=x(2y-y^2-x^2)/(1-x^2),\qquad y\in I=[0.744,0.745].
```

All decimals are exact. Here $`0.589< w<0.593`$. The matrix $`M=[\tau_{|i-j|}]_{i,j=1}^4`$ is positive definite. Indeed on the arc its leading determinants are $`1,1-x^2,l,l^2/(1-x^2)`$, where $`l=(1-y)(1+y-2x^2)>0`$. Use $`M/2`$ as the Gram matrix of four increments. Their successive partial sums $`p_i`$, including zero, have squared distances $`a_{|i-j|}`$. Thus $`T=[e^{-t a_{|i-j|}}]`$ is positive definite for every $`t>0`$. After diagonal congruence it has entries $`e^{2t\langle p_i,p_j\rangle}`$, whose power series has positive semidefinite terms and a positive definite sum of the first two by affine independence.

The mixed differences of the entrywise logarithms are $`t\tau_{|i-j|}>0`$. Their solid minors of size two are positive by $`1>x^2>y`$ and $`y^2>xz`$. These strict inequalities persist near the arc. Thus the solid minors of $`T`$ of size two and three are positive. For size three, scale the first row and column to ones and subtract them. The remaining block has entries $`e^{L_{ij}}-1`$, where $`L`$ is the two-way cumulative sum of the corresponding mixed differences. This preserves their positive determinant. Since $`L`$ increases along rows and columns, its two diagonal entries have the extreme values. The sum of their logarithms exceeds the sum for the other two. Applying the increasing convex function $`v\mapsto\log(e^{e^v}-1)`$ preserves this comparison by convexity at fixed sum followed by monotonicity. Hence the remaining block has positive determinant.

Up to transposition only one solid minor remains. Write

```math
 F(t,y,z)=e^{2t}\det T[1{:}4,2{:}5]=\sum c_\lambda e^{-\lambda t}.
```

It increases strictly in $`z`$ for $`t>0`$ since only the top right entry varies, with negative derivative and negative cofactor.

**Locating the boundary.** Direct expansion gives the increasing exponents in three consecutive groups and their coefficients. Write $`v=2y+z`$.

```math
\begin{array}{ll}
(0,\ 0.9,\ 1.8,\ y+1.8,\ 2.8)&(1,-3,1,2,2)\\
(y+2.8,\ y+3.7,\ v+2.7,\ 5.6,\ v+3.7)&(-2,-2,-1,-1,2)\\
(y+5.6,\ 2y+5.6,\ v+5.6,\ 2y+6.5,\ v+6.5)&(2,1,-2,-1,1).
\end{array}
```

This order holds on $`I\times[0.589,0.593]`$ by checking the corners. Six sign changes bound the total multiplicity of real zeros by six by Descartes' rule for real powers of $`e^{-t}`$. Indeed, divide by the lowest power and differentiate in the positive variable. Rolle's theorem costs at most one zero, and costs none when the first two signs agree, since then the derivative vanishes before the first root.

Write $`F=t^3W`$. Expansion gives analytic $`W`$ with $`W(0,y,z)=(1-x^2)(z-w(y))`$. Put $`H=W_t(0,y,w(y))`$, $`J=W_{tt}(0,y,w(y))/2`$. Then

```math
\begin{aligned}
 190000 H&=-405000y^4+1791000y^3-4612150y^2+4034520y-1062153,\\
 120 J&=\sum c_\lambda(-\lambda(y,w(y)))^5 .
\end{aligned}
```

We have $`H(0.744)>0>H(0.745)`$ and on $`I`$, $`-3< H'<-5/2,\ 1< J<6/5`$. To check the last four inequalities, expand each positive difference at $`0.7445`$. The constant term minus the sum of the absolute higher coefficients times $`0.0005`$ to their respective powers exceeds $`0.09`$ in each case.

Take the interior root $`y_0`$ of $`H`$. At $`(0,y_0,w(y_0))`$, $`W_z=1-x^2>0`$ and $`W_{tt}=2J>0`$. The equations $`W=W_t=0`$ thus define analytic $`t=T_*(y),z=Z(y)`$. Differentiating there gives

```math
 Z'=w',\qquad T_*'=-H'/(2J)>0,\qquad
 Z''=w''+\frac{(H')^2}{2(1-x^2)J}>0
```

since $`w''=-180/19`$. Immediately to the right, $`T_*,T_*',Z''>0`$ and $`Z>w`$. Hence $`F(t,y,Z(y))`$ has a triple zero at zero and a double zero at $`T_*`$ with positive second derivative. It is positive just after zero and at large positive $`t`$. At most one simple root remains possible, which those signs exclude on the positive axis. Strict monotonicity in $`z`$ therefore makes $`z=Z(y)`$ a boundary arc of the desired slice.

**Transcendence.** A semialgebraic slice would force $`Z`$ to be algebraic over $`\mathbb R(y)`$, since the product of the nonzero defining polynomials vanishes on the boundary. The derivative $`Z'`$ would also be algebraic.

Set $`A=e^{-t/10}, B=e^{-yt}, C=e^{-zt}`$. The expansion is polynomial in $`A,B,C`$, linear in $`C`$ with nonzero coefficient at the positive double root by $`F_z>0`$. Thus $`C=R(A,B)`$ for a rational function. Along the arc put $`t=T_*(y)`$ and $`z=Z(y)`$. With $`U=AR_A/R,\ V=BR_B/R`$, the double root gives $`Z=U/10+yV`$. Differentiating $`\log R=-ZT_*`$ along the arc cancels the terms in $`T_*'`$, so

```math
 V=Z',\qquad U=10(Z-yZ').
```

The rational map $`(A,B)\mapsto(U,V)`$ has invertible Jacobian there. Indeed write $`L(\xi,\eta)=\log R(e^\xi,e^\eta)`$, $`v=(-1/10,-y)^\top,\ b=T_* v`$. Its Hessian $`D=\nabla^2 L(b)`$ satisfies

```math
 D b'=(-10yZ'',Z'')^\top\ne0,\qquad v^\top D b'=0.
```

But $`v^\top Dv\ne0`$ since $`L(tv)+Zt`$ has a zero of exactly order two. Thus $`Dv`$ and $`Db'`$ are independent. The change to logarithmic coordinates is nonsingular.

Consequently $`A,B`$ are algebraic over $`K=\mathbb R(y,Z,Z')`$. Otherwise differentiation in one element of a transcendence basis of $`K(A,B)/K`$ extends in characteristic zero to a nonzero derivation fixing $`K`$. It kills $`U,V`$ and hence, by the Jacobian, kills $`A,B`$, a contradiction.

Now $`B'/B-10y A'/A=-T_*`$, making $`T_*`$ algebraic too. Since $`T_*'>0`$, the local inverse is algebraic, so $`e^{-t/10}`$ would be algebraic over $`\mathbb R(t)`$. A polynomial relation would extend by analyticity to the entire real axis. Dividing by the lowest exponential power and taking $`t\to+\infty`$ would force a nonzero polynomial to tend to zero, a contradiction.
