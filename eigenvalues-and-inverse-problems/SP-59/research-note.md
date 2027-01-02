# SP-59 — A rank-one correction changes the logarithmic term

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`0<\alpha<1`$ and real analytic $`V(x,t)`$ periodic in $`t`$. Put $`a=e^V|1-e^{it}|^{2\alpha}`$ and $`K_n=[\widehat a_{j-i}((i+j)/(2n))]_{i,j=0}^{n-1}`$ using Fourier coefficients in $`t`$. Assuming $`K_n`$ is positive definite eventually, does $`\log\det K_n-n\int_0^1\widehat V_0(x)\,dx-\alpha^2\log n`$ tend to a finite limit?

**Source.** Bourget, Alvarez Loya and McMillen (2016), Problem 2, one-root specialization. [*Spectral asymptotics for Kac-Murdock-Szegő matrices*](https://arxiv.org/abs/1610.00084).

## Proposed solution

No. Take

```math
z_0=(e-\sqrt{e^2-1})^2,\qquad b=(1-z_0^2)^{-1},\qquad
\alpha=1/2,\qquad V(x,t)=2\log(b-x).
```

Since $`1< b<3/2`$ this is analytic near the prescribed domain. We show eventual positivity and

```math
\log\det K_n=2n\int_0^1\log(b-x)\,dx-\tfrac34\log n+C_b+o(1).
```

**Reduction to a rank-one subtraction.** The Fourier coefficients of $`|1-e^{it}|`$ are $`a_k=-1/(\pi(k^2-1/4))`$ by direct integration. Put $`T=[a_{j-i}]`$, $`D=\mathrm{diag}(b-i/n)`$ for $`0\le i< n`$, and let $`\mathbf1`$ denote the all-ones vector. Using $`k^2a_k=-1/\pi+a_k/4`$ and expanding the midpoint square gives

```math
H=DTD+T/(16n^2),\qquad K_n=H-\mathbf1\mathbf1^T/(4\pi n^2).
```

Since $`T`$ is positive definite, so is $`H`$. Thus $`\det K_n=\det H(1-\widetilde Q_n)`$ and strict positivity is equivalent to $`\widetilde Q_n=\mathbf1^TH^{-1}\mathbf1/(4\pi n^2)<1`$.

For $`f(x)=1/(b-x)`$, $`f_n=D^{-1}\mathbf1`$ put $`Q_n=f_n^T T^{-1} f_n/(4\pi n^2)`$. We have

```math
DTD\preceq H\preceq(1+O_b(n^{-2}))DTD,\qquad
Q_n/(1+O_b(n^{-2}))\le\widetilde Q_n\le Q_n.
```

Indeed, extending $`y`$ by zero and using $`\sum_k a_k=0`$ gives

```math
y^*Ty=\tfrac12\sum_{i\ne j\in\mathbb Z}(-a_{j-i})|y_i-y_j|^2\ge c n^{-1}\|y\|_2^2
```

by the terms with $`0\le i< n\le j<2n`$. Multiplying by $`f(i/n)`$ costs a bounded factor in this energy. For interior pairs the extra squared difference term is bounded by $`2\|f'\|_\infty^2|i-j|^2|y_j|^2/n^2`$, whose weighted sum is $`O_b(n^{-1})\|y\|_2^2`$. Exterior pairs use only boundedness of $`f`$. Thus $`D^{-1}TD^{-1}\preceq C T`$, proving the comparison.

**Exact inverse form.** Use rising factorials and expand

```math
R_j(z)=\frac{2j!}{(3/2)_j}
\left(\prod_{l=0}^j\frac{z-l+1/2}{z-l}-1\right)
=\sum_{k=0}^j\frac{u_{jk}}{z-k}.
```

Residues and the leading term at infinity give

```math
u_{jk}=\binom jk\frac{(3/2)_k(1/2)_{j-k}}{(3/2)_j},\qquad
s_j=\sum_k u_{jk}=\frac{(j+1)!}{(3/2)_j}.
```

Since the product vanishes at $`-1/2,1/2,\ldots,j-1/2`$,

```math
\sum_k u_{jk}a_{l-k}
=\frac{R_j(l+1/2)-R_j(l-1/2)}{\pi}
=\begin{cases}0&0\le l< j,\\
h_j=4j!(j+1)!/(\pi(3/2)_j^2)&l=j.\end{cases}
```

Hence the unit lower triangular $`U=(u_{jk})`$ gives $`UTU^T=\mathrm{diag}(h_j)`$. Stirling expansion gives $`h_j=1+1/(4j)+O(j^{-2})`$, so $`\log\det T=\tfrac14\log n+C_T+o(1)`$.

Let $`P`$ have the beta distribution with parameters $`3/2,1/2`$, and let $`J_j`$ given $`P`$ be binomial with parameters $`j,P`$. The beta integral gives $`\Pr(J_j=k)=u_{jk}/s_j`$. Using $`s_j^2/h_j=\pi(j+1)/4`$ yields

```math
Q_n=\frac1{16n^2}\sum_{j=0}^{n-1}(j+1)\big(\mathbb E f(J_j/n)\big)^2.
```

**First correction.** Allow $`b>1`$ to vary and set $`F(s)=\mathbb E f(sP)`$, $`G(s)=\tfrac s2\mathbb E[P(1-P)f''(sP)]`$. Conditional Taylor expansion at $`sP`$ for $`s=j/n`$ gives

```math
\mathbb E f(J_j/n)=F(s)+n^{-1}G(s)+O_b(n^{-3/2})
```

uniformly, since the conditional fourth central moment of $`J_j`$ is $`O(j^2+j)`$. Integrating by parts with the beta density times $`P(1-P)`$, which vanishes at both ends, gives $`G=F'-\tfrac34\mathbb E f'(sP)=F'+\tfrac34\partial_b F`$. Let $`Q(b)=\tfrac1{16}\int_0^1 sF(s)^2\,ds`$. The left endpoint Riemann sum expansion gives

```math
\begin{aligned}
16n(Q_n-Q(b))
&=-F(1)^2/2+\int_0^1(F^2+2sFG)\,ds+o(1)\\
&=F(1)^2/2+12Q'(b)+o(1).
\end{aligned}
```

The beta integral with $`P=\sin^2\varphi`$ and then $`\tan\varphi`$ gives $`F(s)=2(\sqrt{b/(b-s)}-1)/s`$ by continuous extension at zero. Consequently, putting $`z=\sqrt{1-1/b}`$,

```math
Q(b)=\frac14\int_0^{1/b}\frac{((1-v)^{-1/2}-1)^2}{v}\,dv
=\frac12\log\frac{(1+z)^2}{4z},\qquad
Q'(b)=-\frac{F(1)^2}{16b}.
```

The integral uses $`u=\sqrt{1-v}`$. At the specified $`b`$, $`(1+z_0)/(2\sqrt{z_0})=e`$, so $`Q(b)=1`$. The comparison now gives

```math
1-\widetilde Q_n=\frac{F(1)^2(3-2b)}{64bn}+o(n^{-1}).
```

The leading coefficient is positive. This proves eventual strict positivity and contributes $`-\log n+O(1)`$ to the log determinant, with convergent constant remainder. Finally $`\log\det H=\log\det T+2\sum_{i=0}^{n-1}\log(b-i/n)+O_b(n^{-1})`$ by the same comparison. The endpoint summation formula yields the stated expansion. The expression in the question therefore tends to minus infinity.
