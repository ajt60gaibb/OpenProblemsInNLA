# IE-56 — Approximating the reciprocal on narrow spectral intervals

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For large $`\kappa`$ and $`\eta=\kappa^{-4}`$, can one choose $`O(\log^2\kappa)`$ centers $`\lambda_i\in[1/\kappa,1]`$ such that every real polynomial $`p`$ with $`\max_{x\in\bigcup_i[\lambda_i-\eta,\lambda_i+\eta]}|p(x)-1/x|<1/6`$ has degree $`\widetilde\Omega(\sqrt\kappa)`$?

**Source.** Musco, Musco & Sidford (2024 revision), Thm. 3 and discussion after Cor. 4. [*Stability of the Lanczos Method for Matrix Function Approximation*](https://arxiv.org/abs/1708.07788).

## Proposed solution

No. For any fixed $`C`$, every configuration of at most $`C\log^2\kappa`$ centers admits degree $`O_C(\kappa^{1/2-\delta_C})`$ for some $`\delta_C>0`$. We place the zeros of $`q(z)=1-zp(z)`$ in logarithmic coordinates.

**Background density.** Put $`L=\log\kappa,\ s_i=\log(\kappa\lambda_i),\ x=\log(\kappa z)`$. At a target point some $`i`$ satisfies $`|1-e^{x-s_i}|\le e^{-3L}`$, hence $`|x-s_i|\le2e^{-3L}`$. A root at $`e^y/\kappa`$ contributes $`K(x-y)=\log|1-e^{x-y}|`$ to $`\log|q|`$. For integer $`j`$ define

```math
N_j=\#\{i:\lfloor s_i\rfloor=j\},\quad H_j=1+N_j/L,\quad
 D_j=\sum_k e^{-|j-k|/32}H_k,\quad m(x)=D_{\lfloor x\rfloor}^{-3}.
```

We have $`m\le1,\ m(y)/m(x)\le e^{3(|x-y|+1)/32},\ m\gtrsim_C L^{-3}`$, and $`\int_0^L m\ge c_C L`$ for large $`L`$. The last assertion follows by Jensen since the sum of $`D_j`$ on the complete unit intervals is $`O((1+C)L)`$.

Choose $`0<\theta\le1/16`$ and set $`\rho(y)=\exp(y/2-\theta\int_0^y m)`$. Its logarithmic slope lies in $`[7/16,1/2]`$. Then

```math
\left|\int_{\mathbb R}K(x-y)\rho(y)\,dy\right|\lesssim\theta m(x)\rho(x).
```

Indeed against $`e^{(y-x)/2}`$ the integral is zero. With $`v=e^{(y-x)/2}`$ a primitive is twice $`(v-1)\log|v-1|+(v+1)\log(v+1)-2v\log v`$, zero at both ends. For $`r=y-x`$, subtracting $`\rho(x)e^{r/2}`$ costs at most a constant times
$`\theta\rho(x)m(x)|r|\exp(r/2+5|r|/32)`$ by the ratio bound. Its product with $`|K(-r)|`$ is integrable after factoring out $`\theta\rho(x)m(x)`$.

**Moving mass to a center.** Let $`U`$ have Cauchy density of scale $`a\le1/8`$ conditioned on $`|U|\le1/2`$, and let $`F_a(T)=\mathbb E\log|1-T/(1+U)|`$ for $`T>0`$. Then

```math
\begin{aligned}
 F_a(T)&\ge \log\sqrt{(T-1)^2+a^2}-O(a\log(e/a)),\\
 \log|1-T|-F_a(T)&\lesssim a\log(e/a)\min(1,T).
\end{aligned}
```

For the unconditioned variable $`V=a\tan t`$ with uniform angle on $`(-\pi/2,\pi/2)`$, the mean of $`\log|d-V|`$ equals $`M=\log\sqrt{d^2+a^2}`$ by shifting the angle in the numerator. On the discarded tails the excess over $`M`$ is at most $`\log(1+|V|/a)`$, whose tail integral is $`O(a\log(e/a))`$ by comparison with $`a/(\pi v^2)`$. Take $`d=T-1`$ and use $`\mathbb E\log(1+U)\le0`$. This proves both estimates for $`T\ge1/4`$ and the first generally. For $`T<1/4`$ the derivative in $`U`$ is $`O(T)`$ and $`\mathbb E|U|\lesssim a\log(e/a)`$.

Use $`K_L=\max(K,-4L)`$. Fix $`0< h\le1/8`$, set $`a_j=hH_j^{-2}`$, and for $`j=\lfloor s_i\rfloor`$ let $`\nu_i`$ be the law of $`s_i+\log(1+U)`$ at scale $`a_j`$. Since $`a_j\ge h(1+CL)^{-2}`$, the first bound gives $`F_{a_j}\ge-L`$ for large $`L`$. Thus $`K_L(\log T)-F_{a_j}(T)`$ is at most $`-2L`$ at a covering center and everywhere bounded above by the second estimate, including where clipping is active.

Set $`M_i=\gamma m(s_i)\rho(s_i)/L`$ and

```math
d\mu=\rho(y)\,dy+\sum_i M_i(\delta_{s_i}-\nu_i).
```

Each removed distribution is supported within one unit of its center with density $`O(1/a_j)`$. The total density removed per bin is at most a constant times

```math
(\gamma/h)\rho(y)(N_j/L)D_j^{-3}H_j^2\le(\gamma/h)\rho(y).
```

At most four bins contribute, so a small $`\gamma/h`$ ensures nonnegativity.

For a covering center the change in the $`K_L`$ integral is at most $`-2LM_i\le-c\gamma m(x)\rho(x)`$. The sum of the positive upper bounds over all centers is at most a constant times

```math
\gamma h\log(e/h)\sum_j m(j)\rho(j)\min(1,e^{x-j})
 \lesssim\gamma h\log(e/h)m(x)\rho(x).
```

Here $`(N_j/L)H_j^{-2}\log(eH_j^2/h)\lesssim\log(e/h)`$, and the geometric tails have rates at least $`7/16-3/32`$ and $`1/2-3/32`$. Clipping the original density costs $`O(e^{-4L}\rho(x))`$ by integrating the logarithmic singularity. Choose $`h`$ small, then $`\gamma`$ small for positivity, then $`\theta>0`$ small compared with $`\gamma`$. We obtain $`\int K_L(x-y)\,d\mu(y)\le-c' m(x)\rho(x)`$ throughout the target set.

**Discretization.** Restrict to $`[-2,L+12\log L]`$, calling the result $`\mu_0`$. The removed left tail contributes positively and the right tail costs $`O(L^{-6}\rho(x))`$ by the slope bound. Thus the estimate persists with half the constant. All moves lie inside this interval, giving total mass $`O(L^6\rho(L))`$.

Place a root coordinate $`y_\ell`$ at each positive integer crossing of the cumulative mass of $`L^6\mu_0`$, counting jumps with multiplicity. The cumulative discrepancy is at most one. The clipped kernel has supremum norm and total variation $`O(L)`$ on the interval by monotonicity on each side of its minimum. Integration by parts therefore gives

```math
\log\left|\prod_\ell(1-e^{x-y_\ell})\right|
 \le -c'L^6m(x)\rho(x)/2+O(L)\le-2L
```

since $`\rho(x)\ge1/2`$ on the target. Take $`q(z)=\prod_\ell(1-\kappa z e^{-y_\ell})`$ and $`p=(1-q)/z`$, a polynomial. The error is at most $`2\kappa e^{-2L}<1/6`$. The degree is at most $`O(L^{12}\exp((1/2-\theta c_C)L))`$, which proves the assertion.
