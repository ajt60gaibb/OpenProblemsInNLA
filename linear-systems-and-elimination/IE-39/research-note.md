# IE-39 — Matching bounds for exceptional singular values

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`1<\alpha<2`$, $`0<\varepsilon<1`$, $`m=\lceil(n+1)^\alpha\rceil`$, $`\gamma=(n+1)^\alpha/m`$. Set $`g_k=(-1)^k\binom{\alpha}{k}`$ for $`k\ge0`$, zero otherwise. Let $`G=[g_{i-j+1}]_{i,j=1}^n`$, $`C`$ the circulant with first column $`(g_1,\ldots,g_{n-1},g_0)^T`$, and $`S_m`$ the lower shift. For $`A(H)=I_n\otimes(I_m-S_m)-\gamma H\otimes I_m`$, determine the sharp order in $`n`$ of the number of singular values of $`A(C)^{-1}A(G)`$ outside $`[1-\varepsilon,1+\varepsilon]`$.

**Source.** Khan et al. (2026), Eq. (4.2), Theorem 4.3 and §7, constant coefficient backward Euler specialization. [*Structure-preserving preconditioning of discrete space-fractional diffusion equations with variable coefficient and θ-Method*](https://arxiv.org/abs/2603.15122).

## Proposed solution

The count is $`\Theta_{\alpha,\varepsilon}(m)=\Theta_{\alpha,\varepsilon}(n^\alpha)`$. The singular values above $`1+\varepsilon`$ alone give the lower bound. We use the constant-coefficient specialization in the question, related to [Khan et al., (4.2), Theorem 4.3 and §7](https://arxiv.org/pdf/2603.15122).

**Periodizing time.** The coefficients satisfy $`g_0=1`$, $`g_1=-\alpha`$ and $`g_k>0`$ for $`k\ge2`$. Since $`g_{k+1}/g_k=1-(\alpha+1)/(k+1)`$ for $`k\ge2`$, we have $`g_k=O(k^{-1-\alpha})`$. The binomial series converges absolutely on the unit circle, with $`\sum g_k=0`$. Put $`t_n=\sum_{k\ge n}g_k`$ for $`n\ge2`$. The eigenvalues of $`C`$ are samples on the spatial Fourier grid of

```math
c_n(\theta)=\sum_{k=0}^{n-1}g_ke^{i(k-1)\theta},\qquad
\Re c_n(\theta)\le -t_n<0.
```

Replace $`S_m`$ by the cyclic shift and write $`\widetilde A(H)=A(H)+D`$, where the same $`D`$ has rank $`n`$ for both spatial matrices. Both $`A(C)`$ and $`\widetilde A(C)`$ are invertible by the real-part bound. For $`X=A(C)^{-1}A(G)`$ and the corresponding $`\widetilde X`$,

```math
X-\widetilde X=A(C)^{-1}D(\widetilde X-I).
```

Thus each one-sided singular value count changes by at most $`n=o(m)`$, by intersecting the subspace in the min-max principle with the kernel of the difference. The time Fourier transform makes $`\widetilde X`$ a direct sum over time frequencies $`\omega`$ of

```math
B_\omega=I+\gamma R_\omega(C-G),\qquad
R_\omega=((1-e^{i\omega})I-\gamma C)^{-1}.
```

**One resolvent column.** Use angles in $`[-\pi,\pi]`$. The infinite symbol $`c_\infty(\theta)=e^{-i\theta}(1-e^{i\theta})^\alpha`$ has argument $`-\alpha\pi/2-(1-\alpha/2)\theta`$ for positive angles, and conjugate values at negative angles. Hence $`-\Re c_\infty\gtrsim|\theta|^\alpha`$, with constants depending on $`\alpha`$. Since $`|c_n-c_\infty|\le t_n`$ and $`-\Re c_n\ge t_n`$, we get

```math
|c_n|\le |\theta|^\alpha+t_n\lesssim -\Re c_n,\qquad
|1-e^{i\omega}-\gamma c_n(\theta)|\asymp
|\omega|+|\theta|^\alpha+t_n .
```

Indeed, the real part of the denominator controls the last two terms since $`1/2\le\gamma\le1`$, then the triangle inequality controls $`|1-e^{i\omega}|`$. Every coordinate vector has Fourier coefficients of modulus $`1/\sqrt n`$. For $`\omega\ne0`$ this gives

```math
\begin{aligned}
\|R_\omega e_i\|_2^2
&\lesssim \frac1n\sum_\theta (|\omega|+|\theta|^\alpha)^{-2}\\
&\lesssim \frac{1}{n|\omega|^2}+
\int_0^\infty (|\omega|+x^\alpha)^{-2}\,dx
\lesssim |\omega|^{-2+1/\alpha}.
\end{aligned}
```

The integral scales by $`x=|\omega|^{1/\alpha}y`$, and the smallest nonzero frequency is $`2\pi/m\gtrsim n^{-\alpha}`$.

**Upper bound.** The entries of $`C-G`$ consist of the corner $`1-g_n`$ and $`k-1`$ wrapped copies of $`g_k`$ for $`2\le k< n`$, apart from zeros. Their absolute sum is bounded because $`\sum k|g_k|<\infty`$. Expanding into coordinate matrices therefore bounds the nuclear norm by

```math
\|B_\omega-I\|_*
\le\gamma\sum_{i,j}|(C-G)_{ij}|\,\|R_\omega e_i\|_2
\lesssim |\omega|^{-1+1/(2\alpha)}.
```

Truncating this perturbation at singular value $`\varepsilon`$ leaves an error of norm at most $`\varepsilon`$. The removed rank is at most $`\|B_\omega-I\|_*/\varepsilon`$ and bounds each one-sided count. The displayed power sums to $`O(m)`$ over nonzero frequencies. The zero block contributes at most $`n`$ values.

**Lower bound.** For fixed small $`\delta>0`$ and large $`n`$, we have $`t_n\le\delta^\alpha`$ and at least a constant times $`n\delta`$ spatial frequencies with $`|\theta|\le\delta`$. For $`|\omega|\le\delta^\alpha`$, retaining these frequencies in the squared column norm gives $`\|R_\omega e_n\|_2^2\gtrsim \delta^{1-2\alpha}`$. Since $`(C-G)e_1=(1-g_n)e_n`$,

```math
\|B_\omega e_1\|_2\ge
\gamma(1-g_n)\|R_\omega e_n\|_2-1>2
```

by choosing $`\delta`$ small and then $`n`$ large. A positive fraction of the time blocks thus contribute a singular value above $`1+\varepsilon`$. Undoing the rank-$`n`$ change preserves the asserted order.
