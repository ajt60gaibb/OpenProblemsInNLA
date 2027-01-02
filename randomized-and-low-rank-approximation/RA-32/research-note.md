# RA-32 — A structured fit for indefinite Toeplitz matrices

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For $`1\le k\le n`$ and every real symmetric Toeplitz matrix $`T`$ of order $`n`$, including indefinite matrices, does there exist a real symmetric Toeplitz $`B`$ of rank $`\widetilde O(k\log(2/\delta)/\varepsilon)`$ with $`\|T-B\|_F\le(1+\varepsilon)\|T-T_k\|_F+\delta\|T\|_F`$ for $`0<\delta,\varepsilon<1/2`$, where $`T_k`$ is the ordinary truncated SVD?

**Source.** Kapralov et al. (2022), §5, Question 4, modeled on Thm. 2. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

## Proposed solution

**Reduction and scales.** Reverse the columns to form the Hankel matrix $`H_{ij}=h_{i+j}`$, $`0\le i,j< n`$. This preserves singular values. Write $`D=\|H-H_k\|_F`$ and $`F=\|H\|_F`$. We construct a complex Hankel fit. Reversing columns back, taking the real part and symmetrizing cannot increase the error to $`T`$ and multiply rank by at most four.

Put $`N=2n-2`$ and $`w(s)=1+\min(s,N-s)`$ on $`[0,N]`$, so $`w(s)`$ counts pairs summing to an integer $`s`$. Split each index axis at $`(n-1)/2`$, assigning a central integer to the left. On each half group indices by the dyadic interval $`[2^a,2^{a+1})`$ containing $`1+\min(i,n-1-i)`$. Extend each group by a half unit at each end to a real interval. Let $`K\le2(1+\log_2 n)`$ be the number of groups. In a rectangle $`I\times J`$ let $`W`$ be the maximum $`w(i+j)`$ over its integer points. Both side lengths are at most $`W`$ and

```math
 w(i+j)\le W\le3w(i+j).
```

Indeed on the same half the weight is the sum of the two endpoint distances, each counting its endpoint, minus one. On opposite halves it is at least $`n/2`$.

Take $`\eta=\varepsilon/(10^5K)`$, $`m=\lceil100\log_2(2n/\delta)\rceil`$ and $`L=\lceil10/\eta\rceil`$. Assume $`n>C_*m/\eta`$ for a sufficiently large absolute constant dominating subsequent constants. Otherwise the original matrix fits the claimed rank budget. Let $`\psi`$ be the convolution of $`m+2`$ uniform probability densities on $`[-1/(m+2),1/(m+2)]`$ and $`\psi_a(t)=\psi(t/a)/a`$. Smoothing a function bounded by one with $`\psi_a`$ gives a $`C^m`$ function whose derivatives of orders $`j\le m`$ are bounded by $`((m+2)/a)^j`$, by differentiating distinct factors as signed measures. The smoothing radius is $`a`$.

**Frequency selection.** On each rectangle remove $`2\eta W`$ at each end of $`I`$ and smooth the remaining indicator with $`\psi_{\eta W}`$ to obtain $`u`$, using zero for an empty interval. Define $`v`$ similarly on $`J`$. These weights lie in $`[0,1]`$, are supported inside their intervals and equal one at distances at least $`3\eta W`$ from both ends. Let $`\mathcal G`$ denote the union of these interior integer rectangles.

Put $`R=8W`$, embed indices modulo $`R`$ without collisions on each axis and zero pad. The unitary two-dimensional Fourier transform of the weighted rectangle is

```math
 A_{ab}=\frac1R\sum_{i,j}u(i)v(j)h_{i+j}
 e^{-2\pi\mathrm i(ai+bj)/R}.
```

For fixed $`s=i+j`$ the inner sum, up to phase, uses frequency $`a-b`$ of $`u(i)v(s-i)`$. Taking $`m`$ backward differences multiplies the coefficient in magnitude by $`|1-e^{2\pi\mathrm i(a-b)/R}|^m`$. Each difference is bounded by the derivative bound $`(Cm/(\eta W))^m`$ by repeated integration, with at most $`n+m+1`$ nonzero terms. Since the multiplier base is at least $`4d_R(a,b)/R`$ for cyclic distance $`d_R`$, off the diagonal

```math
 |A_{ab}|\le8n^2 F\left(\frac{Cm}{\eta d_R(a,b)}\right)^m.
```

Zero entries at distances greater than $`p=\lceil C_1m/\eta\rceil`$, with $`C_1\ge2C`$, obtaining $`A'`$. As $`K\le n`$ and $`R\le8n`$, the combined Frobenius error over all rectangles is at most $`64n^4 2^{-m} F\le\delta F/16`$.

Partition frequency rows into consecutive groups of $`p`$, shortening the last as needed. Each group's column support lies in its cyclic enlargement by $`p`$ on either side. Color groups so those of one color have disjoint enlargements. A constant number of colors suffices since intersecting enlargements have starting points within cyclic distance $`3p`$ and all but one gap equal $`p`$. Each color is block diagonal up to permutations. Retain the $`k`$ groups of largest Frobenius norm per color, or all if fewer, obtaining $`\widehat A`$. The retained squared norm is at least the sum of the largest $`k`$ squared singular values of that color, since these come from at most $`k`$ blocks.

For comparison apply the same weighting, padding and transform to one fixed global best fit $`H_k`$ to obtain $`Y`$ per rectangle, without band truncation. Its restriction to each color has rank at most $`k`$. Thus

```math
 \sum_{I,J}\|A'-\widehat A\|_F^2\le\sum_{I,J}\|A'-Y\|_F^2,
 \qquad \sum_{I,J}\|A-Y\|_F^2\le D^2 ,
```

the latter by disjointness and weights at most one. Invert each $`\widehat A`$ and restrict to its rectangle, giving $`Z`$. Triangle inequalities in the direct sum of rectangles yield

```math
 \left(\sum_{(i,j)\in\mathcal G}|H_{ij}-Z_{ij}|^2\right)^{1/2}
 \le D+\delta F/8 .
```

**Smooth averaging on antidiagonals.** On $`[L-1,N+1-L]`$ place knots by increasing $`w(s)`$ from $`L`$ to $`n`$ on the left in factors $`1+\eta`$, shortening the last step, then reflecting to the right. Adjacent knots $`a< b`$ have gap at most $`\eta w(a)`$. There are at most $`2n`$ knots since $`L\eta\ge10`$. With $`\Phi`$ the cumulative distribution of $`\psi`$ define

```math
 S_a(s)=\Phi\left(\frac{s-a}{\eta w(a)}\right),\quad
 \chi_B=S_a-S_b\quad(B=(a,b)),\quad
 \chi_e=1-S_{L-1}+S_{N+1-L}.
```

These give a nonnegative partition of unity on $`[0,N]`$, since $`(s-a)/w(a)`$ is nonincreasing in $`a`$ there. The edge term is supported within $`2L`$ of the endpoints. With $`w_0=w(a)`$, each $`\chi_B`$ has support in $`|s-a|\le4\eta w_0`$ and derivatives through order $`m`$ bounded by $`2(Cm/(\eta w_0))^j`$ at order $`j`$.

Let $`\Gamma`$ be the at most $`K+1`$ group endpoints, including $`-1/2,n-1/2`$. To define $`g_B`$, smooth the indicator of the set below with $`\psi_{\eta w_0}`$ and divide by its sum over integers.

```math
 0\le i,a-i\le n-1,\qquad
 \min(\mathrm{dist}(i,\Gamma),\mathrm{dist}(a-i,\Gamma))\ge20\eta w_0 .
```

Where $`\chi_B(s)g_B(i)\ne0`$, both $`i`$ and $`s-i`$ remain in range and at least $`15\eta w_0`$ from the endpoints, allowing $`\eta w_0`$ for smoothing and $`4\eta w_0`$ for shifting. For integer pairs this exceeds $`3\eta W`$ by comparability, hence the pairs lie in $`\mathcal G`$. The unsmoothed feasible range before excluding endpoint neighborhoods has length $`w_0-1`$. At distance at least $`21\eta w_0`$ from both sets of endpoints in that range the smoothed indicator equals one. Its integer sum is at least

```math
 w_0-2-2(K+1)(42\eta w_0+2)\ge(1-\varepsilon/8)w(s)
```

whenever $`\chi_B(s)\ne0`$, since $`\eta w_0\ge10`$ and $`|w(s)-w_0|\le4\eta w_0`$. Thus $`\sum_i g_B(i)=1`$ and $`\sum_i g_B(i)^2\le1/((1-\varepsilon/8)w(s))`$. Derivative bounds of the same form as for $`\chi_B`$ hold. For integer $`s`$ define

```math
 \widetilde h_s=\chi_e(s)h_s+\sum_B\chi_B(s)\sum_{i+j=s}g_B(i)Z_{ij}.
```

Each active average would reproduce $`h_s`$ on the original matrix. By convexity followed by Cauchy–Schwarz,

```math
 \sum_s w(s)|h_s-\widetilde h_s|^2
 \le\frac{1}{1-\varepsilon/8}\sum_{(i,j)\in\mathcal G}|H_{ij}-Z_{ij}|^2 .
```

The edge term alone has Hankel rank at most $`4L+2`$ by its support.

**One polynomial for each retained group.** In a rectangle let $`G`$ be a retained frequency group starting at $`a_0`$. Its inverse transform contributes $`\sum_{a\in G}e^{2\pi\mathrm i ai/R}b_{a,j}`$ with $`b_{a,j}=R^{-1}\sum_b\widehat A_{ab}e^{2\pi\mathrm i bj/R}`$ and $`|b_{a,j}|\le F`$. Write $`g_{B,I}`$ for $`g_B`$ restricted to $`I`$ and extended by zero, smooth because it already vanishes near group endpoints. In the average this entire group's contribution is $`e^{2\pi\mathrm i a_0s/R}V(s)`$, with smooth extension

```math
 V(s)=\sum_B\chi_B(s)\sum_{j\in J\cap\mathbb Z}\sum_{a\in G}
 g_{B,I}(s-j)b_{a,j}e^{2\pi\mathrm i(a-a_0)(s-j)/R}e^{-2\pi\mathrm i a_0j/R}.
```

On each summand's support $`w(s)`$ is comparable to $`W`$ by rounding $`s-j`$ to an integer of $`I`$, and so is $`w_0`$. Using $`|a-a_0|< p`$, $`R=8W`$ and the product rule gives, for $`0\le j\le m`$,

```math
 \|V^{(j)}\|_\infty\le A_0(Cm/(\eta W))^j,\qquad A_0=100n^4F,
```

since there are at most $`2n\cdot n\cdot8n`$ terms. Use $`y=N-s`$ if both groups are on the right, and $`y=s`$ otherwise. The support in this coordinate is in $`[0,4W]`$ by the endpoint distances, using $`W\ge n/2`$ for opposite halves. Denote the reoriented amplitude again by $`V`$.

Approximate this amplitude on $`y\ge0`$ by a polynomial in $`z=e^{-y/W}`$. Consider the even periodic function $`U(\theta)=V(W\varphi(\theta))`$, $`\varphi(\theta)=-\log((1+\cos\theta)/2)`$, setting it to zero near odd multiples of $`\pi`$. Where $`\varphi\le4`$, analyticity gives $`|\varphi^{(j)}|/j!\le C^j`$ for $`j\ge1`$. In the chain rule, bounding the coefficient of degree $`m`$ in the $`l`$th power of the increment of $`\varphi`$ by counting ordered compositions gives

```math
 \frac{\|U^{(m)}\|_\infty}{m!}
 \le A_0 C^m\sum_{l=1}^m
 \binom{m-1}{l-1}\frac{(Cm/\eta)^l}{l!}
 \le A_0(C'/\eta)^m .
```

Here $`\eta^{-l}\le\eta^{-m}`$ and $`\sum_l(Cm)^l/l!\le e^{Cm}`$. Integrating by parts bounds Fourier coefficient $`a\ne0`$ by $`A_0(C'm/(\eta |a|))^m`$. Truncation at $`q=\lceil C_2m/\eta\rceil< n`$, $`C_2\ge2C'`$, thus has uniform error at most $`2A_0 q\,2^{-m}/(m-1)\le2A_0 n\,2^{-m}`$. By evenness the truncation is a polynomial of degree at most $`q`$ in $`\cos\theta=2z-1`$. Restoring the phase, each monomial becomes a constant times a geometric sequence in $`s`$ for either orientation of $`y`$. Each contributes Hankel rank at most one.

**Summation.** There are $`O(kK^2)`$ retained groups and also at most $`8n^3`$ by counting all frequency rows. Their combined Frobenius approximation error is at most $`n\cdot8n^3\cdot2A_0n\,2^{-m}\le\delta F/4`$. The final error is therefore at most

```math
 (D+\delta F/8)/\sqrt{1-\varepsilon/8}+\delta F/4\le(1+\varepsilon)D+\delta F.
```

The rank before conversion back is at most $`4L+2+O(kK^2(q+1))=O((k/\varepsilon)\log^3(2n)\log(2n/\delta))`$. This is an existence result, with no assumption on spectral signs or separation.
