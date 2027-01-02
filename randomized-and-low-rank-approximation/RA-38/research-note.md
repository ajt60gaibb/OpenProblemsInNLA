# RA-38 — A sharp sparsity bound for one-sided subspace injection

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Suppose a random $`k\times n`$ matrix $`S`$ has $`\mathbb E S^\top S=I`$, $`k\le Kr`$ and at most $`s`$ nonzeros in each column. For every fixed $`n\times r`$ matrix $`U`$ with orthonormal columns, assume $`\Pr\{\sigma_{\min}(SU)\ge c\}\ge0.9`$. For fixed $`K\ge1`$ and $`c>0`$, is $`s=\Omega_{K,c}(\sqrt{\log r})`$ necessary in the worst ambient dimension?

**Source.** The question sharpens [Beretta et al., *Optimal Injectivity of the SparseStack*](https://arxiv.org/abs/2611.12867), Theorems 1.1 and 1.3. In the transposed convention they obtain an upper bound of order $`\sqrt{\log r}`$ and, under an overlap hypothesis, a lower bound of order $`\sqrt{\log r/\log\log r}`$. See also [Huang, Rudelson and Tikhomirov](https://arxiv.org/abs/2607.05384) for an earlier constant-sparsity obstruction with a structural hypothesis.

## Proposed solution

Yes. It suffices to take $`n\ge100r^2`$. We use only $`\mathbb E\|S\|_F^2\le n`$ and the guarantee for coordinate subspaces. We put no restriction on how the column supports overlap.

The proof looks for a column close to the span of the other sampled columns. Coordinates that often occur together are grouped before sampling. This keeps the cost of approximating a particular column small enough that many columns can be tried with the same random sample.

**A partition estimate.** On a finite probability space let each outcome $`x`$ carry a set $`D(x)`$ of at most $`s`$ symbols. Assume $`s\ge1`$. Partition each $`D(x)`$ into nonempty blocks, writing $`\mathcal A(x)`$ for the resulting family. Identical blocks at different outcomes have the same name. Write $`p_A`$ for the probability that block $`A`$ occurs and $`p_{AB}`$ for the probability that both occur. Omit blocks of zero probability. With natural logarithms define

```math
w(p)=W+\log_+\frac{s}{rp},\qquad
\phi(p)=p\sqrt{w(p)},\quad \phi(0)=0,\qquad W\ge64,
```

where $`\log_+t=\max(0,\log t)`$. Choose the partitions jointly to minimize $`\sum_A\phi(p_A)`$, a finite optimization. Write $`w_A=w(p_A)`$. We claim

```math
\sum_{A\ne B}\frac{p_{AB}^2}{p_Ap_B}\le C e^{-W}r. \tag{1}
```

Indeed, $`\phi`$ is subadditive since $`\phi(p)/p`$ decreases weakly, and integration of its derivative yields

```math
\phi(p)-\phi(p-u)\ge u\left(\sqrt{w(p)}-\frac1{2\sqrt W}\right)
\qquad(0\le u\le p).
```

Fix $`A`$ and a family of other blocks. Conditional on $`A`$ occurring, let $`F`$ be the random subfamily present, $`q_F`$ its probability mass and $`m=|F|`$. For one particular nonempty realization $`F`$, merge $`A`$ and these $`m`$ blocks wherever that realization occurs together with $`A`$. Each old block loses mass $`p_Aq_F`$. Even if the union is already used elsewhere, its added cost is at most $`\phi(p_Aq_F)`$. Minimality gives

```math
\sqrt{w_A}+\sum_{B\in F}\sqrt{w_B}-\frac{m+1}{2\sqrt W}
\le\sqrt{w_A+\log(1/q_F)} .
```

On squaring, the cross terms between the $`m+1`$ square roots are at least $`m\sqrt W`$ times their sum. Thus for $`m\ge1`$,

```math
\log(1/q_F)\ge \sum_{B\in F}w_B +m(m+1)(W-2).
```

This holds also for $`m=0`$. Choose the family by requiring $`p_{AB}>0`$ and $`t_{AB}=rp_Ap_B/(s p_{AB})\le T`$. Set $`v_B=p_{AB}/p_A`$ and $`d=\sum_Bv_B=\mathbb E m`$. All expectations in this paragraph are conditional on $`A`$ occurring. The entropy of $`F`$ is bounded by the sum of the entropies of its individual membership indicators. Since $`\log(1/v_B)\le\log T+w_B-W`$, we have

```math
\begin{aligned}
\sum_B v_Bw_B+(W-2)(d^2+d)
&\le H(F)\le \sum_B v_B(1+\log(1/v_B))\\
&\le \sum_B v_Bw_B+d(1+\log T-W).
\end{aligned}
```

Hence $`d=0`$ for $`T=e^W`$ and $`d\le\log T/(W-2)`$ for $`T\ge e^W`$. Summing $`v_B/t_{AB}`$ over successive intervals $`(2^j e^W,2^{j+1}e^W]`$ gives a bound of $`C e^{-W}`$ for each $`A`$. Multiply by $`rp_A/s`$ and sum over $`A`$, using $`\sum_Ap_A\le s`$, to obtain (1).

**Applying the estimate to columns.** Let $`\mu`$ be any finitely supported distribution on vectors in $`\mathbb R^k`$ with at most $`s`$ nonzeros and norm at most $`B_0=\sqrt{20}`$. Repeated values may be distinguished by their indices. We shall prove that for $`s\le a\sqrt{\log r}`$, with $`a=a(K,c)>0`$ sufficiently small, $`\lfloor r/3\rfloor`$ independent samples have minimum gain at most $`c/2`$ with probability at least $`0.99-o(1)`$. The minimum gain of a matrix $`M`$ means $`\inf_{\|z\|=1}\|Mz\|`$.

Choose small $`\delta,\xi>0`$ and then $`W`$ so that $`Ce^{-W}\le\xi`$ in (1). Round each coordinate towards zero to a multiple $`h\delta/\sqrt s`$ with $`h`$ integral. This changes the vector by at most $`\delta`$. Use the pairs (coordinate, nonzero signed integer $`h`$) as the symbols. For the singleton partition their probabilities $`p_{ih}`$ satisfy

```math
\sum_{i,h}p_{ih}\le s,\qquad
\sum_{i,h}p_{ih}h^2\le sB_0^2/\delta^2 .
```

Since $`p\log_+(s/(rp))\le ph^2+(s/r)e^{-h^2}`$ and $`k\le Kr`$, the singleton sum $`\sum p_{ih}w(p_{ih})`$ is $`O(s)`$. Cauchy–Schwarz and minimality give, for the chosen partition,

```math
\sum_Ap_A\sqrt{w_A}\le C_1s,\qquad
\sum_{A\ne B}\frac{p_{AB}^2}{p_Ap_B}\le \xi r. \tag{2}
```

**A common sample for frequent blocks.** Let $`P`$ be the orthogonal projection in $`L^2(\mu)`$ onto the span of all block indicators. Use the same letter for its integral kernel relative to $`\mu`$. Each rounded coordinate is a linear combination of these indicators, so $`\mathbb E_x\|x-\mathbb E_yP(x,y)y\|^2\le\delta^2`$, with $`x,y`$ independent of law $`\mu`$.

Let $`\mathcal L(x)`$ contain the blocks of $`x`$ with $`p_A\le s/(\xi r)`$ and put

```math
L(x,y)=\sum_{A\in\mathcal L(x)\cap\mathcal L(y)}p_A^{-1},
\qquad G=P-L .
```

If there are $`l`$ such blocks overall, then $`L`$ is the sum of $`l`$ outer products of normalized indicators. Hence $`PL=L`$ and $`\mathop{\mathrm{tr}}\nolimits L=l`$. At most $`\xi r`$ other blocks occur, so $`\mathop{\mathrm{rank}}\nolimits P\le l+\xi r`$. Expanding the trace and applying (2) yields

```math
\mathbb E_{x,y}G(x,y)^2=\mathop{\mathrm{rank}}\nolimits P-2l+\mathop{\mathrm{tr}}\nolimits(L^2)
\le2\xi r .
```

Take $`g=\lfloor r/32\rfloor`$ independent samples $`y_j`$ and set $`R(x)=g^{-1}\sum_j G(x,y_j)y_j`$, $`b(x)=\mathbb E_y L(x,y)y`$. The centered sampling error has mean zero, giving

```math
\mathbb E\|x-R(x)-b(x)\|^2\le\delta^2+2B_0^2\xi r/g .
```

Choose $`\delta,\xi`$ so that this is below $`10^{-5}(c/4)^2`$ for large $`r`$. By Markov's inequality, with probability at least $`0.99`$ this one sample gives error at most $`c/4`$ for a set of $`x`$ of mass at least $`0.9`$. Fix such a sample.

**Approximating the remaining term.** Independently draw a Poisson sample $`\mathcal Y`$ with intensity $`g\mu`$, counting multiplicities. Write $`\mathbb P`$ for its law. For blocks used in $`L`$, set $`q_A=C_2s/\sqrt{w_A}`$ and $`b_A=q_A/(gp_A)`$, with $`C_2`$ a large constant. Define

```math
\lambda_x(y)=1+\sum_{A\in\mathcal L(x)\cap\mathcal L(y)}b_A,
\qquad
T(x)=\frac1g\sum_{y\in\mathcal Y}\frac{L(x,y)}{\lambda_x(y)}y .
```

For the analysis at a fixed $`x`$, change the intensity to $`g\lambda_x(y)\,d\mu(y)`$ and denote the resulting law by $`\mathbb P_x`$. Under this law $`T(x)`$ has mean $`b(x)`$. Independent Poisson counts and weighted Cauchy–Schwarz give

```math
\mathbb E_{\mathbb P_x}\|T(x)-b(x)\|^2
\le\frac{B_0^2}{g}\mathbb E_y\frac{L(x,y)^2}{\lambda_x(y)}
\le B_0^2\sum_{A\in\mathcal L(x)}q_A^{-1}.
```

Indeed, the quotient inside the expectation is at most $`\sum_A 1/(p_A^2 b_A)`$ over shared blocks. Averaging in $`x`$ bounds the right side by $`B_0^2 C_1/C_2`$. Thus for large enough $`C_2`$, on a set of $`x`$ of mass at least $`0.9`$, the event $`A_x=\{\|T(x)-b(x)\|\le c/4\}`$ has $`\mathbb P_x`$-probability at least $`0.9`$.

The relative entropy of the changed law is $`D_x=g\mathbb E_y\Phi(\lambda_x(y)-1)`$, by the Poisson mass function, with $`\Phi(u)=(1+u)\log(1+u)-u`$. For $`u,v\ge0`$ we have $`\Phi(u)\le u\log(1+u)`$ and $`\Phi(u+v)\le\Phi(u)+\Phi(v)+uv`$ since $`\Phi''\le1`$. Averaging over $`x`$ gives

```math
\mathbb E_xD_x\le
\sum_Ap_A q_A\log(1+b_A)+
\frac1g\sum_{A\ne B}q_Aq_B\frac{p_{AB}^2}{p_Ap_B}
\le C_3s^2 .
```

Here the two blocks in the second sum must co-occur in both $`x`$ and $`y`$, and $`\log(1+b_A)\le C w_A`$ since $`g\ge r/64`$. Both sums are controlled by (2). On a set of mass at least $`0.9`$, $`D_x\le10C_3s^2`$. Intersecting all three good sets gives a set $`E`$ of mass at least $`1/2`$. On $`E`$ the binary entropy inequality

```math
D_x\ge \mathbb P_x(A_x)\log(1/\mathbb P(A_x))-\log2
```

gives $`\mathbb P(A_x)\ge p_*=\exp(-C_4s^2)`$.

**One Poisson sample works for many centers.** Under $`\mathbb P`$ the event $`A_x`$ uses only counts in $`N_x=\{y:L(x,y)>0\}`$. This relation is symmetric and $`\mu(N_x)\le s^2/(\xi r)`$. Replacing just the counts in $`N_x\cap N_z`$ for the second event by an independent copy makes $`A_x,A_z`$ independent. The probability that either copy has a point there is at most $`2g\mu(N_x\cap N_z)`$. Thus for $`Z=\int_E\mathbf1_{A_x}\,d\mu(x)`$,

```math
\mathbb E Z\ge p_*/2,\qquad
\mathop{\mathrm{Var}}\nolimits Z\le2g\mathbb E_y\mu(N_y)^2\le 2g s^4/(\xi r)^2 .
```

Choose $`a`$ so small that $`C_4a^2\le1/4`$. Then $`p_*\ge r^{-1/4}`$, and the variance is $`o(p_*^2)`$. With probability $`1-o(1)`$ we have $`Z\ge p_*/4`$. Another $`g`$ independent samples miss all successful centers with probability at most $`(1-p_*/4)^g=o(1)`$ on this event. A successful center satisfies $`\|x-R(x)-T(x)\|\le c/2`$. Its coefficient is one in this linear combination of sample positions, so normalization of the coefficients gives minimum gain at most $`c/2`$.

The two fixed samples and the Poisson sample together use at most $`\lfloor r/3\rfloor`$ positions with probability $`1-o(1)`$. To couple them to that many independent columns, draw the Poisson count first and allocate consecutive positions of an independent sequence. Unused positions receive coefficient zero. This proves the asserted sampling bound uniformly in $`\mu`$.

**Returning to the sketch.** With probability at least $`0.9`$, $`\|S\|_F^2\le10n`$, and at least half its columns have norm at most $`B_0`$. Freeze such an $`S`$. In $`r`$ uniform independent draws of column indices, at least $`\lfloor r/3\rfloor`$ columns are short with probability $`1-o(1)`$. Given their positions these short columns are independent draws from the uniform law on short indices. Thus, averaging over $`S`$, the probability of minimum gain at most $`c/2`$ is at least $`0.9(0.99-o(1))`$ if $`s\le a\sqrt{\log r}`$.

Yet the chance of any repeated index is at most $`r(r-1)/(2n)\le1/200`$. On distinct indices the original coordinate-subspace guarantee gives failure probability at most $`0.1`$, since the indices were sampled independently of $`S`$. The resulting upper bound $`0.1+1/200`$ contradicts the preceding lower bound. This proves the claim.
