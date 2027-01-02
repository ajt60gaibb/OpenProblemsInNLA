# MF-38 — A finite-precision bound for the squared inverse

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

## Relationship to the follow-up

The original note proposes $`C=8`$ against $`\mathcal K_{k-1}(A,b)`$ with additive error $`C_0u(n+k+2)^6\|b\|_2`$ for sufficiently small $`u(n+k+2)^6`$. Its compression bounds the spectrum of the stored tridiagonal, and it transfers a product of $`k-1`$ linear factors.

[Nima Sahraneshinsamani’s follow-up](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/569) proposes a comparison with the larger space $`\mathcal K_k(A,b)`$ and a different rounding term. The extra degree introduces two last-column terms in the transfer step.

## Original note

**Question.** Let $`A`$ be SPD with spectrum in $`[1,2]`$. Compute $`k\ge2`$ steps of textbook three-term Lanczos in binary round-to-nearest with unit roundoff $`u`$ and no reorthogonalization, assuming representable data, sequential sums, no breakdown and unbounded exponents. For the stored $`\widehat Q_k,\widehat T_k`$, can $`\|A^{-2}b-\|b\|_2\widehat Q_k\widehat T_k^{-2}e_1\|_2`$ be bounded by $`C\min_{y\in\mathcal K_{k-1}(A,b)}\|A^{-2}b-y\|_2+u\mathop{\mathrm{poly}}\nolimits(n,k)\|b\|_2`$ for absolute $`C`$ and a fixed polynomial, whenever $`u\mathop{\mathrm{poly}}\nolimits(n,k)\le 1/10`$? Evaluate the final projected expression exactly.

**Source.** Amsel et al. (2024 revision), Thm. 4 and §5, finite precision paragraph. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

## Proposed solution

**Answer.** One may take $`C=8`$ and $`P(n,k)=C_0(n+k+2)^6`$ with a sufficiently large absolute $`C_0`$. The last projected expression is evaluated exactly. We give the rounding argument explicitly. For background on the Paige identity and the spectrum of the computed tridiagonal see [Chen](https://arxiv.org/abs/2608.21268).

Write $`m=n+k+2`$, $`b_0=b/\|b\|`$, $`T=\widehat T_k`$ and $`L=1+\|T\|`$. All norms are Euclidean or spectral and all implicit constants are absolute. Assume $`um^6`$ sufficiently small. Let $`q_i`$ be the stored columns normalized exactly for analysis, $`Q=[q_1,\ldots,q_k]`$, $`q_0=0`$. Denote the diagonal by $`\alpha_i`$ and the subdiagonal by $`\beta_i=T_{i,i-1}`$, with $`\beta_1=0`$.

**Local errors.** The computed recurrence satisfies

```math
\begin{aligned}
AQ&=QT+h e_k^T+E,\quad E e_k=0,\qquad
h=Aq_k-\beta_k q_{k-1}-\alpha_k q_k,\\
\|E e_i\|&=O(m^2uL),\qquad
\alpha_i=q_i^T(Aq_i-\theta_i\beta_i q_{i-1})+O(m^2uL),\\
\|q_1-b_0\|&=O(mu),\qquad \|Q-\widehat Q_k\|=O(m^2u),
\end{aligned}
```

where $`\theta_i=1`$ if the previous term was subtracted before the inner product and $`0`$ otherwise. Indeed each summand of a sequential dot product acquires at most $`2n`$ relative error factors, giving absolute error $`O(nu)\|x\|\|y\|`$. A nonzero norm has relative error $`O(nu)`$ and normalization gives length $`1+O(nu)`$. The rowwise matrix product errors combine to $`O(nu)\|A\|_F=O(m^2u)`$. Remaining vector operations cost $`O(uL)`$, since every stored coefficient is bounded by $`L`$. Multiplying a stored next column back by its computed norm recovers the unnormalized vector within $`O(uL)`$ even for a tiny subdiagonal. The analytical column rescaling costs $`O(muL)`$ locally.

Taking inner products with $`q_i`$ gives $`|\beta_{i+1}q_i^Tq_{i+1}|\le|\beta_iq_{i-1}^Tq_i|+O(m^2uL)`$ for $`i< k`$. Thus these products and $`|q_k^Th|`$ are $`O(m^3uL)`$. Put $`Q^TQ=I+R+R^T`$ with $`R`$ strictly upper triangular, and $`g=Q^Th`$. Then

```math
TR-RT=g e_k^T+F,\qquad \|F\|=O(m^4uL).
```

Indeed symmetry gives $`TQ^TQ-Q^TQT=g e_k^T-e_k g^T+Q^T E-E^TQ`$. Its strictly upper part receives no contribution from the commutator with $`R^T`$. The commutator with $`R`$ is upper triangular with diagonal differences of the adjacent products just bounded. Taking triangular parts in Frobenius norm and using $`\|Q\|\le\sqrt k`$ proves the estimate.

**Spectral control.** Put $`S=(I+R)^{-1}`$, $`W=I-S`$ and $`V=QS`$. Direct multiplication gives $`V^TV+W^TW=I`$, so $`\|V\|,\|W\|\le1`$, $`\|S\|\le2`$ and $`W^k=0`$. Since $`e_k^TS=e_k^T`$ and $`TS-ST=-S(TR-RT)S`$,

```math
AV=VT+(h-Vg)e_k^T+ES-VFS,\qquad
TW=WT+Sg e_k^T+SFS .
```

Premultiply by $`V^T,W^T`$ and add. The last-column coefficient is $`\big(S^T-I+W^T(W+S)\big)g=0`$. Hence

```math
T=V^TAV+W^TTW+O(m^4uL)
 =\sum_{j=0}^{k-1}(W^j)^TV^TAVW^j+O(m^5uL).
```

The corresponding sum with $`A`$ replaced by $`I`$ telescopes to $`I`$. Therefore $`\|T\|\le2+O(m^5u)(1+\|T\|)`$, which implies $`L\le4`$. The same sum confines the spectrum of $`T`$ to $`[1-\eta,2+\eta]`$ with $`\eta=O(m^5u)`$. Centering both operators at $`3/2`$ now gives

```math
\|h\|\le\tfrac12+\|[q_{k-1},q_k]\|\,\|(T-\tfrac32 I)e_k\|
\le(1+\sqrt2)/2+O(m^5u).
```

**Transfer of a product.** For arbitrary $`\rho_j\in[1,2]`$ put $`s(x)=\prod_{j=1}^{k-1}(1-x/\rho_j)`$ and $`v=s(T)e_1`$. Let $`v_j`$ use just the first $`j`$ factors, with $`v_0=e_1`$. For $`j\le k-2`$ tridiagonality gives $`e_k^Tv_j=0`$. Thus for $`\rho=\rho_{j+1}`$,

```math
\begin{aligned}
Qv_{j+1}&=(I-A/\rho)Qv_j+Ev_j/\rho,\\
Rv_{j+1}&=(I-T/\rho)Rv_j+Fv_j/\rho .
\end{aligned}
```

All partial products have norm at most one on $`A`$ and at most $`(1+\eta)^k\le2`$ on $`T`$. Summing errors and using $`Re_1=0`$ gives $`\|Qv-s(A)b_0\|=O(m^4u)`$ and $`\|Rv\|=O(m^5u)`$. From $`\|Qv\|^2\ge\|v\|^2-2\|v\|\|Rv\|`$ we obtain

```math
\|v\|\le\|Qv\|+2\|Rv\|\le\|s(A)b_0\|+O(m^5u).
```

**Choice of roots.** Let $`\delta=\min_{\deg p\le k-2}\|(A^{-2}-p(A))b_0\|\le1`$. A minimizing polynomial can be chosen so that

```math
r(x)=1-x^2p(x)=(1+cx)s(x),\qquad c=\sum_j\rho_j^{-1}.
```

If the spectral measure $`\mu`$ of $`b_0`$ has at most $`k-1`$ support points, include them all among the roots and repeat as needed. The right side has constant term one and zero linear term, so this defines a polynomial attaining zero error. Otherwise optimality gives $`\int r(x)\ell(x)x^{-2}\,d\mu(x)=0`$ for all $`\deg\ell\le k-2`$. The polynomial $`r`$ cannot vanish on the entire support, since a degree at most $`k`$ polynomial with $`k`$ positive roots and constant one has nonzero derivative at zero. Its nonzero values on the ordered support must change sign at least $`k-1`$ times, or placing a root of $`\ell`$ in each sign-change interval contradicts orthogonality. Extract those $`k-1`$ roots from $`r`$. The constant and linear terms determine the remaining factor as claimed. Consequently $`\|s(A)b_0\|\le4\delta/(1+2c)`$.

**Last coordinate.** Both $`(1-s)/x`$ and $`p`$ have degree at most $`k-2`$. Their values at $`T`$ applied to $`e_1`$ have zero last coordinate. Thus

```math
a_1=e_k^TT^{-1}e_1=e_k^TT^{-1}v,\quad
a_2=e_k^TT^{-2}e_1=e_k^T(T^{-2}+cT^{-1})v .
```

Since $`1/2\le c\le k-1`$, the spectral and transfer estimates give

```math
|a_1|+|a_2|\le(2+c)(1+O(m^5u))
\left(\frac{4\delta}{1+2c}+O(m^5u)\right)\le5\delta+O(m^6u).
```

Applying the recurrence twice yields

```math
A^2QT^{-2}e_1=q_1+ha_1+Aha_2+ET^{-1}e_1+AET^{-2}e_1 .
```

Multiply by $`A^{-2}`$ and restore the stored columns. The error for the normalized input is at most $`5(1+\sqrt2)\delta/2+O(m^6u)`$. Its leading coefficient is below eight. Multiplication by $`\|b\|`$ and a single sufficiently large choice of $`C_0`$ give the assertion.
