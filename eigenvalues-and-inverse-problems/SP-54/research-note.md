# SP-54 — Minimax recovery under arbitrary low-rank corruption

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Fix $`\alpha>0`$. Let $`a(x,t)=\sum_{k\in\mathbb Z}a_k(x)e^{ikt}`$ with $`\|a_k\|_{C^1[0,1]}\le(1+|k|)^{-1-\alpha}`$. Given the full matrix $`A_{ij}=a_{i-j}(i/n)+R_{ij}`$, $`1\le i,j\le n`$, where $`\mathrm{rank}(R)\le r=o(n)`$ and its norm is unrestricted, determine the minimax $`L^2([0,1]\times[-\pi,\pi])`$ error for recovering $`a`$ as a function of $`n,r,\alpha`$.

**Source.** Sarathkumar and Serra-Capizzano (2024), §5, and Serra-Capizzano (2025), RP 2–3, editorial minimax formulation. [paper](https://www.sciencedirect.com/science/article/pii/S0024379524001149).

## Proposed solution

Write $`S_n(a)_{ij}=a_{i-j}(i/n)`$. The deterministic minimax error, up to constants depending only on $`\alpha`$, is

```math
n^{-1}+\left(\frac{r+1}{n}\right)^{1/2+\min(\alpha,1)}.
```

This is an information bound allowing arbitrary recovery maps.

**Upper bound.** Return any candidate consistent with the observation. Half the difference of two candidates is again admissible and its sample $`B=S_n(a)`$ has rank $`s\le2r`$, so it suffices to bound such a difference. Write $`m_k=1+|k|`$, $`w_k=m_k^{-1-\alpha}`$ and $`\delta=(s+1)/n\le1`$ for large $`n`$.

For fixed $`\beta>1/2`$ maximize $`m_{i-j}^\beta |B_{ij}|`$, obtaining $`M=m^\beta A`$ on offset $`k`$ with $`m=m_k`$ and entry modulus $`A>0`$ (zero samples need no estimate). We claim

```math
M\le m^{\beta-1-\alpha},\qquad M\lesssim_\beta\delta\,m^{\beta-\alpha}.
```

The first bound is immediate and implies the second for $`m>n/2`$. Otherwise at least $`n/2`$ rows on this offset are valid. Since $`|a'_k|\le w_k`$ and $`A\le w_k`$, proceeding from the maximum along the longer side yields at least a constant times $`nA/w_k`$ consecutive entries with modulus at least $`A/2`$. Choose rows spaced by $`4m`$ and the matching columns on offset $`k`$, getting a square submatrix $`D`$ of order $`L\gtrsim nA/(m w_k)`$. Its off-diagonal entries satisfy $`|D_{jl}|\lesssim_\beta A|j-l|^{-\beta}`$ by maximality, since the offsets are $`k\pm4m(j-l)`$. Thus $`\|D\|_F^2\lesssim_\beta LA^2`$. Correcting diagonal phases by a unitary $`U`$ gives

```math
LA/2\le|\mathop{\mathrm{tr}}\nolimits (UD)|\le\sqrt{s}\,\|D\|_F.
```

Hence $`L\lesssim_\beta s`$, proving the second estimate.

For $`\alpha>1`$ use $`\beta=\alpha`$ to get $`|B_{ij}|\lesssim\delta m_{i-j}^{-\alpha}`$. Absolute row and column sums are $`O(\delta)`$, so $`\|B\|_F^2/n\le(s/n)\|B\|_{\rm op}^2\lesssim\delta^3`$. For $`\alpha<1`$ take $`\max(1/2,\alpha)<\beta<1`$. Splitting the two bounds at $`m=\delta^{-1}`$ yields $`M\lesssim\delta^{1+\alpha-\beta}`$. Absolute row and column sums are at most a constant times

```math
\delta^{1+\alpha-\beta}\sum_{l\le\delta^{-1}}l^{-\beta}
+\sum_{l>\delta^{-1}}l^{-1-\alpha}=O(\delta^\alpha),
```

so $`\|B\|_F^2/n\lesssim\delta^{1+2\alpha}`$.

**The critical exponent.** For $`\alpha=\beta=1`$ we have $`|B_{ij}|\lesssim\delta/m_{i-j}`$. Let $`P`$ project onto the row space, $`B=BP`$, $`p_j=P_{jj}`$, and $`h_i`$ be the row norms. Then $`|B_{ij}|\le h_i\sqrt{p_j}`$ and $`\sum_jp_j=s`$. Extend $`p`$ by zero on the integers and put $`q_i=(\mathcal M(p^{3/4})(i))^{2/3}`$ using the centered discrete Hardy–Littlewood maximal operator. Its strong $`(4/3,4/3)`$ inequality gives $`\sum_iq_i^2\lesssim s`$, and $`0\le q_i\le1`$.

On each dyadic band $`l\le m_{i-j}<2l`$, bound a half power by the offset estimate and the remaining power by projection. This gives

```math
\sum_{\rm band}|B_{ij}|^2
\lesssim(\delta/l)^{1/2}h_i^{3/2}\sum_{|i-j|\le2l}p_j^{3/4}
\lesssim\delta^{1/2}l^{1/2}h_i^{3/2}q_i^{3/2}.
```

The offset estimate alone gives $`O(\delta^2/l)`$. Sum the first bound through $`l\le q_i^{-2}`$ and the second thereafter. When $`q_i=0`$ the row vanishes. Otherwise

```math
h_i^2\lesssim(\delta q_i)^{1/2}h_i^{3/2}+(\delta q_i)^2,
```

so $`h_i\lesssim\delta q_i`$ and $`\|B\|_F^2/n\lesssim\delta^3`$.

**Unsampled portions.** For $`m=m_k\le n/2`$ interpolate between valid samples by the nearest value and the derivative bound. Each unsampled end has length at most $`m/n`$. On it average the squared bounds from the nearest $`m`$ valid samples, each within $`2m/n`$. Thus

```math
\int_0^1 |a_k|^2\lesssim n^{-1}\sum_{i-j=k}|B_{ij}|^2+w_k^2/n^2+(m/n)^3 w_k^2.
```

For $`m>n/2`$ use $`w_k^2`$. Parseval gives

```math
\|a\|_2^2\lesssim_\alpha \|B\|_F^2/n+n^{-2}
+n^{-3}\sum_{m\le n/2}m^{1-2\alpha}+n^{-1-2\alpha}.
```

This proves the upper bound, including $`\alpha=1`$ where $`n^{-3}\log n=O(n^{-2})`$.

**Matching examples.** Each symbol below has sample rank at most $`r`$ and can yield zero observation by cancellation. Its norm divided by two is therefore a lower bound. Use sufficiently small positive constants throughout.

On the zeroth coefficient alone, $`cn^{-1}\sin(2\pi nx)`$ gives order $`n^{-1}`$. For $`r\ge1`$, $`c(r/n)\psi(nx/r)`$ for a fixed nonzero smooth bump supported in $`(0,1)`$ gives order $`(r/n)^{3/2}`$ with at most $`r`$ nonzero diagonal entries. For $`r=0`$, setting $`a_k=w_k`$ only on $`n\le|k|\le2n`$ gives order $`n^{-1/2-\alpha}`$ and zero samples.

Finally for $`r\ge1`$ fix a positive integer $`q`$ with $`2q\ge1+\alpha`$, set $`m=\lfloor(r-1)/(2q)\rfloor+1`$ and use only $`|k|< n`$ with

```math
a_k=c_\alpha(m/n)^{1+\alpha}
\left|m^{-1}\sum_{h=0}^{m-1}e^{\pi i h k/n}\right|^{2q}.
```

The mean has modulus at most $`\min(1,n/(m|k|))`$ for nonzero $`k`$, giving admissibility. On sampled offsets expansion uses at most $`2q(m-1)+1\le r`$ frequencies, each giving a rank-one Toeplitz matrix. For $`|k|\le n/(4m)`$ the mean has real part at least $`1/\sqrt2`$, giving norm at least a constant times $`(m/n)^{1/2+\alpha}\asymp_\alpha(r/n)^{1/2+\alpha}`$. Together the examples give the asserted rate.
