# RA-40 — Joint dependence on imbalance and accuracy for logistic loss

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Regression coresets  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The rare rows that control nearly separable directions may also need fine numerical resolution. A joint bound would clarify which features of the design drive the storage cost of logistic regression.

## Problem statement

For a signed design $`X\in\mathbb R^{n\times d}`$ with $`O(\log n)`$-bit entries and $`\sup_{Xb\ne0}\|(Xb)_+\|_1/\|(Xb)_-\|_1\le\mu`$, determine up to logarithms the worst-case bits to approximate $`\sum_i\log(1+\exp(x_i^\top b))`$ within $`1\pm\varepsilon`$ simultaneously for every $`b`$, with probability $`2/3`$, as a function of $`n,d,\mu,\varepsilon`$.

## Relevance

The issue is how much storing whole design rows costs compared with arbitrary compression.

## References and status check

Dexter, Drineas & Khanna (2024), §5. [arXiv 2412.02639](https://arxiv.org/abs/2412.02639).

**Editorial formulation.** Lower bounds of order $`d/\varepsilon^2`$ at bounded imbalance and $`d\mu`$ at fixed accuracy leave the joint dependence and the cost per row unresolved, subject to input-size saturation.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Simultaneous sketches of logistic loss

The notes propose low-dimensional bounds for rational entries with numerator and denominator polynomially bounded in $`n`$. Put $`P=\log(en)`$, $`h(u)=\log(1+e^u)`$, $`L(b)=\sum_i h(x_i^\top b)`$ and $`f(b)=\sum_i(x_i^\top b)_+`$. Then

```math
L(b)=f(b)+\sum_i h(-|x_i^\top b|),\qquad L(b)\ge\log 2
```

by finite imbalance. For $`d=1`$ store the positive and negative totals to relative error $`\varepsilon/4`$ and the zero count. In each dyadic magnitude bin $`[a,2a)`$ write $`|x_i|=a(3/2+y_i)`$, $`|y_i|\le1/2`$. The function $`h(-v(1+2y/3))`$ is uniformly bounded and holomorphic on $`|y|\le1`$ for real $`v\ge0`$. For $`v\ge1`$ the exponential has modulus at most $`e^{-1/3}`$, while for $`v<1`$ its argument has magnitude below $`2/3`$. Taylor approximation to degree $`J=O(P+\log(1/\varepsilon))`$ costs $`O(2^{-J})`$ per row. Quantizing each bin's power sums to absolute error $`c\varepsilon/(P(J+1))`$ gives an upper bound $`O(\min\{nP,P(P+\log(1/\varepsilon))^2\})`$ bits. The proposed converse encodes bits by choosing opposite pairs or two zero rows and uses a squared Fejér kernel to isolate a differing moment of degree $`O(\sqrt s)`$ for $`s`$ bits.

For $`d=2`$ the proposed order is $`\widetilde\Theta(\min\{n,\varepsilon^{-1/2}\})`$ for $`0<\varepsilon\le1/2`$. Write a nonzero query as $`e^r a(z)`$ with $`a(z)`$ on a side of the unit square in the max norm. For full rank and $`\varepsilon\ge n^{-2}`$ the piecewise linear function $`f(a(z))`$ has inverse-polynomial minimum by checking its rational breakpoints. Thus small radii can use $`n\log2`$ and large radii linear extrapolation. On the remaining $`|r|=O(P)`$ the notes interpolate at $`O(P)`$ Chebyshev nodes per interval of length $`O(1/P)`$. For fixed radius the angular loss $`g(z)`$ is convex. On a monotone piece of length $`l`$ where $`g\asymp H`$ and $`|g'|\asymp Q`$, one has $`lQ=O(H)`$. Combining cuts into $`K`$ equal lengths with cuts into $`K`$ equal derivative ranges bounds the chord error by $`O(H/K^2)`$. This is the source of the square-root dependence on accuracy.

For the lower bound take $`m\le\min(n/4,1/(4\sqrt\varepsilon))`$, $`c_i=(i-1/2)/m`$ and $`a=1/(4m)`$. Choose $`(u,v)=(c_i,c_i)`$ or $`(c_i-a,c_i+a)`$ and include $`\pm4m(1,-u),\pm4m(1,-v)`$ per bit. At $`(c_i,1)`$ the quantity $`f/(4m)`$ is at most $`2m`$, and only bit $`i`$ matters, with gap $`2a>4m\varepsilon`$. The separation persists for logistic loss along sufficiently long rays. Thus a simultaneous record must distinguish the bit strings. Extending these arguments beyond dimension two remains open here, particularly the uniform constants when $`d`$ grows with $`n`$.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-40 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
