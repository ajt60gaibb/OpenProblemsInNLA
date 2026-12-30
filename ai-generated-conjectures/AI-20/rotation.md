# How much can an eigenbasis improve random pivoting?

[Back to AI-20](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

For a real positive definite matrix $`A`$, let $`F_k(A)`$ be the expected trace after $`k`$ steps starting at $`R=A`$. Each step chooses $`i`$ with probability $`R_{ii}/\mathop{\mathrm{tr}}\nolimits R`$ and updates $`R`$ to $`R-R_{:,i}R_{i,:}/R_{ii}`$. Write

```math
G_k=\sup_{n>k,\ D,\ U}\frac{F_k(D)}{F_k(UDU^T)},
```

where $`D`$ is positive diagonal of order $`n`$ and $`U`$ is real orthogonal. Write $`H_k=\sum_{j=1}^k 1/j`$. The following preliminary arguments give $`G_k\le1+H_k`$ and $`G_k\ge\log k-7\log\log k-O(1)`$. They leave the smaller-order deficit undetermined. All logarithms are natural.

## Why a logarithm suffices

Order the entries $`\lambda_1\ge\cdots\ge\lambda_n>0`$ of $`D`$ and set $`\tau=\sum_{i>k}\lambda_i`$. Every orientation has $`F_k(UDU^T)\ge\tau`$ since the algorithm subtracts a positive semidefinite matrix of rank at most $`k`$ bounded above by its input. For diagonal input, selecting pivots is equivalent to taking the first $`k`$ arrivals among independent exponential clocks $`T_i`$ with rates $`\lambda_i`$. This follows from the memoryless property.

Condition on the clocks of the top $`k`$ entries. Sort these times in *decreasing* order $`t_1\ge\cdots\ge t_k`$ with corresponding rates $`a_1,\ldots,a_k`$. The entry with time $`t_d`$ is missed if at least $`d`$ tail clocks ring by that time. Couple the tail clocks to the first arrivals of independent Poisson processes with their corresponding rates. The total number of events up to time $`t_d`$ then dominates the number of tail arrivals and has distribution $`\mathop{\mathrm{Pois}}\nolimits(\tau t_d)`$.

Set $`M_*=\max_{1\le i\le k}\lambda_iT_i`$, $`z_d=\tau t_d`$ and $`f_d(z)=\Pr(\mathop{\mathrm{Pois}}\nolimits(z)\ge d)/z`$. The conditional expected mass missed from the top $`k`$ is at most

```math
\sum_{d=1}^k a_d\Pr(\mathop{\mathrm{Pois}}\nolimits(z_d)\ge d)
\le M_*\tau\sum_{d=1}^k f_d(z_d).
```

The sum on the right is at most one. Indeed $`B_j(z)=\sum_{d=1}^j f_d(z)=\mathbb E\min(\mathop{\mathrm{Pois}}\nolimits(z),j)/z`$ is nonincreasing. The numerator vanishes at zero and its derivative is $`\Pr(\mathop{\mathrm{Pois}}\nolimits(z)< j)`$, which decreases. Thus

```math
\sum_{d=1}^k f_d(z_d)=B_k(z_k)+\sum_{d=1}^{k-1}\big[B_d(z_d)-B_d(z_{d+1})\big]\le B_k(z_k)\le1.
```

Since $`M_*`$ is the maximum of $`k`$ independent mean-one exponentials, $`\mathbb E M_*=H_k`$. Counting all the tail mass as potentially missed gives $`F_k(D)\le(1+H_k)\tau`$.

## A construction attaining the leading term

Take $`m`$ large, $`s=\log m`$, $`M=\lceil s^4\rceil`$, $`q=\lceil s^2\rceil`$, $`\varepsilon=1/q`$. Take $`m`$ blocks of order $`M`$, each with eigenvalues $`L,\ldots,L,1`$, and add $`q`$ scalar blocks $`\varepsilon`$. Take $`k=mM+1`$ pivots, leaving $`q-1`$ nonzero eigenvalues. Compare a diagonal input with a blockwise rotation making the eigenvector of eigenvalue one flat in each block. The rotated blocks are $`L I_M-(L-1)\mathbf1\mathbf1^T/M`$.

First send $`L\to\infty`$ with $`m`$ fixed. A rotated block with $`j`$ coordinates left has residual equal to the inverse of the corresponding principal submatrix of the inverse original block, by the Schur complement formula. Its eigenvalues are $`L`$ with multiplicity $`j-1`$ and $`[L^{-1}+(1-L^{-1})j/M]^{-1}`$ once. In particular the final scalar tends to $`M`$. On diagonal input the last scalar in each block tends in probability to one.

Here is a justification of the limiting reduction in expectation. Up to the removal of all eigenvalues $`L`$, each step hits an unfinished block with probability $`1-O(1/L)`$. In the diagonal case it hits an entry $`L`$ with the same probability. Each exceptional step consumes one bounded direction. There are only $`m+q`$ such directions, and $`k-m(M-1)=m+1`$ spare pivots. Leaving any eigenvalue $`L`$ therefore requires at least $`m+2`$ exceptional steps while a large eigenvalue remains. For fixed $`m`$, a union bound over their locations gives probability $`O(L^{-m-2})`$. The trace is at most $`O(L)`$, so these paths contribute $`o(1)`$. All paths on which the large eigenvalues have been removed have bounded final trace for fixed $`m`$. Thus the limiting problem is an exponential race with $`m`$ equal rates, either one or $`M`$, and $`q`$ rates $`\varepsilon`$, stopped with $`q-1`$ survivors.

### Diagonal input

At $`t=s-3\log s`$, let $`B`$ be the number of weak clocks already rung and $`C`$ the number of rate-one clocks still running. Then $`\mathbb E B=q(1-e^{-t/q})=s-3\log s-O(1)`$ by the second-order exponential bound and $`\mathbb E C=s^3`$. The variables are independent. With probability $`1-O(s^{-3})`$, $`C\ge q`$ by Chebyshev's inequality. On that event at least $`q`$ clocks remain, so by the stopping time there are at least $`(B-1)_+`$ rate-one survivors. The expected trace is at least $`(1-O(s^{-3}))(\mathbb E B-1)\ge s-3\log s-O(1)`$.

### Rotated input

Let $`T`$ be the latest of the $`m`$ rate-$`M`$ clocks. If $`B'`$ weak clocks ring by $`T`$, the number of rate-$`M`$ survivors at stopping is at most $`(B'-1)_+`$. Conditional on $`T`$, $`B'`$ is binomial with parameters $`q`$ and $`1-e^{-\varepsilon T}`$. Using $`(b-1)_+\le b(b-1)/2`$ gives

```math
\mathbb E[\text{surviving mass}]
\le q\varepsilon+\frac{M q^2\varepsilon^2}{2}\mathbb E T^2
=1+O(1/s^2).
```

Here $`\mathbb E T^2=(H_m^2+\sum_{j=1}^m j^{-2})/M^2`$ from exponential order statistics. Dividing the diagonal lower bound by this upper bound gives a ratio at least $`s-3\log s-O(1)`$.

### All large pivot counts

To realize any sufficiently large prescribed $`k`$, use $`m=\lfloor(k-1)/\lceil(\log k)^4\rceil\rfloor`$ and $`M=\lceil(\log k)^4\rceil`$. Append $`k-1-mM`$ scalar blocks of size $`L`$ to both matrices. These blocks are removed in the initial phase in the limit. The argument is unchanged since $`M\sim(\log m)^4`$ and $`\log m=\log k-4\log\log k+o(1)`$. The lower bound becomes $`\log k-7\log\log k-O(1)`$. Positive finite $`L`$ arbitrarily large suffices in the supremum.

The number of survivors grows in this construction. This proof leaves open how much of the $`7\log\log k`$ term is necessary.
