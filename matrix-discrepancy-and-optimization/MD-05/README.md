# MD-05 — The sharp universal Spencer discrepancy constant

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Provenance:** source-stated extremal-value problem.  
**Status:** Partially resolved
**Last checked:** 2026-12-24

**Rating rationale:** Determining the best constant across all sign matrices and all orders is a longstanding extremal discrepancy barrier; it sharpens a central matrix-balancing theorem.


For each positive integer $`n`$, define

```math
d_n=\frac{1}{\sqrt n}
\max_{A\in\{-1,1\}^{n\times n}}
\min_{x\in\{-1,1\}^n}\|Ax\|_\infty.
```

Determine the exact value of

```math
C_*=\sup_{n\geq1}d_n.
```

Thus $`C_*`$ is the smallest real constant for which every square sign matrix $`A`$ admits a column signing $`x`$ with $`\|Ax\|_\infty\leq C_*\sqrt n`$.

The question concerns the sharp worst-case error in simultaneous signed sums. In matrix form it asks how far a square sign matrix can keep all sign vectors from the coordinate cube of radius $`C\sqrt n`$.

The source also poses $`\limsup_{n\to\infty}d_n>1`$ as a related asymptotic conjecture. It is recorded here as context rather than counted as another entry.

## References

1. A. S. Bandeira, A. Kireeva, A. Maillard, and A. Rödder, *Randomstrasse101: Open Problems of 2024*, arXiv:2504.20539 (2025), entry 6, Open Problem 11, Conjecture 12, and the subsequent “Updates” paragraph. [Paper](https://arxiv.org/html/2504.20539v1).
2. A. S. Bandeira, *Did just a couple of deviations suffice all along? (problems 10–14)*, Randomstrasse101 (2024), the original statement of Open Problem 11. [Author's research post](https://randomstrasse101.math.ethz.ch/posts/HowManyDeviations/).
3. J. Spencer, *Ten Lectures on the Probabilistic Method*, second edition, SIAM (1994), Chapter 10, “Six Standard Deviations Suffice,” pp. 75–80, the classical universal-constant upper bound. [Chapter](https://epubs.siam.org/doi/10.1137/1.9781611970074.ch10).
4. V. Reis and Z. Song, *Three Standard Deviations Suffice While One Does Not*, arXiv:2609.34471v1 (2026), Theorems 1.1 and 1.2. [Preprint](https://arxiv.org/html/2609.34471v1).
5. Y. Li, order-17 sign-matrix certificate (2026). [Explicit matrix](https://teorth.github.io/optimizationproblems/constants/10c.html).

## Status check — 2026-11-27

Reis and Song's Theorem 1.1 gives $`\limsup_{n\to\infty}d_n>1.0000002`$, establishing the source's related Conjecture 12. Theorem 1.2 gives $`d_n\leq\sqrt{3\mathop{\mathrm{arsinh}}\nolimits(10)}+4/\sqrt n`$ for every $`n`$. Combined with exact binomial counting, this gives a uniform upper bound on $`C_*`$.

```math
\frac{7}{\sqrt{17}}=d_{17}\leq C_*\leq\sqrt{10}.
```

The exact value of $`C_*`$ remains open.

## Exact values at small orders — 2026-11-28

The finite-order maxima $`\sqrt n\,d_n`$ are exactly
$`1,2,1,2,3,4,3,4,5,4,5`$ for $`n=1,\ldots,11`$, and exactly
$`5,6,6,7,7`$ for $`n=13,14,16,17,19`$, respectively. The proof
combines integer witness verification with Hamming covering bounds,
including a discrepancy-six witness at order fourteen.
[Table and verification](small-orders.md)

## Improved universal upper bound — 2026-11-29

The sharp constant obeys

```math
\frac{7}{\sqrt{17}}\le C_*\le\frac{\sqrt{39}}2<\sqrt{10}.
```

The proof adjusts the potential and rounding cutoff in Reis and Song's
Section 3, with a rational certificate for the new scalar inequality.
It gives the bound below for every $`n>3`$ and every
$`A\in[-1,1]^{n\times n}`$.

```math
\min_{x\in\{-1,1\}^n}\|Ax\|_\infty
\le 3+\sqrt{\frac{27}{8}(n-3)\mathop{\mathrm{arsinh}}\nolimits
                \left(\frac{177n}{25(n-3)}\right)}.
```

The all-order bound on $`C_*`$ then uses parity and exact binomial
counting for square sign matrices. Determining $`C_*`$ exactly remains
open. [Reis and Song, Section 3](https://arxiv.org/html/2609.34471v1#S3)

### Potential and rounding

For $`t>0`$, put $`\phi(t)=(177/50)/\sinh(8t^2/27)`$,
$`\psi(t)=-t\phi'(t)-2\phi(t)`$, and set $`\phi(0)=+\infty`$.
Then $`\psi(t)>0`$, $`\phi''(t)>0`$, and for every $`\theta>0`$,

```math
\min\{\phi''(t),\theta\}\le \tfrac23\psi(t)+\tfrac13\theta\phi(t).
\tag{1}
```

Indeed, for $`u=8t^2/27`$, differentiation gives
$`\psi(t)=2\phi(t)(u\coth u-1)`$ and
$`\phi''(t)/\psi(t)=(8/27)Q(u)`$, where

```math
Q(u)=\frac{2u(1+2/\sinh^2 u)-\coth u}{u\coth u-1}.
```

The denominator is positive because $`u\cosh u-\sinh u`$ is strictly
increasing from zero. The numerator is positive because multiplying it
by $`\sinh^2 u`$ gives a function that vanishes at zero and has
derivative $`3+4u\sinh u\cosh u>0`$. The certificate below proves
$`(1-(59/50)/\sinh u)Q(u)\le9/4`$, or equivalently
$`(1-\phi/3)\phi''\le(2/3)\psi`$. If $`\phi\ge3`$, (1) follows
by using $`\theta`$ as an upper bound on the minimum. If $`\phi<3`$,
use the convex combination
$`(1-\phi/3)\phi''+(\phi/3)\theta`$ as an upper bound.

Append the negatives of the rows of $`A`$ and denote the resulting
$`2n`$ rows by $`a_i`$. Take $`\Delta`$ strictly larger than the
square root in the displayed discrepancy bound and put
$`s(z)=n-3-\|z\|_2^2`$. On the compact set of $`z\in[-1,1]^n`$ with
$`s(z)\ge0`$ and all gaps $`\Delta-\langle a_i,z\rangle\ge0`$,
minimize the nonnegative potential

```math
\Phi(z)=\frac1{s(z)}
   \sum_i \phi\!\left(\frac{\Delta-\langle a_i,z\rangle}{\sqrt{s(z)}}\right)
   \quad(s(z)>0),\qquad
\Phi(z)=0\quad(s(z)=0).
```

It is lower semicontinuous. For positive $`s`$, a zero gap makes its
term tend to infinity, and at $`s=0`$ its value is zero. At the origin
$`\Phi(0)=2n\,\phi(\Delta/\sqrt{n-3})/(n-3)<1`$ by the choice of
$`\Delta`$.

Suppose a minimizer has $`s>0`$. Its normalized gaps $`t_i`$ are
positive because its potential is finite. Write
$`J=\{j:|z_j|<1\}`$ and let $`V`$ be the subspace of directions
supported on $`J`$ and orthogonal to $`z`$. It has dimension at
least $`|J|-1`$. Each direction $`v\in V`$ is locally feasible
with both signs. The second variation of $`\Phi`$, multiplied by
$`s^2`$, is
$`\sum_i\phi''(t_i)\langle a_i,v\rangle^2-L\|v\|_2^2`$ where
$`L=\sum_i\psi(t_i)>0`$. The formula follows by differentiating
$`s(z+\lambda v)=s-\lambda^2\|v\|_2^2`$ and the affine row gaps
at $`\lambda=0`$, as in Reis and Song's Lemma 3.5.
Nonnegativity of this second variation and their capped trace bound
(Lemma 3.4) give

```math
|J|-1\le\dim V
\le \frac{|J|}{L}\sum_i\min\{\phi''(t_i),L/|J|\}
\le \frac{2|J|}{3}+\frac13\sum_i\phi(t_i).
```

But $`\sum_i\phi(t_i)=s\Phi(z)< s\le |J|-3`$, a contradiction.
Thus the minimizer has $`s=0`$. Rounding each coordinate to its
nearest sign changes every row sum by at most
$`\sum_j(1-|z_j|)\le n-\|z\|_2^2=3`$. It gives discrepancy at most
$`\Delta+3`$. Taking the infimum over the admissible $`\Delta`$
proves the displayed discrepancy bound.
[Reis and Song, Lemmas 3.2–3.5 and Proposition 3.6](https://arxiv.org/html/2609.34471v1#S3)

The same scalar certificate gives an asymptotic bound. Use
$`\phi(t)=(118/25)/\sinh(t^2/3)`$ and the residual cutoff $`4`$.
The factor $`1-\phi/4`$ is still $`1-(59/50)/\sinh u`$, now with
$`u=t^2/3`$. The certified comparison gives
$`(1-\phi/4)\phi''\le(3/4)\psi`$, so the two coefficients in (1)
become $`3/4`$ and $`1/4`$. With $`s\le |J|-4`$, the same dimension
contradiction and rounding argument give

```math
\limsup_{n\to\infty} d_n
\le \sqrt{3\mathop{\mathrm{arsinh}}\nolimits(236/25)}
< 2.971.
```

### Exact certificate and all-order bound

For the scalar inequality it suffices to check $`1\le u\le6`$.
For $`u\le1`$, the factor $`1-(59/50)/\sinh u`$ is negative
since $`\sinh 1<59/50`$. For $`u\ge6`$, use
$`\coth u\ge1`$ and $`\sinh u\ge u+u^3/6\ge42`$ to bound
$`Q(u)\le2+1/5+24/(5\cdot42^2)<9/4`$. On each interval
$`[\ell,h]\subset[1,6]`$, the code uses a lower bound on
$`\sinh\ell`$, an upper bound on $`\sinh h`$, and a lower bound on
$`\coth h`$ to upper-bound the product. The bounds follow from positive
Taylor coefficients. The omitted tail for $`\sinh x`$ after degree 21
is below twice the degree-23 term for $`0< x\le6`$, because successive
term ratios in the tail are at most $`36/(24\cdot25)<1/2`$.

For $`n\ge625`$, the square root in the discrepancy bound is below
$`3\sqrt n`$. Indeed, for fixed $`c>0`$ the function
$`w\mapsto w\mathop{\mathrm{arsinh}}\nolimits(c/w)`$ is increasing for positive
$`w`$, by differentiation, and $`\sinh(8/3)>177/25`$.
Thus the normalized discrepancy is at most
$`3+3/25<\sqrt{39}/2`$. For smaller orders, let $`b`$ be the least
integer of parity $`n`$ strictly greater than $`\sqrt{39n}/2`$.
The check either obtains a signing with discrepancy below $`b`$
by the binomial count, or verifies directly that the new rounding
bound is below $`b`$ using a lower Taylor bound on $`\sinh`$.

```
from fractions import Fraction
from math import comb, factorial, isqrt


def sinh_lower(x, degree):
    powers = range(1, degree + 1, 2)
    return sum(x**k / factorial(k) for k in powers)


def hyperbolic_bounds(x):
    lower = sinh_lower(x, 21)
    upper = lower + 2 * x**23 / factorial(23)
    powers = range(0, 21, 2)
    cosh_lower = sum(x**k / factorial(k) for k in powers)
    return lower, upper, cosh_lower / upper


a = Fraction(59, 50)
at_one = hyperbolic_bounds(Fraction(1))
sinh_left, sinh_at_one_upper, _ = at_one
assert sinh_at_one_upper < a
tail_bound = 2 + Fraction(1, 5) + Fraction(24, 5 * 42**2)
assert tail_bound < Fraction(9, 4)
for j in range(1000, 6000):
    left, right = Fraction(j, 1000), Fraction(j + 1, 1000)
    right_bounds = hyperbolic_bounds(right)
    sinh_right, sinh_upper, coth_lower = right_bounds
    numerator = 2 * right * (1 + 2 / sinh_left**2) - coth_lower
    denominator = left * coth_lower - 1
    assert denominator > 0
    factor = max(0, 1 - a / sinh_upper)
    assert 4 * factor * numerator <= 9 * denominator
    sinh_left = sinh_right

assert sinh_lower(Fraction(8, 3), 13) > Fraction(177, 25)
asymptotic_test = Fraction(2971, 1000)**2 / 3
assert sinh_lower(asymptotic_test, 13) > Fraction(236, 25)
assert (3 + Fraction(3, 25))**2 < Fraction(39, 4)
for n in range(1, 625):
    b = isqrt((39 * n) // 4) + 1
    b += (n - b) % 2
    tail_count = sum(comb(n, j) for j in range((n - b) // 2 + 1))
    if 2 * n * tail_count < (1 << n):
        continue
    assert n > 3 and b > 3
    argument = Fraction(8 * (b - 3)**2, 27 * (n - 3))
    target = Fraction(177 * n, 25 * (n - 3))
    assert sinh_lower(argument, 13) > target
```

## Verification of the bounds

For a fixed sign row and a uniformly random signing, the probability that the absolute row sum is at least a positive integer $`b`$ of parity $`n`$ is

```math
\mathbb{P}(|(Ax)_i|\ge b)=2^{1-n}\sum_{j=0}^{(n-b)/2}\binom{n}{j},
```

where the sum is empty if $`b>n`$. If $`n`$ times this probability is strictly below one, some signing has all absolute row sums below $`b`$.

At $`n=17`$, the count with $`b=9`$ is $`34\sum_{j=0}^4\binom{17}{j}=109276<2^{17}`$. Parity gives $`d_{17}\le 7/\sqrt{17}`$. For the opposite inequality, use Li's sign matrix. The verification below encodes each row by the bit mask of its negative entries. A signing with mask $`x`$ has absolute row sum $`|17-2\,\mathop{\mathrm{popcount}}\nolimits(x\mathbin{\oplus}r)|`$ against row mask $`r`$.

For the upper bound on $`C_*`$, Reis and Song give discrepancy strictly less than $`3\sqrt n+4`$, since $`\sqrt{3\mathop{\mathrm{arsinh}}\nolimits(10)}<3`$. For $`n\ge608`$, we have $`4/\sqrt n<\sqrt{10}-3`$. For $`1\le n<608`$, take $`b`$ to be the least integer greater than $`\sqrt{10n}`$ of parity $`n`$. Either the binomial count yields a signing with maximum below $`b`$, or $`3\sqrt n+4\le b`$ so the preprint's bound gives such a signing. In both cases parity gives $`d_n\le\sqrt{10}`$. The following checks the witness and all 607 small orders using exact integers.

```
from math import comb, isqrt

rows = (
    0x0, 0x7F, 0x787, 0xBB8, 0x15D9, 0x1ACE,
    0x1D62, 0x1E35, 0x26F2, 0x29E5, 0x2D1E, 0x2E49,
    0x332B, 0x3354, 0x34AC, 0x3893, 0x0,
)
assert min(
    max(abs(17 - 2 * (x ^ row).bit_count()) for row in rows)
    for x in range(1 << 17)
) == 7

for n in range(1, 608):
    b = isqrt(10 * n) + 1
    b += (n - b) % 2
    tail_count = sum(comb(n, j) for j in range((n - b) // 2 + 1))
    union_bound = 2 * n * tail_count < (1 << n)
    preprint_bound = b >= 4 and (b - 4) ** 2 >= 9 * n
    assert union_bound or preprint_bound, (n, b)
```

## A sign-specific bound from a coupled potential — 2026-12-15

Du's [Lean solution](https://github.com/math-optimization-problems/c10c-spencer-discrepancy-constant/blob/af8d1c489abcba19db9866d7e9a878679e2b49cd/upper-bound-lean/Solution.lean)
([Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000035&version=1))
gives $`C_*\le1157/400`$. The last conjunct of the theorem
in the linked file supplies a signing for every real
square matrix with entries of absolute value at most one, hence for
every sign matrix. This is a source check only. It does not determine
the supremum.

A further **conditional** bound for sign matrices is

```math
C_* \le \frac{7081}{2500}=2.8324.
```

We use the row potential and its analytic inequalities from
[L. Eriksson, §§2–4](https://github.com/lluiseriksson/spencer-c10c-coupled-pde/blob/2ca392be7447cbe9582c32e127a458e37cb6aa1c/paper/spencer_c10c_coupled_pde.tex#L256-L324).
The argument below changes the coordinate barrier and uses parity.
The barrier trades a larger rounding cost for a smaller leading term.
That trade helps at intermediate orders because the elementary covering
count already handles the small ones.
It assumes the hypotheses on $`H,\phi`$ of the variational minimizer
proposition in §2, including the global two-variable inequalities in
§4. The [rational certificate](check_sign_bound.py) checks the new
estimates only. The exact value of $`C_*`$ remains open.

### Coordinate budget and rounding

Write $`r=11/25`$, $`\gamma=13801/50000`$, $`\delta=29/125`$.
With $`y=u^2`$, take $`\rho(u)=p(y)`$, where

```math
\begin{aligned}
10^7p(y)=(1-y)\big(&4400000-528971y+190932y^2\\
                   &-89841y^3+36101y^4-7574y^5\big).
\end{aligned}
```

This even barrier has $`\rho(0)=r`$ and $`\rho(\pm1)=0`$.
Put $`q(y)=-\rho''(u)/2`$. Both $`q`$ and
$`(1-p)q-\gamma`$ have strictly positive Bernstein coefficients
on the unit interval at degrees 5 and 96 respectively. The check uses
$`\sum_i a_i\binom ji/\binom di`$ for coefficient $`j`$ at degree
$`d`$ of a polynomial with power coefficients $`a_i`$.
Thus the barrier is strictly concave and satisfies the coordinate
budget $`\rho+2\gamma/(-\rho'')\le1`$.

Let $`h(t)=H(\phi(t),\phi(t))`$. For $`nr>1+\delta`$ and
$`h(t)< r-1/n`$, the master bound at the end of §2 gives

```math
\min_x\|Ax\|_\infty
\le t\sqrt{(nr-1)/\gamma}+3-\rho^{-1}(1+\delta-2r)
     -x_\delta\sqrt{\delta/\gamma}.
```

Here the inverse is on $`[0,1]`$, $`\lfloor(1+\delta)/r\rfloor=2`$,
and $`x_\delta=2.2407`$ satisfies $`\phi(x_\delta)>\delta`$.
Since $`\rho(0.4279)>1+\delta-2r`$, the additive term is below
$`e=0.518`$. To check potential values, use §3's Gaussian branch
at arguments at least two. Odd and even Taylor sums of orders 21
and 22 bound the exponential from below and above by the remainder
formula. The positive denominator decreases with its argument, so
the quotient increases, as does $`H(a,a)=2a-74a^2/(100+107a^2)`$.

### Covering all orders

Put $`C=7081/2500`$. For $`n\ge600`$, take $`t=2.2259`$.
The certificate checks $`h(t)< r-1/600`$,
$`t\sqrt{r/\gamma}< C-0.0212`$ and $`e/\sqrt{600}<0.0212`$.

For each smaller order let $`k`$ be the first integer above
$`C\sqrt n`$ of parity $`n`$. If

```math
2n\sum_{j=0}^{(n-k)/2}\binom nj<2^n,
```

the row and complement balls miss a signing. Otherwise the certificate
finds a rational $`t`$ satisfying the initialization condition and
$`t\sqrt{(nr-1)/\gamma}+e< k`$.

For example, at order 189 the covering count alone fails for
$`k=39`$. Taking $`t=2.230475`$ gives a bound strictly below 39,
so parity improves it to 37. Both arguments give a signing with
discrepancy strictly below $`k`$. Every row sum has parity $`n`$,
so its absolute value for that signing is at most $`k-2\le C\sqrt n`$.

Run `python3 check_sign_bound.py` in the problem directory with
assertions enabled.

## Literature update — 2026-12-24

Evan Sinclair Smith's [22 December Lean release](https://github.com/evnsnclr/spencer-10c-p22/tree/492897c118d30a3d674bf654d33f09f3dc0eaa20)
gives the bound

```math
C_*\le \frac{269668845}{100000000}=2.69668845.
```

The release derives a single signing for every real square matrix with
entries in $`[-1,1]`$, at every order, with no additive error. In particular
it covers the sign matrices defining $`C_*`$. The author reports Lean
kernel checks and a transitive axiom audit for the bound. The catalog
checked the statement and the published verification record.

Smith's separate [large-order result](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000183&version=1)
gives $`d_n>\sqrt{81/50}`$ for every sufficiently large $`n`$.
This improves the large-order lower bound. The exact supremum remains open.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
