# Coordinate subcubes of the zero permanent event

In the [RA-16 sign model](README.md#problem-statement), a coordinate
subcube is the set of matrices obtained by fixing some entries to
specified signs and leaving the others free. Write
$`k=\lfloor\log_2(n+1)\rfloor`$, $`m=2^k-1`$, and $`d=n-m`$.

## Conditional nonvanishing

Suppose the free positions contain a matching of size $`d`$, meaning
$`d`$ positions in distinct rows and columns. After conditioning on
every entry outside these positions, an odd number of the
$`2^d`$ sign assignments to the matching give permanents whose
quotient by $`2^{n-k}`$ is odd. Consequently the probability
of a nonzero permanent is at least $`2^{-d}`$ under the original
conditioning as well.

To prove this, write any sign matrix of order $`N`$ as
$`J-2B`$, where $`J`$ is the all-ones matrix and $`B`$ has
entries zero or one. If $`s_\ell(B)`$ counts the size-$`\ell`$
matchings of the ones of $`B`$, including $`s_0=1`$, the
permanent expands as

```math
\operatorname{per}(J-2B)
=\sum_{\ell=0}^N(-2)^\ell(N-\ell)!s_\ell(B).
```

Indeed, each size-$`\ell`$ matching extends to $`(N-\ell)!`$
permutations. The exponent of two in $`2^\ell(N-\ell)!`$ is
$`N-w_2(N-\ell)`$, where $`w_2(j)`$ denotes
the number of ones in the binary expansion of $`j`$. This follows
by summing $`\lfloor(N-\ell)/2^i\rfloor`$ for $`i\ge1`$.
For $`N=n`$, all these exponents are at least $`n-k`$.
For $`N=m`$, exactly the term $`\ell=0`$ has exponent
$`m-k`$, so the permanent divided by $`2^{m-k}`$ is always
odd. This also proves the classical nonvanishing result at orders
$`2^k-1`$.
[Simion and Schmidt, *On (+1, −1)-matrices with vanishing permanent*](https://doi.org/10.1016/0012-365X(83)90279-0).

With entries outside the matching fixed, write the permanent as a
multilinear polynomial $`f(x_1,\ldots,x_d)`$ in the matched entries.
The coefficient of $`x_1\cdots x_d`$ is the permanent of the
complementary $`m\times m`$ submatrix $`C`$. Averaging over the
sign cube gives

```math
\sum_{x\in\{-1,1\}^d}
\left(\prod_{i=1}^d x_i\right)\frac{f(x)}{2^{n-k}}
=\frac{\operatorname{per}(C)}{2^{m-k}}.
```

The right side is odd. Reduction modulo two removes the sign factors
on the left and proves the conditional statement. For $`d=1`$,
exactly one of the two signs gives the odd quotient. A zero permanent
thus becomes nonzero under any single-entry flip when $`n=2^k`$.

If $`d=0`$, no zero permanent exists. Otherwise a subcube consisting
of zero permanents has a free-position graph with maximum matching
size at most $`d-1`$. By König's theorem its edges can be covered
by at most $`d-1`$ row and column vertices. Each vertex is incident
to at most $`n`$ positions, so at most $`n(d-1)`$ entries can be
free. At least $`n(m+1)`$ entries are therefore fixed.

When the bound is attained with at least one free entry, each of the
$`d-1`$ covering vertices has degree $`n`$ and the covered edges are
counted once. A covering row and column would share their edge, so
the covering vertices all lie on one side of the bipartite graph.
Consequently the free entries at equality are exactly $`d-1`$ entire
rows or exactly $`d-1`$ entire columns.

## Sharpness in the bands above powers of two

Let $`n=2^k+t`$ with $`0\le t<k`$. Fix the first $`2^k`$
rows. In the first $`t+1`$ columns, put each of the
$`2^{t+1}`$ sign patterns in exactly $`2^{k-t-1}`$ rows.
In the other $`2^k-1`$ columns, put ones in every fixed row.

Let $`Y`$ be the sum of the column variables in those other columns.
The product of the fixed row linear forms is

```math
\prod_{\epsilon\in\{-1,1\}^{t+1}}
\left(Y+\sum_{i=1}^{t+1}\epsilon_i x_i\right)^{2^{k-t-1}}.
```

Changing the sign of any one $`x_i`$ with $`i\le t+1`$
permutes the factors. The product is therefore even in each of
these variables. In the quotient by all column variable squares
it reduces to $`Y^{2^k}`$, which vanishes because $`Y`$ has only
$`2^k-1`$ variables. The coefficients of squarefree monomials
are the permanents of the submatrices formed by taking all fixed
rows and any $`2^k`$ columns. Expansion along the fixed rows
now gives zero for every assignment to the remaining rows.

This subcube has $`nt`$ free entries, or $`n2^k=n(m+1)`$
fixed entries. It attains the upper bound on the dimension in these
orders and directly gives
$`\Pr(\operatorname{per} A_n=0)\ge2^{-n2^k}`$. The largest
subcube size leaves the number and overlap of such sets, and
the upper bound for the full zero event, unresolved.
