# MI-35 — Is the parameter count sufficient for generic diagonal–circulant products?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured products  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Parameter counting leaves open the rank of the product differential in arbitrary dimensions. Sharp generic depth would bound the length of structured fast-transform factorizations.

## Problem statement

For every $`n\ge2`$, does an open dense full-measure subset of $`\mathbb C^{n\times n}`$ consist of products $`B_1\cdots B_{n+1}`$ with odd factors circulant and even factors diagonal?

## Relevance

Sharp depth would give the shortest generic representation of a dense matrix by alternating convolutions and entry scalings.

## References and status check

Huhtanen and Perämäki (2015), Conjecture 1. [paper](https://math.aalto.fi/~mhuhtane/manu.pdf).

**Editorial formulation.** The authors prove a generic $`2n-1`$ factor bound and report derivative tests through order 20. Unlike unitary synthesis, this allows arbitrary complex factors and asks only for generic coverage.

## Solution claim — 2026-12-31

[Issue #533](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/533) by `magna2645` reports the following result and discloses AI assistance.

For every $`n\ge2`$, the products starting with a circulant and alternating for $`n+1`$ factors contain a nonempty Zariski open subset of $`\mathbb C^{n\times n}`$. This gives the open dense set of full measure in MI-35.

The key is to pair consecutive rows. Entries between different groups of rows determine most of the variables in the kernel of a limiting differential. The two directions inside each pair give two Vandermonde systems for the remaining variables.

**Parameters.** Index rows by $`\mathbb Z/n\mathbb Z`$. Let $`P^d`$ have ones at $`(i,i+d)`$ and zeros elsewhere. Write $`m=\lfloor n/2\rfloor`$ and $`s=\lfloor(n-1)/2\rfloor`$. Consider

```math
\Phi=\left(\prod_{j=0}^m Z_j C_j Z_j^{-1}\right)F,\qquad
C_j=I+\sum_{d=1}^{n-1}c_{j,d}P^d,
```

in increasing order from left to right. Here $`Z_0=I`$, while $`F`$ and $`Z_1,\ldots,Z_s`$ are free invertible diagonal matrices. For even $`n`$ set $`Z_m=F`$. Expanding gives the intervening factors $`Z_{j-1}^{-1}Z_j`$. The final diagonal $`Z_m^{-1}F`$ is omitted for even $`n`$ and retained for odd $`n`$. Thus we have the required $`n+1`$ factors.

Each free $`Z_j`$ is taken modulo scalars. This leaves $`n+(m+1+s)(n-1)=n^2`$ parameters.

**Limiting differential.** Set all $`c_{j,d}=t`$. Multiply the output differential on the right by the fixed base value of $`F^{-1}`$. Divide the columns for logarithmic variations of the free $`Z_j`$ by $`t`$ and let $`t\to0`$. The variations of $`F`$ give the diagonal freely, since the extra variation through $`Z_m`$ in even dimensions is $`O(t)`$. All other columns are off-diagonal in the limit.

Write $`z_j(i)=(Z_j)_{ii}`$, let $`y_{j,d}`$ vary $`c_{j,d}`$, and denote the variables for the rescaled columns by $`x_j(i)`$ modulo constants, with $`x_j=0`$ outside $`1\le j\le s`$. Differentiating $`c_{j,d}z_j(i)/z_j(i+d)`$, and using that all conjugated factors tend to the identity, gives output at $`(i,i+d)`$, $`d\ne0`$,

```math
\sum_{j=0}^m\frac{z_j(i)}{z_j(i+d)}
\big(y_{j,d}+x_j(i)-x_j(i+d)\big).
```

We can use arbitrary positive vectors $`w_j`$ in place of $`z_j`$ in this formula. Indeed, take $`z_j=w_j/w_0`$ entrywise, setting $`F=Z_m`$ in even dimensions, and multiply each output by $`w_0(i)/w_0(i+d)`$. Scalar normalization has no effect.

**A choice of diagonals.** Partition the indices into $`G_0=\{0\}`$ and the pairs

```math
G_j=\{a_j,a_j+1\},\quad a_j=2j-1,\quad 1\le j\le s,
```

adding $`G_m=\{n-1\}`$ for even $`n`$. Choose

```math
w_j(i)=R^{\mathbf 1_{\{i\in G_j\}}} b_j(i),\qquad
b_j(i)=
\begin{cases}
2^{(r-1)j}& i=a_r,\quad 1\le r,j\le s,\\
1&\text{otherwise}.
\end{cases}
```

Divide each output between different groups by $`R`$, leaving the others unchanged, and let $`R\to\infty`$. Consider a vector in the kernel of this last map.

If $`i\in G_j`$ and $`i+d\notin G_j`$, only the term indexed by $`j`$ survives, with nonzero coefficient. Thus

```math
y_{j,d}+x_j(i)-x_j(i+d)=0.
```

For a singleton this kills all $`y_{j,d}`$, which already finishes $`n=2`$.

For a pair $`G_j=\{a,a+1\}`$ put $`g_j(i)=x_j(i)-x_j(i+1)`$. For $`d\notin\{0,1,-1\}`$, subtract this equation at $`a+1`$ from the one at $`a`$. This gives $`g_j(a)=g_j(a+d)`$. Thus $`g_j`$ has constant value $`h_j=g_j(a)`$ except possibly at $`a\pm1`$. This also holds for $`n=3`$, with only one nonexceptional index. Taking $`d=1`$ at $`a+1`$ and $`d=-1`$ at $`a`$ yields

```math
y_{j,1}=-g_j(a+1),\qquad y_{j,-1}=g_j(a-1).
```

**Within each pair.** No two starting indices $`a_r`$ are adjacent, so $`g_j(a_r)=h_j`$ for every pair. The outputs from $`a_r`$ to $`a_r+1`$ and back have no powers of $`R`$ left. Substituting the last two identities gives, for $`1\le r\le s`$,

```math
\begin{aligned}
\sum_{j=1}^s(2^j)^{r-1}\big(h_j-g_j(a_j+1)\big)&=0,\\
\sum_{j=1}^s(2^{-j})^{r-1}\big(g_j(a_j-1)-h_j\big)&=0.
\end{aligned}
```

Both Vandermonde matrices are invertible. The two exceptional values therefore equal $`h_j`$ as well. Since $`\sum_i g_j(i)=0`$, we get $`h_j=0`$, so every $`x_j`$ is constant. For $`n>2`$, a nonzero translation cannot preserve two consecutive indices as a set. Thus for each nonzero shift at least one row of each pair leaves the pair. The equations between groups then give all $`y_{j,d}=0`$.

The limiting square matrix is invertible. By continuity first fix a sufficiently large finite $`R`$, then a sufficiently small nonzero $`t`$. All scalings are invertible at these values, so the product map has full differential rank.

Its image contains a Euclidean open set and is therefore Zariski dense. The original product map in the entries of the factors is polynomial, so its image is constructible by Chevalley's theorem. A dense constructible subset of affine space contains a nonempty Zariski open set, whose complement has Lebesgue measure zero.
