# FR-26 — Star-shapedness of unistochastic matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Prescribed moduli  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Pairwise row tests can be satisfied by phase choices that are globally incompatible. A lifting theorem along every radial segment would give a natural continuation approach to a matrix inverse problem.

## Problem statement

Given any $`U\in U(n)`$ with $`n\ge4`$ and $`0\le t\le1`$, must there exist $`V\in U(n)`$ satisfying $`|V_{ij}|^2=t|U_{ij}|^2+(1-t)/n`$ for every $`i,j`$?

## Relevance

This would justify a continuation path for constructing unitary matrices with prescribed entry magnitudes.

## References and status check

Rajchel-Mieldzioć et al. (2021), discussion of star-shapedness and closing questions. [*Algebraic and geometric structures inside the Birkhoff polytope*](https://arxiv.org/abs/2101.11288).

True at order three. The weaker pairwise polygon conditions give a star-shaped set in all orders. The full problem is restated in 2026. [Hexagon 2611.00632v1](https://hexagonmath.org/pdf/2611.00632v1)

## Solution claim — 2026-12-31

[Issue #528](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/528) by `magna2645` reports the following result and discloses AI assistance.

The answer to the universal question is **no**. In order five, even strictly positive prescribed squared moduli can fail to admit a unitary realization. This suffices for FR-26 and leaves the case of order four aside.

The obstruction comes from two different constraints on the phases of the first and third entries of the last column.

**Construction.** Set $`h=\sqrt{(2+\sqrt2)/8}`$ and $`\ell=\sqrt{(2-\sqrt2)/8}`$. Write $`A`$ for the first three rows and $`q`$ for the last row of the orthogonal matrix

```math
\begin{pmatrix} A\\q\end{pmatrix}
=\begin{pmatrix}
h&\ell&\ell&h\\
-h&h&\ell&\ell\\
-\ell&-h&h&\ell\\
-\ell&-\ell&-h&h
\end{pmatrix}.
```

Indeed $`h^2+\ell^2=1/2`$ and $`h^2-\ell^2=2h\ell`$. For small $`s>0`$ put

```math
a=(0,s^2,s)^\top,\quad b=\sqrt{1-a^\top a},\quad
R=I_3-\frac{aa^\top}{1+b},\quad B=RA.
```

Take $`\delta=s^6`$, $`t=1-5\delta`$, and

```math
U=\left(I_3\oplus\frac1{\sqrt2}\begin{pmatrix}1&i\\1&-i\end{pmatrix}\right)
\begin{pmatrix} B&a\\q&0\\-a^\top A&b\end{pmatrix}.
```

The right factor is orthogonal since $`R^2=I_3-aa^\top`$ and $`Ra=ba`$. Thus $`U`$ is unitary.

Suppose along some sequence $`s\downarrow0`$ there exist unitary matrices $`V`$ with $`|V_{ij}|^2=t|U_{ij}|^2+\delta`$. Write the top three rows of $`V`$ as $`[X\mid z]`$. Then $`|z_1|=s^3`$, $`|z_2|\sim s^2`$ and $`|z_3|\sim s`$.

**The top three rows force the phases to differ by nearly a right angle.** Put $`u_{ij}=X_{ij}/B_{ij}`$ for $`j\le4`$. All entries of $`B`$ stay bounded away from zero, so $`|u_{ij}|=1+O(s^6)`$. Choose column phases to make the $`u_{2j}`$ positive, then row phases to make $`u_{11}`$ and $`u_{32}`$ positive.

For distinct $`i,k`$, expansion of the squares using row orthogonality and $`BB^\top=I_3-aa^\top`$ gives

```math
\sum_{j=1}^4 B_{ij}B_{kj}|u_{ij}-u_{kj}|^2
=2\mathrm{Re}(z_i\overline{z_k})-2t a_i a_k+O(s^6).
```

For each adjacent pair of rows there is just one negative weight on the left, in column 1 for $`(1,2)`$ and column 2 for $`(2,3)`$. The phase choices make its contribution $`O(s^{12})`$. The right side is bounded above by $`O(s^5)`$ in both cases. For the second pair this uses

```math
|z_2 z_3|-t s^3
=\frac{\delta[t(s^2+s^4)+\delta]}{|z_2 z_3|+t s^3}=O(s^5).
```

Thus all adjacent differences are $`O(s^{5/2})`$. It follows that $`X=B+O(s^{5/2})`$ and, applying the same identity to rows 1 and 3,

```math
\mathrm{Re}(z_1\overline{z_3})=O(s^5).
```

**The bottom two rows force the phases to agree modulo π in the limit.** These rows have equal moduli in each column. Rephase each column so the two bottom entries are conjugates. The column Gram matrix of this two-row block is real. Subtracting it from the identity shows that the column Gram matrix of the top block is also real. In other words, writing

```math
Y=X\,\mathrm{diag}(d_1,\ldots,d_4),\qquad y=\omega z
```

for these unit phases, both $`Y^*Y`$ and $`g=Y^*y`$ are real. A common phase preserves these properties, so take $`d_1=1`$.

Now $`X^*X=B^\top B+O(s^{5/2})`$, and $`B^\top B\to I_4-q^\top q`$ has a limit with no zero off-diagonal entries. Reality of $`(X^*X)_{1j}d_j`$ gives $`\mathrm{Im}\,d_j=O(s^{5/2})`$ for $`j>1`$. Hence $`\mathrm{Im}\,Y=O(s^{5/2})`$.

Since $`g`$ is real and $`O(s)`$, row orthogonality gives

```math
(1-\|y\|^2)y=YY^*y=Yg,\qquad
\mathrm{Im}\,y=O(s^{7/2}).
```

This is $`o(s^3)`$ even in the first component. Consequently

```math
|\mathrm{Re}(z_1\overline{z_3})|
=|\mathrm{Re}(y_1\overline{y_3})|\sim s^4,
```

contradicting the estimate from the top three rows. Thus the construction fails to admit a lift for every sufficiently small positive $`s`$.
