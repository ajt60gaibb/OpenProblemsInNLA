# PF-06 — Attainment of the maximal cp-rank bound

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive factorizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A boundary point of the completely positive cone must force every nonnegative Gram representation to use all available columns. This would settle the sharp size of the representation along an infinite family.

## Problem statement

Let $`p_n`$ be the largest minimal column count of an entrywise nonnegative real $`B`$ representing a completely positive $`n\times n`$ matrix as $`BB^T`$. Does $`p_n=\binom n2`$ hold for arbitrarily large $`n`$?

## Relevance

This would determine whether the worst-case storage bound is attained in unbounded dimensions.

## References and status check

Lavi (2026), §7. [*A constant gap for the maximal cp-rank*](https://hexagonmath.org/pdf/2611.01023v1).

The preprint reports an upper bound of $`\binom n2`$ and computer-assisted lower bounds within three columns for $`n\ge14`$. This asks about infinitely many orders, distinct from [PF-04](../../nonnegative-and-positive-factorizations/PF-04/README.md).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Attaining the binomial bound on completely positive rank

The note proposes equality for every sufficiently large order. For the question as posed, one can restrict its construction to $`n=4^r-1`$ and omit the sampling argument entirely. Here is the proposed proof on that subsequence, using [Yair Lavi's upper bound](https://hexagonmath.org/pdf/2611.01023v1). It is presented for review.

Let $`V`$ be a nondegenerate alternating space of dimension $`2r`$ over $`\mathbb F_2`$ with pairing $`B`$, and put $`Q=4^r`$. On $`V\setminus\{0\}`$ join distinct orthogonal pairs in a graph $`H`$. For $`r\ge8`$ put $`c=1/(2r-3)`$ and

```math
A=(1+4c)I+\mathrm{Adj}(H)-cJ,
```

where $`J`$ is all ones. Minimize $`u^\top(A+cJ)u`$ on the probability simplex. The support cannot contain an induced three-vertex path since the zero-sum direction $`(1,-2,1)`$ has curvature of sign $`6(1+4c)-8<0`$. Its components are therefore cliques. If their sizes are $`s_i`$ and masses $`m_i`$, the value is at least

```math
\sum_i(1+4c/s_i)m_i^2\ge\left(\sum_i(1+4c/s_i)^{-1}\right)^{-1}.
```

Within-clique differences span a subspace $`D`$ orthogonal to the support. Write $`t=\dim D`$. Then $`s_i\le 2^t`$ and representatives in $`D^\perp/D`$ have binary Gram matrix $`J+I`$, so there are at most $`2r-2t+1`$ cliques. The denominator is at most $`(2r-2t+1)/(1+4c/2^t)\le 2r-3`$, with equality possible only for $`t=0,1`$. Thus $`A`$ is copositive. Equality forces uniform weights and maximal sizes and counts. Its nonnegative zero rays are indicators of frames, or of both lifts of a frame in $`d^\perp/\langle d\rangle`$ for $`d\ne0`$. In dimension $`2s`$ a frame means $`2s+1`$ points with every distinct pairing one. Such frames exist by quotienting the binary form $`J+I`$ of order $`2s+1`$ by its radical.

To test spanning, suppose symmetric pair weights $`f(x,y)`$ sum to zero on every such support. First restrict to the ordered pairs $`E`$ with $`B(x,y)=1`$. Average the frame sum through each $`x,y`$ in $`E`$. The remaining points are $`x+y`$ plus a uniform frame in $`\langle x,y\rangle^\perp`$, by subtracting $`x+y`$ from each remaining point. Put $`h=2r+1`$, $`D_1=Q/4-1`$, $`D_2=D_1 Q/8`$. By symplectic transitivity the equation is

```math
0=f(x,y)+(h-2)\mathbb E[f(x,z)+f(y,z)]
+\binom{h-2}{2}\mathbb E f(z,w),
```

with uniform choices among $`D_1`$ further points or $`D_2`$ further ordered pairs. The character matrix $`W_{xy}=(-1)^{B(x,y)}`$ on all of $`V`$ has norm $`\sqrt Q`$. For fixed $`x`$ the first averaging matrix on its pairing-one neighbors is the restriction of $`(J-W)/2`$ minus the permutation $`y\mapsto x+y`$, divided by $`D_1`$. Its least eigenvalue is at least $`-(\sqrt Q/2+1)/D_1`$. The other single-point term has the same quadratic form on symmetric $`f`$.

The pair averaging matrix on $`E`$ has entries $`\prod_{i,j=1}^2(1-W_{x_i z_j})/(16D_2)`$ for pairs $`(x_1,x_2),(z_1,z_2)`$. The constant term is PSD. Each of the fifteen other terms before restriction and scaling is a character matrix of a nonzero binary two-by-two coefficient matrix. Row and column changes over $`\mathbb F_2`$ reduce it to a tensor product with at least one factor $`W`$ and the other $`W`$ or $`J`$, of norm at most $`Q^{3/2}`$. Taking the inner product with $`f`$ therefore gives

```math
0\ge\left(1-\frac{2(h-2)(\sqrt Q/2+1)}{D_1}
-\frac{15\binom{h-2}{2}Q^{3/2}}{16D_2}\right)\|f|_E\|^2 .
```

The coefficient tends to one. For each $`d\ne0`$ only $`g(\bar x)=f(x,x+d)`$ now contributes on lifted frames. Its sum on each quotient frame vanishes. Averaging through one point gives the identity plus $`2r-2`$ times the pairing-one neighbor average in the quotient of order $`Q'=Q/4`$. The same character bound gives a least eigenvalue at least $`1-(2r-2)/\sqrt{Q'}>0`$ for large $`r`$. Thus $`g=0`$, covering every remaining pair by taking $`d=x+y`$.

The zero-ray outer products consequently span all $`N=\binom n2`$ strict upper-triangular coordinates. Select $`N`$ giving a projected basis, with full matrices $`R_i`$. For all but finitely many positive integers $`a`$, the projection of $`\sum_{i=1}^N a^iR_i`$ avoids every span of fewer than $`N`$ projected rays. Each proper span gives a nonzero polynomial constraint, and the list of rays is finite. Pairing this completely positive matrix with $`A`$ gives zero, so every nonnegative factor column must itself lie on a zero ray. At least $`N`$ columns are required. The extension from this subsequence to all sufficiently large orders would additionally require the note's sampling estimates.

**Source.** [magna2645](https://github.com/magna2645) submitted the [PF-06 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
