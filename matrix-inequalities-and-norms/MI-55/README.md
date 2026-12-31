# MI-55 — How many disjoint-rectangle patterns produce a norm interval?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A small number of layers restricts the possible overlap patterns. Determining the first count that permits a continuum of norms would measure this restriction sharply.

## Problem statement

A basic mask is a union of rectangles $`X_i\times Y_i`$ with the row sets pairwise disjoint and the column sets pairwise disjoint. Find the least $`L`$ for which countable binary masks that are signed sums of $`L`$ basic masks have Schur multiplier norms containing an interval of positive length on $`B(\ell^2)`$.

## Relevance

This ties the combinatorial simplicity of an entry-selection rule to the range of possible operator norms.

## References and status check

Levene (2026), Question 6.4. [arXiv 2611.08419](https://arxiv.org/abs/2611.08419).

The paper narrows $`L`$ to two through five. A single nonzero basic mask has norm one and the tree-based construction uses five.

## Solution claim — 2026-12-31

[Issue #546](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/546) by `magna2645` reports the following result and discloses AI assistance.

The endpoint is $`L=2`$. In fact forests already realize $`[a,2]`$ for some $`a < 2`$.

This uses Levene's tree norm formula and overlapping intervals. The key observation is a uniform gap below two for bounded branching. A finite initial tree can exceed that tail bound even with no edges in the core.

**Tree formula.** Use a rooted tree with $`m_i`$ children at every vertex of depth $`i`$, taking rows and columns by depth parity. Edges with a row parent form disjoint stars, as do those with a column parent. This realizes the mask as a sum of two basic masks. A single basic mask has norm zero or one.

Write $`\gamma(m)`$ for the Schur multiplier norm. For a tree of height $`h`$ put $`P_{-1}=0`$, $`P_0=1`$, $`P_{i+1}=m_iP_i`$, $`n_i=P_i-P_{i-1}`$. For nonnegative $`u`$ with $`\sum_{i=0}^h u_i^2=1`$ set $`A_i=u_i u_{i+1}`$ and $`c_i=A_i/P_i`$ for $`0\le i < h`$, using zero outside the edge range. Let $`\rho_i`$ be the trace norm of the symmetric path matrix with zero diagonal and off-diagonal weights $`c_i,\ldots,c_{h-1}`$. Then

```math
\gamma(m)=\max_u F_m(u),\qquad F_m(u)=\sum_{i=0}^{h-1}n_i\rho_i.
```

This is Levene's Theorem 3.8 with $`x_i=u_i^2`$ and the edgeless core on one row and one column, giving two disjoint transpose copies of the tree. We use $`F_m`$ also on unnormalized vectors by homogeneity. Each $`\rho_i`$ is nondecreasing in each weight, by convexity and the sign change on one side of an edge. Changing $`A_j`$ costs at most twice its absolute change in $`F_m`$, by the triangle inequality and $`\sum_{i\le j}n_i=P_j`$. Infinite tree norms are suprema over finite truncations and are nondecreasing in all branching numbers.

**A gap for bounded branching.** If $`2\le m_i\le 2M`$ throughout, then $`\gamma(m)\le 2-1/(40M)`$. Indeed, bounding each edge separately gives $`F_m\le 2\sum A_i`$. Grouping the first two edges of each path gives trace norm $`2\sqrt{c_i^2+c_{i+1}^2}`$ for that pair, saving at least $`(2-\sqrt 2)\min(c_i,c_{i+1})`$. As $`n_i\ge P_i/2`$,

```math
F_m\le 2\sum_i A_i-\frac{2-\sqrt 2}{4M}\sum_i\min(A_i,A_{i+1}).
```

Extend $`u`$ by zero on the integers. If $`D=2-2\sum A_i=\sum(u_{i+1}-u_i)^2`$ is at least $`1/16`$ we are done. Otherwise Cauchy–Schwarz gives $`\sum|A_i-A_{i+1}|\le 2\sqrt D`$, so the sum of minima is at least $`1-D/2-\sqrt D>1/2`$. This proves the gap.

**Controlling the tail.** Fix $`R=128`$, $`\delta=1/(160R)`$, $`B=2-1/(40R)`$, $`g=2-\delta-B`$. Start with a prefix of $`H=1000R`$ entries all equal to $`K=1000R`$. Constant weights $`u_i=1/\sqrt{H+1}`$ and just the first edge of each path give norm at least $`2(1-1/K)H/(H+1)>2-\delta`$. Allow any further finite prefix entries at least $`R`$. Let $`L`$ be the resulting prefix length, and all subsequent entries lie in $`[R,2R]`$.

For any finite truncation of height $`h\ge L`$ and maximizing $`u`$, put $`\sigma_j=\sum_{i\ge j}u_i^2`$. For $`L\le j\le h`$,

```math
g\sigma_j\le u_{j-1}u_j,\qquad u_j\le 2u_{j-1},\qquad
\sigma_j\le (1+g^2)^{-1}\sigma_{j-1}.
```

To see this, scale all weights from level $`j`$ on by $`1-t`$, $`0 < t < 1`$. Optimality gives loss at least $`\gamma(m)(2t-t^2)\sigma_j`$. By the triangle inequality it is at most $`B(2t-t^2)\sigma_j+2t u_{j-1}u_j`$, since the internal tail is a forest of norm at most $`B`$ (equivalently, set all preceding weights to zero in the formula). Divide by $`2t`$ and let $`t\downarrow 0`$. Bounding internal edges separately instead gives

```math
\gamma(m)\sigma_j\le u_{j-1}u_j+2\sum_{i\ge j}A_i
\le u_{j-1}u_j+2\sigma_j-u_j^2.
```

Thus $`u_j^2\le(1+\delta/g)u_{j-1}u_j`$, and squaring the first bound gives $`g^2\sigma_j\le u_{j-1}^2`$. Truncating at depth $`j`$ loses at most $`2\sigma_j`$ since all omitted edges lie in that tail. Hence truncation converges uniformly over the allowed tails.

We also have $`u_{i+1}\ge u_i/4`$ for $`L\le i < h`$. Otherwise add $`u_i/4`$ to $`u_{i+1}`$. Optimality and $`\gamma(m)\le 2`$ bound the gain by $`3u_i^2/8`$. In path $`i`$ alone, delete the second edge after the change and bound that edge separately before it. The weighted gain is at least

```math
2n_i\left(\frac{u_i^2}{4P_i}-c_{i+1}\right)
\ge 2(1-1/R)(1/4-1/R)u_i^2>3u_i^2/8,
```

using $`u_{i+2}\le 4u_i`$ and zero extension. Other paths cannot lose.

**Overlap.** Write $`\overline d`$ for a constant infinite tail. For any prefix $`p`$ as above of length $`\ell`$ and any integer $`d\ge R`$, the following inequality holds.

```math
\gamma(p,d+1,\overline R)\le\gamma(p,d,\overline{2R}).
```

Work first to height $`h\ge\ell+3`$ with the left-hand optimizer. Include $`d+1`$ in the fixed prefix, so the tail bounds apply from $`L=\ell+1`$. In particular $`c_{j+1}\le q c_j`$ for $`j\ge\ell`$, with $`q=4/R`$, also after reducing $`d+1`$ to $`d`$.

Here is the comparison, adapting the calculation of Levene's Lemma 4.7 to these weight bounds. At fixed $`u`$, multiplying a branching number $`m_b`$ by $`\theta>1`$ divides every $`c_j`$ for $`j>b`$ by $`\theta`$. With primes denoting the new data, cancellation of the terms from $`b+2`$ on gives

```math
F_{m'}-F_m=P_b(1-\theta^{-1})\rho_{b+1}
-\sum_{i=0}^b n_i(\rho_i-\rho'_i).
```

The sum is nonnegative. Applying the identity to the increase from $`d`$ to $`d+1`$ at $`b=\ell`$ shows that reverting it costs at most $`2A_{\ell+1}/((1-q)d(d+1))`$ by the geometric bound on the edges.

Now double the next entry at $`b=\ell+1`$ from $`R`$ to $`2R`$. The positive term is at least $`P_b c_{b+1}`$. The losses for $`i < b`$ total at most $`P_{b-1}\sum_{j>b}c_j\le P_b c_{b+1}/(R(1-q))`$. Pairing the first two edges before doubling and keeping only the first afterwards yields

```math
\begin{aligned}
\rho_b-\rho'_b
&\le 2\sqrt{c_b^2+c_{b+1}^2}-2c_b+2\sum_{j\ge b+2}c_j\\
&\le (q+2q/(1-q))c_{b+1}.
\end{aligned}
```

Since $`n_b\le P_b`$, the net doubling gain is at least

```math
\frac45 P_b c_{b+1}=\frac{4A_{\ell+2}}{5R}
\ge\frac{A_{\ell+1}}{20R}
\ge\frac{2A_{\ell+1}}{(1-q)d(d+1)}.
```

This covers the cost. Increasing later entries only increases or preserves the norm by subtree inclusion. Passing to infinite height proves the claim.

**Filling an interval.** Put $`I_p=[\gamma(p,\overline R),\gamma(p,\overline{2R})]`$. By overlap and monotonicity it is the union of $`I_{(p,d)}`$ for $`R\le d\le 2R`$. Following nested intervals for any point produces an infinite tree of that norm, since the uniform truncation estimate makes their widths tend to zero.

Start with the constant prefix of length $`H`$. The left endpoint $`a`$ is strictly below two by the bounded-branching gap with $`M=K`$. The union over all finite extensions by integers at least $`R`$ is connected, since consecutive child intervals overlap even for $`d>2R`$ and the first shares the parent's left endpoint. Its supremum is two, by appending arbitrarily long blocks of arbitrarily large constant branching and using the constant-weight estimate on the resulting subtrees. A countable disjoint union of trees whose norms tend to two realizes the endpoint as well, still with just two basic masks.
