# AC-06 — Explicit tensors with quadratic border rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Rating rationale:** Extreme because explicit superlinear tensor lower bounds remain far below generic quadratic behavior; broad importance is the construction of hard instances for bilinear computation and circuit lower bounds.  
**Topic:** explicit lower bounds for tensor decompositions  
**Last checked:** 2026-11-29

**Status:** Partially resolved  

## Partial resolution — 29 November 2026

A single deterministic polynomial-time Boolean family achieves complex
border rank $`\Omega_\beta(n^\beta)`$ for every fixed
$`0<\beta<2/\sqrt{3}`$. The [finite-alphabet counting argument](#quadratic-border-rank-with-random-bits)
below reaches quadratic complex border rank with a polynomial-time randomized
construction and an exponentially small failure probability. The remaining
question is whether a deterministic polynomial-time rational-output algorithm
can achieve a quadratic bound for all sufficiently large dimensions.

## Context and notation

Over $`\mathbb C`$, the tensor rank $`R(T)`$ is the minimum number of pure tensors in an exact sum for $`T`$. The border rank $`\underline R_{\mathbb C}(T)`$ is the least $`r`$ such that $`T`$ is a Euclidean limit of complex tensors of rank at most $`r`$.

## Problem statement

Construct a deterministic algorithm that, on input the positive
integer $`n`$, outputs the rational entries of a tensor
$`T_n\in\mathbb Q^{n\times n\times n}`$ in time polynomial in $`n`$, and prove that
there are constants $`c>0,n_0`$ such that
$`\underline R_{\mathbb C}(T_n)\ge c n^2`$ for all $`n\ge n_0`$.
Output rationals are encoded by binary integer numerators and denominators;
thus the time bound also limits their bit lengths. Border rank is over $`\mathbb C`$, as defined in the notation.

## Why it matters

Explicit hard tensors would supply lower bounds for
bilinear computation that are much stronger than the currently available
examples. Generic existence does not provide the required efficient construction.

## Progress — explicit superlinear border rank

There is a polynomial-time family of $`0`$–$`1`$ tensors in
$`\mathbb Q^{n\times n\times n}`$ with complex border rank at least
$`\lfloor\sqrt n\rfloor^{9/4}=(1-O(n^{-1/2}))n^{9/8}`$.
Moreover, for every $`\varepsilon>0`$, sums of rectangular multiplication
blocks on disjoint coordinates with all three total factor dimensions at most
$`n`$ have border rank $`O_\varepsilon(n^{9/8+\varepsilon})`$.
Thus $`9/8`$ is the optimal exponent for this class of constructions.

Let $`M_{a,b,c}`$ be the matrix multiplication tensor with factor dimensions
$`ab,bc,ca`$, using the cyclic form

```math
M_{a,b,c}=\sum_{i=1}^a\sum_{j=1}^b\sum_{k=1}^c
  e_{ij}\otimes e_{jk}\otimes e_{ki}.
```

Corollary 1.2 of OpenAI's November preprint gives
$`\underline R_{\mathbb C}(M_{q,q,q})\ge q^{9/4}`$ for $`q\ge2`$ and
$`\widetilde R(M_{q,q,q})=q^{9/4}`$, where $`\widetilde R`$ is asymptotic
rank over $`\mathbb C`$. The rank-at-most-$`r`$ locus is the image of the
polynomial map that sums $`r`$ pure tensors. It is constructible, so its
Zariski and Euclidean closures over $`\mathbb C`$ coincide.
[Preprint, Corollary 1.2](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf) ·
[Carlos Toledo's formal audit, G3c and G3d](https://carlostoledo.co/omega/).

### Construction

Given $`n`$, set $`q=\lfloor\sqrt n\rfloor`$. Identify each first
$`q^2`$-dimensional coordinate block with the pairs in $`\{1,\ldots,q\}^2`$,
and put $`M_{q,q,q}`$ in the product of those three blocks. On the
remaining coordinates, add $`e_\ell\otimes e_\ell\otimes e_\ell`$ for each
$`q^2<\ell\le n`$, using $`e_\ell`$ for the individual coordinate vectors.
All other entries are zero. To test a coefficient, decode the coordinate
pairs and compare the repeated indices in the cyclic formula, or test
for a diagonal entry on the remaining coordinates. This takes
$`O(n^3\mathop{\mathrm{polylog}}\nolimits(n+1))`$ bit operations for the
dense output, with numerator–denominator pairs $`(0,1)`$ and $`(1,1)`$.

Each added diagonal term is a scalar multiplication block, so the
family belongs to the class in the upper bound below. Each matrix
flattening has rank $`n`$, since its rows have nonempty disjoint
supports. Projection onto the first $`q^2`$ coordinates in each
factor recovers $`M_{q,q,q}`$. Linear maps on the
factors preserve limits and send a rank-one term to a term of rank at most
one. This proves the bound, including $`q=1`$, when the square block has
rank one.

### Upper bound for rectangular block sums

Fix $`\varepsilon>0`$. There is a power $`d=2^h`$, $`h\ge1`$, with
$`R(M_{d,d,d})\le d^{9/4+2\varepsilon}`$. The $`h`$-th Kronecker power
of $`M_{2,2,2}`$ is $`M_{2^h,2^h,2^h}`$ up to reindexing, and its
rank to the power $`1/h`$ tends to $`2^{9/4}`$. For any integer $`c\ge1`$, take the
least $`j\ge0`$ with $`d^j\ge c`$. Restriction from size $`d^j`$ and
submultiplicativity of rank under Kronecker products give
$`R(M_{c,c,c})\le K_\varepsilon c^{9/4+2\varepsilon}`$, with
$`K_\varepsilon=d^{9/4+2\varepsilon}`$.

Permuting the factors and, when needed, reversing the coordinate pairs
in the bases lets us assume
$`a\ge b\ge c`$. Partition the first two index sets into groups
of size at most $`c`$. Each pair of groups contributes a restriction of
one copy of $`M_{c,c,c}`$, so

```math
R(M_{a,b,c})
\le \lceil a/c\rceil\lceil b/c\rceil R(M_{c,c,c})
\le 4K_\varepsilon ab\,c^{1/4+2\varepsilon}
\le 4K_\varepsilon (ab)^{9/8+\varepsilon}.
```

The last inequality uses $`c^2\le ab`$. For a direct sum of such blocks,
let $`s_j`$ be the largest factor dimension of block $`j`$. The three
aggregate dimension bounds imply $`\sum_j s_j\le3n`$. Summing the rank
bounds gives at most $`4K_\varepsilon(3n)^{9/8+\varepsilon}`$ since the
exponent is greater than one. Factorwise linear images of these sums in
the $`n\times n\times n`$ format inherit the bound. Their limits also inherit
it because each border-rank sublevel set is closed.

The original target is still a quadratic lower bound for a polynomial-time
rational family.

## Progress — a polynomial-time Boolean family from asymptotic rank

There is a single deterministic polynomial-time family of Boolean tensors
$`F_n\in\mathbb Q^{n\times n\times n}`$ such that, for every fixed
$`0<\beta<2/\sqrt3`$, its complex border rank is
$`\Omega_\beta(n^\beta)`$. In particular the attainable exponent improves
on $`9/8`$, since $`2/\sqrt3\approx1.15470`$.

Write $`\alpha_{\mathbb C}`$ for the supremum of
$`\log_d\widetilde R(S)`$ over nonzero complex tensors of cubic side
length $`d\ge2`$. Alman, Michałek and Vassilevska Williams's Theorem 4.1
gives $`\alpha_{\mathbb C}\ge2/\sqrt3`$. Its lower-bound argument uses
the Euclidean spectral-value and exact-extension theorems, through an
equilateral triangle. The finite computation in the same paper is used
for its separate upper bound. Kaski and Michałek's Theorem 6 gives a
sequence of Boolean tensors whose normalized asymptotic ranks tend to
$`\alpha_{\mathbb C}`$ when taken over $`\mathbb C`$. In particular, for
each $`\beta<2/\sqrt3`$ there exists a Boolean tensor $`S`$ of some side
length $`d\ge2`$ with $`\widetilde R(S)>d^\beta`$.
[Alman–Michałek–Vassilevska Williams, Theorem 4.1](https://hexagonmath.org/pdf/2611.01211v1) ·
[Kaski–Michałek, ITCS 2025, Theorem 6](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2025.64).

To obtain one construction for every $`n`$, enumerate all Boolean cubic
tensors of side length at least two in order of side length, then
lexicographically by their entries. Denote the $`j`$-th tensor by $`S_j`$
and its side length by $`d_j`$. For $`1\le j\le\lfloor\log_2 n\rfloor`$,
reserve a coordinate block of side length $`L_j=\lfloor n/2^j\rfloor`$
in each of the three factors, disjoint from the other blocks in that
factor. The lengths sum to at most $`n`$. When $`L_j\ge d_j`$, take the
largest integer $`h_j\ge1`$ with $`d_j^{h_j}\le L_j`$ and place
$`S_j^{\boxtimes h_j}`$ in this block. Set every unused entry to zero.
Computing the first $`\lfloor\log_2 n\rfloor`$ enumeration entries takes
polylogarithmic time in $`n`$. Each coefficient of a used block is the
product of its $`h_j=O(\log n)`$ Boolean entries indexed by the base-$`d_j`$
digits of the three coordinates. The algorithm writes the entire tensor
in $`O(n^3\mathop{\mathrm{polylog}}\nolimits(n+1))`$ bit operations.

Fix $`\beta`$ and choose an index $`j`$ with
$`\widetilde R(S_j)>d_j^\beta`$ as above. For $`n\ge 2^j d_j`$, the block
restriction, Bini's inequality, and the definition of asymptotic rank give

```math
\underline R_{\mathbb C}(F_n)
\ge \underline R_{\mathbb C}(S_j^{\boxtimes h_j})
\ge \widetilde R(S_j)^{h_j}
> (d_j^{h_j})^\beta
> \left(\frac{n}{2^{j+1}d_j}\right)^\beta.
```

Here $`d_j^{h_j}>L_j/d_j`$ by maximality and $`L_j\ge n/2^{j+1}`$.
The identity $`\widetilde R(S^{\boxtimes h})=\widetilde R(S)^h`$ follows
by taking the subsequence of powers divisible by $`h`$ in the defining
limit. The construction needs neither the index that witnesses a
particular exponent nor an effective bound on when that block first
appears. The earlier square-multiplication family supplies a separate
explicit finite-$`n`$ lower bound. A deterministic polynomial-time
quadratic construction remains open.
[Bini's inequality as stated in Alman–Li, §1](https://arxiv.org/html/2605.21738v1#S1).

## Quadratic border rank with random bits

Choose all $`n^3`$ tensor entries independently and uniformly from
$`\{0,1\}`$. Then

```math
\mathbb P\!\left\{\underline R_{\mathbb C}(T)>
    \left\lfloor n^2/24\right\rfloor\right\}
\ \ge\ 1-2^{-n^3/8}.
```

An integer alphabet with $`O(n^2)`$ bits per entry also gives a
polynomial-time sampler whose output has the maximum complex border rank
with probability at least $`1-2^{-n^3}`$ for each $`n\ge4`$.

### Counting low-border-rank points on a grid

Write $`M=n^3`$. Fix a nonnegative integer $`r`$. In each of the $`r`$
summands of a rank decomposition, set the first coordinate of the first
two vectors to one. This gives a polynomial map $`\Phi:\mathbb C^s\to\mathbb C^M`$
of degree at most three with $`s=(3n-2)r`$. Every tensor of rank at most
$`r`$ is in the Euclidean closure of this map's image. Indeed, pad its
decomposition with zero terms if needed, perturb the first coordinates of
the first two vectors in each term to be nonzero, and absorb their
scalings into the third vector. The perturbed tensors converge to the
original. Since every image point has rank at most $`r`$, the closure
is exactly the border-rank-at-most-$`r`$ set.

For an integer $`q\ge2`$, let $`B`$ be the intersection of that set with
$`\{0,\ldots,q-1\}^M`$. For each $`b\in B`$, take the product of the
univariate Lagrange polynomials that indicate its coordinates on the grid.
This gives a polynomial $`P_b`$ of total degree at most $`(q-1)M`$ that
equals one at $`b`$ and zero at every other grid point.
The polynomials $`P_b\circ\Phi`$ are linearly independent. If a linear
combination vanishes identically after composition, the corresponding
combination of the $`P_b`$ vanishes on the image of $`\Phi`$ and hence
on its closure by continuity. Evaluation at each $`b`$ makes its
coefficient zero. Counting the monomials in $`s`$ variables of total
degree at most $`3(q-1)M`$ gives

```math
|B|\ \le\ \binom{s+3(q-1)M}{s}.
```

This adapts the polynomial-dimension counting method of
[Rónyai–Babai–Ganapathy, §3](https://people.cs.uchicago.edu/~laci/papers/zero.pdf)
to grid points in the closure. Holden's earlier
[Proposition 1.2 and Appendix A](../../references/holden-ac-2026-09-14/AC-06-submission.pdf)
use the same cubic pullback to construct a bounded-degree annihilator
at border-rank threshold $`\lfloor n^2/4\rfloor`$.

### Two choices of alphabet

For $`q=2`$ and $`r=\lfloor n^2/24\rfloor`$, we have $`s\le M/8`$.
For $`z>0`$ the binomial theorem gives
$`\binom{N}{s}\le z^{-s}(1+z)^N`$.
With $`N=s+3M`$ and $`z=1/32`$, this yields

```math
|B|\ \le\ 32^s(1+1/32)^{s+3M}
\ \le\ 2^{5M/8}\exp(25M/256)\ <\ 2^{7M/8}.
```

The last inequality uses $`25/256<(\log 2)/4`$. Divide by $`2^M`$ to
bound the failure probability.

For the larger alphabet, set $`r=\lceil M/(3n-2)\rceil-1`$ and
$`h=M-s\ge1`$. Take $`q=2^{5\lceil M/h\rceil}`$ and sample each
entry from $`\{0,\ldots,q-1\}`$ using $`\log_2 q`$ fair bits.
The binomial estimate with $`z=1/(3q)`$ and
$`N=s+3(q-1)M\le3qM`$ gives

```math
\frac{|B|}{q^M}
\ \le\ \frac{(3q)^s e^M}{q^M}
\ \le\ (3e)^M q^{-h}
\ \le\ (3e/32)^M
\ <\ 2^{-M}.
```

Thus a sample exceeds $`r`$ with the stated probability. For $`n\ge4`$,
$`r+1=\lceil n^3/(3n-2)\rceil`$ is the maximum complex border rank by
[Lickteig's generic-rank theorem, Corollary 4.5](https://people.tamu.edu/~jml/lickteig.pdf#page=16).
To bound the bit length, $`27h\equiv (3n)^3\equiv8\pmod{3n-2}`$.
The positive multiple $`27h-8`$ is therefore at least $`3n-2`$,
which gives $`h\ge(3n+6)/27`$. Hence $`\log_2 q=O(n^2)`$, and the
maximum-rank sampler uses $`O(n^5)`$ random bits in total. The Boolean
sampler uses $`n^3`$ random bits. Writing each entry over denominator one
satisfies the rational encoding convention. Selecting a successful
output deterministically in polynomial time remains open.

## References and status

M. Michałek and J. Landsberg,
[*Towards Finding Hay in a Haystack: Explicit Tensors of Border Rank Greater
Than 2.02m*](https://www.theoryofcomputing.org/articles/v021a013/v021a013.pdf),
Theory of Computing 21(13), 2025, §1 and Definition 1.1, distinguishes
polynomial-time explicitness from weaker notions and obtains a linear bound.
The quadratic target and rational-output encoding are an editorial quantitative
formulation of the paper's explicit-versus-generic challenge, not a numbered
conjecture quoted from it.

Benjamin Lovitz's October preprint gives a deterministic polynomial-time
integer construction with border rank at least $`3n-11n^{3/4}`$.
[Preprint, Theorem 1.1](https://arxiv.org/html/2610.08504v1).

## Status check — 2026-09-10

Rechecked the [2025 Landsberg–Michałek paper](https://www.theoryofcomputing.org/articles/v021a013/v021a013.pdf), and searched for explicit superlinear or quadratic border-rank constructions. The July 2026 [Arithmetic circuit lower bounds from sumset expansion](https://arxiv.org/abs/2607.15848), also [ECCC TR26-138](https://eccc.weizmann.ac.il/report/2026/138/), gives semi-explicit tensors over number fields. That does not meet the displayed polynomial-time rational-output requirement. No qualifying quadratic construction was located.

## Reviewed research submission — 14 September 2026

**Author:** Sidney Holden, Center for Computational Biology, Flatiron Institute, Simons Foundation. [Verified affiliation and submission record](../../references/holden-ac-2026-09-14/README.md).

Theorems 2.1–5.3 prove compaction, conditional reductions and a scoped method ceiling. Section 6 supplies finite certificates for dimensions 2–9. A polynomial-time detecting family and all-dimension quadratic lower bound remain missing.

**Status at the time of submission: Open.** [Report](../../references/holden-ac-2026-09-14/AC-06-submission.pdf) · [Independent AI-agent audit and limitations](../../references/holden-ac-2026-09-14/verification/review-ac05-ac06.md). AI assistance disclosed; no external human review, formal verification or Lean checks. Original target and prior-source credit retained.

## Research contribution — 3 December 2026

**Author:** Nima Sahraneshinsamani. [Pinned companion repository (`92bc291`)](https://github.com/snima/ac06-ac10-explicit-lower-bounds/tree/92bc291d43dbacfd122020215eb52cd69e8b85ab) · [Segre $`5\times 5\times 5`$ initial-degree paper (`paper.pdf`)](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/92bc291d43dbacfd122020215eb52cd69e8b85ab/ac06-segre5-initial-degree-paper/paper.pdf) · [Barriers and finite certificates report (`report.pdf`)](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/92bc291d43dbacfd122020215eb52cd69e8b85ab/ac06-ac10-barriers-and-certificates/report.pdf).

1. **Secant initial-degree lower bound of $`17`$ in $`5\times 5\times 5`$:** Modular diagonal Specht reduction and dense-free contracted Gram checks prove $`I_d(\sigma_7)=0`$ ($`d\le 10`$), $`I_d(\sigma_8)=0`$ ($`d\le 13`$), and $`I_d(\sigma_9)=0`$ ($`d\le 16`$) for $`\mathrm{Seg}(\mathbb{P}^4\times\mathbb{P}^4\times\mathbb{P}^4)`$, together with the asymptotic square-format bound $`I_d(\sigma_r)=0`$ for $`d\le 2r - d_0 + 2`$, $`d_0 = 1 + \lfloor n(3n+1)/(n+3)\rfloor`$ (Corollary 5). At degree $`12`$, all $`147`$ positive-score Gram matrices (orders up to $`59\times 59`$, avoiding dense degree-$`12`$ arrays up to $`1{,}275.54\text{ GiB}`$) have full rank modulo $`65521`$, with all required denominators and score scalars verified units in $`\mathbb{Z}_{(65521)}`$. Reproduce via [`reproduce.sh`](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/92bc291d43dbacfd122020215eb52cd69e8b85ab/ac06-segre5-initial-degree-paper/reproduce.sh) and [`ac06_segre5_deg12_summary_65521.json`](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/92bc291d43dbacfd122020215eb52cd69e8b85ab/ac06_segre5_deg12_summary_65521.json).
2. **Proved barriers below $`3n`$:** Proves an $`O(N^{4/3})`$ upper bound ($`O(n^{5/4})`$ for article parameters) on Lovitz's $`T_{e,m}`$, a logarithmic-degree $`\lfloor\lceil\log n\rceil/8\rfloor`$ barrier for truncated border apolarity ($`\dim L_\alpha \le \frac{340}{343}r < r`$ for $`r\ge\lceil 5n/2\rceil`$), full row-rank saturation of tangency flattenings $`\Phi_s(T,T)`$ at rank $`\le 3n`$ ($`s=1,2,3`$ in rectangular formats and every admissible short/long shift in $`7\times 16\times 16`$), unconstrained $`4n`$ square-zero smoothings for every $`7`$-slice tensor ($`\mathcal{D}_{mn}`$ for $`q\le 2m-1`$), and a universal nilpotent kernel-preserving commuting arc for $`r\ge 2n`$, alongside the $`V(J:f^\infty)`$ commutator-defect bound $`\mathop{\mathrm{rank}}\nolimits ([M_i,M_j])\le 2k`$ at $`r=n+k`$.
3. **Finite $`7\times 16\times 16`$ milestone and small-$`n`$ certificates:** Modular Kronecker–Koszul flattenings certify $`\underline{R}_{\mathbb{C}}\ge 5,7,9,10`$ at $`n=3,4,5,6`$, uncover the exact $`24\binom{q}{2}-3\binom{q}{3}`$ triple-syzygy cancellation at $`n=5`$, establish $`\dim\sigma_{48}=1776`$, $`\sigma_{49}=\mathbb{C}^{1792}`$, and $`I_{\le 68}(\sigma_{48})=0`$ in $`7\times 16\times 16`$, and prove $`28\le\underline{R}_{\mathbb{C}}(\mathrm{Cauchy\text{-}7}_{16})\le 49`$. Reproduce via [`reproduce_barriers.sh`](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/92bc291d43dbacfd122020215eb52cd69e8b85ab/ac06-ac10-barriers-and-certificates/reproduce_barriers.sh).

**Scope and disclosure:** The deterministic quadratic border-rank target $`\underline{R}_{\mathbb{C}}(T_n)\ge c n^2`$ remains open (`Partially resolved` status retained). AI assistance is disclosed; all finite-field and rational checks were executed deterministically, and no external human peer review or Lean 4 formalization was performed.
