# FR-01 — Polynomial-time deterministic restricted isometries with nearly linear row count

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-11-29

**Rating rationale:** Uniform efficient deterministic restricted isometries are a foundational derandomization barrier with consequences for sensing, algorithms and numerical approximation.


Does a deterministic algorithm exist, with running time polynomial in $`N`$, which, for every pair of integers $`N\geq2`$ and $`1\leq s\leq N`$, constructs a matrix $`A\in\mathbb R^{m\times N}`$ satisfying

```math
m\leq C s\log^c(2N),\qquad
\|x\|_2\leq\|Ax\|_2\leq2\|x\|_2
\quad\text{whenever }x\in\mathbb R^N,\ |\mathop{\mathrm{supp}}\nolimits(x)|\leq s,
```

for absolute constants $`C,c>0`$? The algorithm must output the entries, rather than merely assert existence. As usual, one may use rational output of polynomial bit length; the fixed distortion interval permits sufficiently fine rational rounding using polynomial bit length of a construction with slack. The row bound is permitted to exceed $`N`$, when the identity is sufficient.

This is the deterministic construction question in the data-streams workshop report, with its original fixed-distortion convention. The sharper optimal-row question below is separately attributed and grouped here. Such matrices would give short, reproducible measurement operators with uniform control of every sparse least-squares subproblem.

## Related stronger question: optimal row count

Does a deterministic algorithm, polynomial in $`N`$, output for every $`N\ge2`$ and $`1\le s\le N`$ a rational matrix $`B\in\mathbb Q^{m\times N}`$ of polynomial bit length such that

```math
m\le C s\log(eN/s),\qquad
\tfrac12\|x\|_2^2\le\|Bx\|_2^2\le\tfrac32\|x\|_2^2
\quad\text{for all }x\in\mathbb R^N\text{ with }|\mathop{\mathrm{supp}}\nolimits x|\le s,
```

for an absolute $`C`$? This is the supplied ADD-022 quantitative formulation of the deterministic-construction gap discussed by Rao, with fixed distortion and an explicit output model. It strengthens the row target of the original question. Both targets are grouped as one entry; randomized constructions do not answer either deterministic question.

## References

1. *Open Problems in Data Streams and Related Topics*, IITK Workshop on Algorithms for Data Streams, 2006. Martin Strauss's Question 21(1), printed p. 10. [Workshop report](https://www.cse.iitk.ac.in/users/sganguly/data-stream-probs.pdf).
2. A. S. Bandeira, *Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science*, lecture notes, Open Problem 5.1 (printed p. 88), a related weaker target with sparsity about $`m^{0.6}/\mathop{\mathrm{polylog}}\nolimits N`$. [Author's notes](https://people.math.ethz.ch/~abandeira/TenLecturesFortyTwoProblems.pdf).
3. A. S. Bandeira, M. Fickus, D. G. Mixon, and P. Wong, *The road to deterministic matrices with the restricted isometry property*, Journal of Fourier Analysis and Applications 19 (2013), pp. 1123–1149. Sections 1 and 4. [Paper](https://arxiv.org/abs/1202.1234).

4. S. Rao, *Satisfying the restricted isometry property with the optimal number of rows and slightly less randomness*, introduction and Theorem 1.1. [Paper](https://arxiv.org/abs/2311.07889).

## Status check — 2026-09-10

Searched “deterministic RIP polynomial time nearly optimal 2025 2026”, “restricted isometry deterministic square root bottleneck 2026”, and current explicit sensing-matrix papers. The August 2026 paper *Compressed sensing matrices from orthogonal spaces over finite fields of odd characteristic* (arXiv:2608.23062) gives particular finite-field constructions and coherence bounds, not the displayed uniform nearly linear row count. No resolution was found for either target. Rao’s v2 theorem achieves optimal rows using randomness and does not settle the stronger deterministic formulation.

**Audit update (2026-09-10):** Rechecked Rao v2: its optimal row count still uses randomness. Searches for deterministic RIP constructions through the audit date found no construction meeting either displayed target. This is a bounded literature check, not a proof that no solution exists.

## Literature update — 2026-11-26

Christian Kümmerle and Dustin G. Mixon construct explicit real matrices
with $`s=m^{2/3-o(1)}`$, vanishing restricted isometry constant and
$`m/N\to0`$ along a family. Theorem 1 and §4.3 describe the construction
and polynomial-time entry computation to prescribed precision. In that
family, $`m=s^{3/2+o(1)}`$ and $`\log N=O(\log m)`$, so both row-count
targets above remain open. The authors supply Lean proofs of the
mathematical bounds and discuss the running time separately.
[Preprint, Theorem 1 and §4.3](https://arxiv.org/html/2611.14475v1) ·
[Authors' Lean source](https://github.com/ckuemmerle/ExplicitRIPTwoThirds).

## Partial resolution — a uniform construction with fewer rows

Let $`h=\lceil\log_2(2s)\rceil`$. For every $`N,s`$ in the problem,
a deterministic polynomial-time algorithm outputs a rational matrix
with the squared-norm distortion interval $`[1/2,3/2]`$ and

```math
m=O\!\left(\min\{N,\ (sh)^{3/2}+(N\sqrt{sh})^{3/4}\}\right).
```

This gives $`m=o(N)`$ for every sequence
$`s=o(N^{2/3}/\log(2N))`$. In particular, it compresses at every
fixed exponent $`s=\lfloor N^\alpha\rfloor`$ with
$`1/2<\alpha<2/3`$, where a quadratic-in-sparsity coherence estimate
with an identity fallback supplies only $`O(N)`$ rows. The proof
uses the Kümmerle–Mixon matrices and sharpens their estimate (16)
by replacing $`\log(2s)`$ with $`\sqrt{\log(2s)}`$. For their
choice $`L=\lfloor\log p\rfloor`$, the new bound guarantees constant
distortion at sparsity $`\lfloor c p^2/(\log p)^3\rfloor`$ for
sufficiently small absolute $`c>0`$, compared with
$`\lfloor c p^2/(\log p)^4\rfloor`$ from (16).
[Kümmerle and Mixon, Proposition 8 and equation (16)](https://arxiv.org/html/2611.14475v1).

### Spectral estimate

In the notation of that preprint, choose a prime
$`p\equiv3\bmod4`$ and $`L\le p`$ translates. The resulting
frame has $`Lp^3`$ columns, $`m=(p-1)(p^2+1)`$ rows,
and Gram matrix $`G=I-\mu H+\nu\bar H`$. Here $`H`$
is the adjacency matrix of the induced graph, $`\bar H`$ is
its complement, $`\mu=O(1/p)`$, and $`\nu=O(1/p^2)`$.
Proposition 8 bounds the number of edges induced by each subset
$`U`$ of at most $`p^2`$ vertices by $`CL|U|^{3/2}`$ for
an absolute $`C`$. Fix any support $`S`$ with
$`|S|\le s\le p^2`$. If $`I,J\subseteq S`$ and
$`1\le |I|\le|J|`$, partition $`J`$ into at most
$`2|J|/|I|`$ pieces of cardinality at most $`|I|`$.
The edges between $`I`$ and each piece are counted at most twice in
the corresponding induced subgraph. This gives, with an adjusted
absolute constant,

```math
\boldsymbol{1}_I^T H\boldsymbol{1}_J
\le CL |J|\sqrt{|I|}.
```

By symmetry, the right-hand side for arbitrary $`I,J\subseteq S`$
is at most $`CL(|J|\sqrt{|I|}+|I|\sqrt{|J|})`$.
For a nonnegative unit vector $`x`$ supported on $`S`$, set
$`S_t=\{i:x_i>t\}`$. Integrate the last inequality for
$`I=S_t,J=S_u`$ over $`t,u\ge0`$ to obtain

```math
x^THx\le 2CL
  \left(\int_0^\infty |S_t|\,dt\right)
  \left(\int_0^\infty\sqrt{|S_t|}\,dt\right).
```

The first integral is $`\|x\|_1\le\sqrt{s}`$. If
$`x_1^*\ge\cdots\ge x_s^*\ge0`$ are the ordered coordinates
with zeros appended, the second is
$`\sum_{j=1}^s x_j^*(\sqrt j-\sqrt{j-1})`$ by summation
by parts. Cauchy–Schwarz bounds it by
$`\sqrt{1+\tfrac14\sum_{j=1}^{s-1}1/j}`$.
Since $`H`$ has nonnegative entries, taking entrywise absolute
values bounds the quadratic form for arbitrary real unit vectors
on $`S`$. The complement has row sums at most $`s`$ on
that support. Therefore

```math
\|G_S-I\|_2
\le C'\left(\frac{L\sqrt{sh}}p+\frac{s}{p^2}\right).
```

### Choice of parameters and rational output

Choose $`p\equiv3\bmod4`$ within a constant factor above
$`K\max\{\sqrt{sh},(N\sqrt{sh})^{1/4}\}`$, with fixed
absolute $`K`$ large enough. The prime number theorem in
arithmetic progressions supplies a prime in that range. Trial division
finds it in time polynomial in $`N`$. Take
$`L=\lceil N/p^3\rceil\le p`$, which holds since $`p^4\ge N`$.
Then $`s\le p^2`$ and the spectral estimate is at most
$`1/4`$, because $`L\le1+N/p^3`$. Retain any
$`N`$ columns. Section 4.3 constructs the rational Gram matrix
and factors it in polynomial time to any prescribed polynomial bit
precision. Round the factor with Frobenius error at most $`1/16`$,
using $`O(\log(2Nm))`$ fractional bits per entry. On a unit
$`s`$-sparse vector the norm changes by at most $`1/16`$,
so its square remains in $`[1/2,3/2]`$. Use the identity if
$`m\ge N`$. Multiplying the rounded factor by $`3/2`$ gives
the original distortion interval $`[1,2]`$ in norm.
[Kümmerle and Mixon, §4.3](https://arxiv.org/html/2611.14475v1) ·
[Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html).

### The original row target at polylogarithmic sparsity

The standard coherence approach gives the original row target
for every fixed $`b>0`$ on the range
$`1\le s\le(\log(2N))^b`$. In fact, the rational construction below
has $`m=O(s^2\log(2N))`$, which is
$`O(s\log^{b+1}(2N))=o(N)`$ on that range as $`N\to\infty`$.
[Bandeira, Fickus, Mixon and Wong, §2.1](https://arxiv.org/abs/1202.1234).

For an explicit polynomial-time guarantee, index the columns by
distinct $`j\in\mathbb F_2^d`$, where $`d=\lceil\log_2 N\rceil`$.
Each row uses a point $`z\in\mathbb F_2^d`$ and entries
$`(-1)^{z\cdot j}`$. Put $`\eta=1/(8s)`$, $`t=1+\eta`$,
and take $`m=q^2`$, the first square at least
$`512s^2\lceil\log_2(2N)\rceil`$. For every nonzero mask
$`u\in\mathbb F_2^d`$, write
$`C_u=\sum_{\ell=1}^m(-1)^{z_\ell\cdot u}`$.
With rows initially independent and uniform, the expectation of
$`\sum_{u\ne0}(t^{C_u}+t^{-C_u})`$ is

```math
2(2^d-1)\left(\frac{t+t^{-1}}2\right)^m
\le 4N e^{m\eta^2/2}
< e^{m\eta^2}.
```

The first inequality uses
$`(t+t^{-1})/2=1+\eta^2/(2(1+\eta))`$.
If $`|C_u|\ge2m\eta`$ for some mask then the same potential is
at least $`t^{2m\eta}\ge e^{m\eta^2}`$.
Fix the rows one at a time by conditional expectation. Each step
tests at most $`2N`$ candidate rows and at most $`2N`$ masks,
and each term is a rational power of $`t`$ times a shared factor
from the unfixed rows. All integer exponents and rational bit lengths
are polynomial in $`N`$. A candidate with conditional expectation
at most the current value exists by averaging. Thus all
$`|C_u|/m<1/(4s)`$. Dividing the sign rows by $`q`$ gives
rational unit columns with those correlations. Gershgorin's theorem
gives squared-norm distortion in $`[3/4,5/4]`$ on every support
of size at most $`s`$. Scaling by $`3/2`$ gives the norm
interval of the original problem.

The row bounds above leave the nearly linear row target at general
sparsity and the uniform optimal-row target open.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
