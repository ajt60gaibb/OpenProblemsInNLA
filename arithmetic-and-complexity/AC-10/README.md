# AC-10 — An explicit rational Valiant-rigid matrix family

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Rating rationale:** Extreme because an explicit family at Valiant’s rank scale would break a longstanding linear-circuit lower-bound barrier; broad importance connects sparse perturbations, matrix structure and computational complexity.  
**Provenance:** rational-field specialization of a source-stated explicit-rigidity target.  
**Last checked:** 2026-11-29  

**Status:** Partially resolved  

For $`A\in\mathbb Q^{n\times n}`$ and an integer $`0\leq r\leq n`$, define its rigidity over $`\mathbb Q`$ by

```math
R_A^{\mathbb Q}(r)
=\min\left\{
|\{(i,j):A_{ij}\ne B_{ij}\}|:
B\in\mathbb Q^{n\times n},\
\mathop{\mathrm{rank}}\nolimits_{\mathbb Q}(B)\leq r
\right\}.
```

Construct a constant $`\delta>0`$ and a family $`A_n\in\mathbb Q^{n\times n}`$ such that a single deterministic algorithm, on input the unary encoding $`1^n`$, outputs all rational entries of $`A_n`$ in binary using polynomially many bit operations in $`n`$, and

```math
R_{A_n}^{\mathbb Q}
\left(\left\lfloor\frac{n}{\log\log n}\right\rfloor\right)
\geq n^{1+\delta}
```

for every sufficiently large integer $`n`$. Here $`\log`$ denotes the natural logarithm. The output convention requires polynomial total bit length; an exponentially long algebraic description does not meet this requirement.

Rigidity measures how resistant a matrix is to rank reduction by sparse entry changes. An explicit family at this scale would supply hard instances for linear circuit computation. The source states the target over a field; this entry explicitly selects rational entries and rational perturbations, rather than asserting that all choices of field are equivalent.

## Partial resolution — explicit lower bound and randomized maximal rigidity

At the requested rank $`r_n=\lfloor n/\log\log n\rfloor`$, rational
Cauchy matrices give a deterministic polynomial-time lower bound
$`\Omega(n\log\log n\,\log\log\log n)`$. Randomized polynomial-time
sampling attains the maximum possible rigidity $`(n-r)^2`$
simultaneously for every rank $`r`$, with failure probability below
$`2^{-n^2}`$. Obtaining $`n^{1+\delta}`$ at $`r_n`$ by a deterministic
polynomial-time rational construction remains open.

### Deterministic construction at the stated rank

Output the rational matrix $`C_{ij}=1/(i+j)`$ for $`1\le i,j\le n`$.
Every square submatrix is nonsingular by the Cauchy determinant formula.
Theorem 3.1 of Shokrollahi, Spielman and Stemann gives a
rigidity lower bound of order $`(n^2/r)\log(n/r)`$ throughout the
stated range $`\log^2 n\le r\le n/2`$. To translate their
below-$`r`$ convention to rank at most $`r_n`$, apply it at
$`r=r_n+1`$. For all sufficiently large $`n`$ this is in the
theorem's range, and the bound is the one displayed above. The same
matrix also gives $`\Omega_\eta(n^{1+\eta}\log n)`$ at rank
$`\lfloor n^{1-\eta}\rfloor`$ for every fixed $`0<\eta<1`$. Each
denominator has $`O(\log n)`$ bits and the full output takes polynomial
bit time in the unary input.
[Shokrollahi–Spielman–Stemann, Theorem 3.1](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/rigid.pdf).

### Randomized construction at every rank

Write $`M=n^2`$ and take $`q=2^{7M}`$. Sample each entry independently
and uniformly in $`\{0,\ldots,q-1\}`$ using $`7M`$ fair bits. For
every $`0\le r< n`$, put $`t=(n-r)^2-1`$. If the resulting matrix
$`A`$ can be made rank at most $`r`$ over $`\mathbb C`$ by changing
at most $`t`$ entries, then $`A=B+E`$, where $`B`$ has rank at
most $`r`$ and $`E`$ is supported on one of the $`\binom Mt`$
coordinate sets of size $`t`$.

Extend the column space of $`B`$ to a subspace of dimension $`r`$.
Choose a set of $`r`$ rows on which the coordinate projection of
this subspace is invertible. The basis matrix $`U`$ with identity
on these rows has $`r(n-r)`$ free coordinates, and $`B=UV`$ for
an arbitrary $`r\times n`$ coefficient matrix $`V`$. This also
covers $`r=0`$, with the empty basis and $`B=0`$. For each choice
of rows and support, $`UV+E`$ is the image of a polynomial map
of degree at most two in

```math
s=r(n-r)+rn+t=M-1
```

variables. For every grid point $`b`$ in this image, multiply the
univariate Lagrange interpolants that indicate its $`M`$ coordinates.
The resulting polynomial equals one at $`b`$ and zero at all other
grid points, and has total degree at most $`(q-1)M`$. Its pullback
through the map has degree at most $`2(q-1)M`$. These pullbacks
are linearly independent because evaluation at one preimage of
each grid point gives the identity matrix. Consequently the number
of grid points in an image is at most

```math
\binom{s+2(q-1)M}{s}\ \le\ (2q)^s e^M.
```

For the bound, use $`\binom Ns z^s\le(1+z)^N`$ with
$`z=1/(2q)`$ and $`N=s+2(q-1)M\le2qM`$.
Dividing by $`q^M`$ shows that each image has sampling probability at most
$`(2e)^M/q`$. Summing over the row choices, support choices and
$`n`$ ranks costs at most a factor $`2^{3M}`$. The probability of
any failure is therefore at most $`(e/8)^M<2^{-M}`$.

For any rational $`A`$ of rank greater than $`r>0`$, choose an
invertible $`r\times r`$ submatrix, permute it to the leading block,
and replace the trailing block by the product of the off-diagonal
blocks with the leading block's inverse between them. The changed
matrix has rational entries and rank $`r`$, and at most $`(n-r)^2`$
entries were replaced. A matrix already of rank at most $`r`$ needs
no changes, and for $`r=0`$ setting the whole matrix to zero gives
the same upper bound. Hence the sampler attains the maximum
simultaneously over both $`\mathbb Q`$ and $`\mathbb C`$. It uses
$`7n^4`$ random bits and writes integer numerators over denominator
one in polynomial bit time.

The argument quantifies the classical generic maximal-rigidity
phenomenon on a finite integer grid. It uses a polynomial-dimension
count as in Rónyai–Babai–Ganapathy.
[Counting method, §3](https://people.cs.uchicago.edu/~laci/papers/zero.pdf) ·
[Generic maximal rigidity and elimination, §2](https://arxiv.org/abs/0910.5301).

## References

1. J. Alman and J. Liang, *Low Rank Matrix Rigidity: Tight Lower Bounds and Hardness Amplification*, arXiv:2502.19580 (2025), Section 1 and Section 1.1: definition of rigidity, uniform polynomial-time explicitness, and the $`n/\log\log n`$ Valiant target. [Paper](https://arxiv.org/html/2502.19580v1).
2. L. Hambardzumyan, K. Myasnikov, A. Riazanov, M. Shirley, and A. Shraibman, *Spiky Rank and Its Applications to Rigidity and Circuits*, ICALP 2026, LIPIcs 374, article 106, Section 1.2.1: explicit rigidity remains insufficient for the relevant circuit lower bounds. [Published paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.106).
3. L. G. Valiant, *Graph-theoretic arguments in low-level complexity*, MFCS 1977, pp. 162–176, the original rigidity connection to linear circuits. [Article](https://doi.org/10.1007/3-540-08353-7_135).
4. Z. Dvir and A. Liu, *Fourier and Circulant Matrices are Not Rigid*, arXiv:1902.07334 (2019), main non-rigidity results for prominent structured candidates. [Paper](https://arxiv.org/abs/1902.07334).

## Status check — 2026-09-10

Rechecked [Alman–Liang, §1](https://arxiv.org/html/2502.19580v1) and the [ICALP 2026 spiky-rank paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.106), and searched for explicit rational Valiant-rigid constructions. The former’s low-rank bounds and conditional amplification do not meet the displayed n/log-log-n rank scale. No polynomial-time rational family meeting the target was located. The conclusion concerns rigidity over the rationals; results in other fields or for random matrices require a separate comparison.

## Research contribution — 3 December 2026

**Author:** Nima Sahraneshinsamani. [Pinned companion repository (`b48cb13`)](https://github.com/snima/ac06-ac10-explicit-lower-bounds/tree/b48cb13fa53e6c02dcbb212fb415256fa34717c8) · [Barriers and finite certificates report (`report.pdf`, §4)](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/b48cb13fa53e6c02dcbb212fb415256fa34717c8/ac06-ac10-barriers-and-certificates/report.pdf).

1. **Non-abelian group-circulant Fourier barriers:** Combining non-abelian group Fourier decomposition, Kivva's Kronecker-product rigidity bound, and $`\mathbb{Q}`$-linear field descent rules out AC-10 exponents $`\delta > \theta_H`$ for group matrices over $`G=H^k`$ ($`\theta_{S_3}\approx 0.257902`$, $`\theta_{D_4}=\theta_{Q_8}=1/6`$), rules out all $`\delta > 0`$ for class functions on $`H^k`$, and rules out all $`\delta > 0`$ whenever $`G`$ contains an abelian subgroup of bounded exponent and index $`N^{o(1)}`$.
2. **Exact rational Gröbner-basis rigidity in small dimensions:** Using bipartite alternating-product-$`1`$ cycle criteria and exact Gröbner bases over $`\mathbb{Q}`$ (`ac10_rigidity_explorer.py`, `inspect_4x4_and_n6.py`), determines exact rank-$`1`$ rigidity $`R_A^{\mathbb{Q}}(1)`$ at $`n=4,5`$ (showing `DistinctPrimes` attains the optimal forest ceiling $`9`$ and $`16`$), exact rank-$`2`$ rigidity $`R_A^{\mathbb{Q}}(2)`$ across all $`\binom{16}{3}=560`$ three-entry patterns at $`n=4`$ (`Circulant_sq_4` and `RandomInt_4` attain $`4`$, while `Cauchy_arith_4`, `Vandermonde_4`, `ExpQuad_4`, and `DistinctPrimes_4` drop to $`\le 3`$), and bounds $`10\le R_A^{\mathbb{Q}}(2)\le 16`$, $`7\le R_A^{\mathbb{Q}}(3)\le 9`$ on the prime-weighted $`6\times 6`$ $`S_3`$ matrix. Reproduce via [`reproduce_barriers.sh`](https://github.com/snima/ac06-ac10-explicit-lower-bounds/blob/b48cb13fa53e6c02dcbb212fb415256fa34717c8/ac06-ac10-barriers-and-certificates/reproduce_barriers.sh).

**Scope and disclosure:** The deterministic $`n^{1+\delta}`$ target at rank $`\lfloor n/\log\log n\rfloor`$ over $`\mathbb{Q}`$ remains open (`Partially resolved` status retained). AI assistance is disclosed; all finite certificates were computed deterministically, and no external human peer review or Lean 4 formalization was performed.

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
