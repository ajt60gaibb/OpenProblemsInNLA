# SP-21 — A finite-precision multipole algorithm for arrowheads

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For a real symmetric arrowhead of unit spectral norm with arbitrary diagonal poles, give an end-to-end rounding analysis of fast multipole accelerated secular-equation diagonalization. Can it return all eigenvectors and eigenvalues with orthogonality and backward errors at most $`\varepsilon`$ in $`\widetilde O(n^2)`$ work and polylogarithmic precision in $`n/\varepsilon`$?

**Source.** Sobczyk (2025), §5 question 1 and Appendix A. [*Deterministic complexity analysis of Hermitian eigenproblems*](https://arxiv.org/abs/2410.21550).

## Proposed solution

Yes, using dyadic preprocessing and a tree of shared source moments. We count bit operations after reading the entries to the indicated absolute accuracy. Assume $`n\ge2`$ and $`0<\varepsilon<1`$.

**Regularization.** Choose a power of two $`\varepsilon/(2^{14}n^2)< h\le\varepsilon/(2^{13}n^2)`$. Round all entries to multiples of $`h`$ with absolute error at most $`h`$. Sort the rounded poles, carrying their couplings along, add $`ih`$ to pole $`i`$ and set any zero coupling to $`h`$. Undo the permutation on output. With $`a`$ the last diagonal entry, $`d_i`$ the poles and $`z_i`$ the couplings, the new matrix $`B`$ differs in norm by at most $`(n+1)h+2\sqrt n h+h\le4nh`$, has norm below two and satisfies $`d_{i+1}-d_i\ge h`$, $`|z_i|\ge h`$. The secular function

```math
f(x)=x-a-\sum_i z_i^2/(x-d_i)
```

has derivative at least one and one eigenvalue as a simple root in each complementary interval of the poles, all in $`(-2,2)`$. If a root $`\lambda`$ lies within $`h/2`$ of $`d_i`$, then

```math
h^2/|\lambda-d_i|\le4+2\|z\|^2/h\le12/h .
```

Write $`r_*=h^3/32`$, $`\tau=hr_*/16`$. Removing open neighborhoods of radius $`r_*`$ around the poles in $`[-2,2]`$ thus leaves $`n`$ closed intervals, each containing one root.

**Multipole evaluation.** Bisect $`[-2,2]`$ to the first depth $`D`$ giving box length at most $`r_*/2`$. At each occupied box of center $`c`$ and radius $`r`$ store the moments

```math
M_j=\sum_{d_i\ \mathrm{in\ box}}z_i^2(d_i-c)^j,\quad 0\le j< L,\quad
L=\left\lceil\log_2(32/(\tau r_*))\right\rceil ,
```

assigning boundary points consistently. For an evaluation point $`x`$ in a retained interval, use $`\sum_{j< L}M_j/(x-c)^{j+1}`$ whenever $`|x-c|\ge2r`$, descending otherwise. Every occupied leaf passes this test. At each level at most two boxes need further descent, so at most $`6(D+1)`$ boxes are evaluated. The omitted term per source is $`z_i^2((d_i-c)/(x-c))^L/(x-d_i)`$, giving total error at most $`4\cdot2^{-L}/r_*\le\tau/8`$.

Put $`p=1+\lceil\log_2(n/\varepsilon)\rceil`$. Since $`D,L=O(p)`$, all centers and the bisection points below have $`O(p)`$ bits. Compute moments and the numerator over the common denominator $`(x-c)^L`$ exactly with dyadic arithmetic. Each product has $`O(p)`$ factors of $`O(p)`$ bits and accumulation needs only logarithmic guard bits, so $`O(p^2)`$ bits suffice. Round each box quotient to a common dyadic grid with absolute error at most $`\tau/(128(D+1))`$ by integer division, then add exactly, refining the grid to include $`x-a`$. This gives total absolute evaluation error at most $`\tau/4`$, including cancellation.

**Reconstruction.** Bisect each interval. If the computed function has modulus at most $`\tau/2`$, accept that point by the derivative bound. Otherwise the sign is correct. At width $`2\tau`$ accept the midpoint. Each root takes $`O(p)`$ evaluations and has error at most $`\tau`$.

The eigenvector before normalization is $`w(\lambda)=(z_i/(\lambda-d_i),1)^T`$ with the first entries indexed by the poles. Replacing the root by its approximation changes each of those entries relatively by at most $`\tau/r_*=h/16`$. Round each component to absolute error $`h/(32n)`$. The resulting normwise relative error is at most $`3h/32`$ since $`\|w\|\ge1`$. Normalization at most doubles this error. Allow another $`h/(32n)`$ per normalized entry by computing the sum of squares exactly and bisecting the unit interval for the absolute normalized components using squared comparisons. All magnitudes before normalization are bounded by $`2/r_*`$, within the same bit budget.

Thus for the exact decomposition $`B=V D_B V^T`$ with matching signs, the computed matrices satisfy $`\|\widehat V-V\|\le\sqrt n h`$, $`\|\widehat D-D_B\|\le\tau`$. The orthogonality defect is at most $`3\sqrt n h`$, and reconstruction error for the input is at most $`4nh+6\sqrt n h+\tau`$. Even replacing the computed vectors by their orthogonal polar factor adds at most $`\sqrt n h`$ to the vector error, giving backward error at most $`4nh+8\sqrt n h+\tau<\varepsilon`$. Preparing moments uses $`O(nDL)`$ operations. The secular solves and the $`n^2`$ output entries together require $`O(n^2\mathop{\mathrm{poly}}\nolimits (p))`$ bit operations.
