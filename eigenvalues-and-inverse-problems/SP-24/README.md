# SP-24 — Minimum eigenvalue separation for symmetric integer matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Integer coefficients impose arithmetic restrictions on tiny gaps that interact with orthogonal diagonalization. Extremal gaps determine how many bits can be needed to isolate symmetric eigenvalues.

## Problem statement

Among real symmetric $`n\times n`$ integer matrices with $`|a_{ij}|\le 2^b`$ and at least two distinct eigenvalues, determine the largest possible $`-\log_2\min_{\lambda_i\ne\lambda_j}|\lambda_i-\lambda_j|`$ up to polylogarithmic factors. Is its growth linear or quadratic in $`n`$ for fixed $`b`$?

## Relevance

The answer controls how much precision is needed to distinguish exact eigenspaces.

## References and status check

Srivastava (2023), Q3 and equation (4). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The general quadratic exponent is essentially attained by nonsymmetric constructions in [arXiv 2212.07032](https://arxiv.org/abs/2212.07032). The survey gives only linear-exponent examples for the Hermitian problem.

## Solution claim — 2026-12-31

[Issue #521](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/521) by `magna2645` reports the following result and discloses AI assistance.

Write $`\delta(A)`$ for the minimum distance between **distinct** eigenvalues. Over the matrices in SP-24, uniformly for $`b\ge 0`$ as $`n\to\infty`$,

```math
\max_A \log_2\frac{1}{\delta(A)}
=\Theta\!\left(n^2(b+\log_2 n)\right).
```

In particular the answer for fixed $`b`$ is $`\Theta(n^2\log n)`$. The construction uses real symmetric integer matrices and allows other eigenvalues to have multiplicity.

The upper bound follows from the discriminant of the monic square-free part of the characteristic polynomial. It is a nonzero integer, and every pairwise distance is at most $`2n\,2^b`$. Isolating the smallest distance in the product gives the bound.

For the reverse bound, the idea is to start with a small positive eigenvalue $`t`$ and attach two different blocks whose resolvents agree to high order at zero. The two resulting eigenvalues are separated by at most a high power of $`t`$.

**1. A small eigenvalue.** Put $`N=\lfloor n/6\rfloor`$ and $`h=\lfloor 2^b\rfloor`$. There is an invertible integer matrix $`B`$ of order $`N`$ with entries bounded in absolute value by $`h`$ and

```math
t=\sigma_{\min}(B)\le 2^{-\Omega(N(b+\log_2 N))}.
```

Indeed, [Alon and Vũ, Main Theorem, part 2](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=4) give a zero-one matrix whose inverse has an entry of magnitude at least $`N^{N/2}2^{-O(N)}`$. Also, if $`S`$ is the upper shift, the top right entry of $`(I-hS)^{-1}`$ is $`h^{N-1}`$. Taking the better of the two bounds proves the assertion.

Let $`H`$ be the symmetric block matrix with zero diagonal blocks and off-diagonal blocks $`B`$ and $`B^\top`$. Its smallest positive eigenvalue is $`t`$. Choose a coordinate vector $`e`$ with nonzero projection onto that eigenspace.

**2. Two attachments.** For $`\sigma=\pm1`$, let $`R_\sigma`$ be the adjacency matrix of the path on $`N`$ vertices with its last diagonal entry changed to $`\sigma`$. Then $`C_\sigma=R_\sigma^{-1}`$ has entries in $`\{0,1,-1\}`$. Indeed, the leading principal determinants starting with order zero follow $`1,0,-1,0,\ldots`$ until the final step, which gives $`\pm1`$. The trailing determinants start with $`1,\sigma`$ and follow the recurrence $`D_j=-D_{j-2}`$. For $`i\le j`$ the corresponding inverse entry is, up to sign, the product of the leading determinant of order $`i-1`$ and the trailing one of order $`N-j`$, divided by the full determinant, by cofactor expansion along the path.

Since $`\|R_\sigma\|_2\le2`$, for $`0< x<1/2`$ we have

```math
f_\sigma(x)=e_1^\top(xI-C_\sigma)^{-1}e_1
=-\sum_{r\ge1}x^{r-1}(R_\sigma^r)_{11}.
```

Only closed walks from vertex 1 using the loop at vertex $`N`$ an odd number of times distinguish the signs. The shortest has length $`2N-1`$, and all such differences have the same sign. There are at most $`2^r`$ walks of length $`r`$ from vertex 1. Thus

```math
0 < f_-(x)-f_+(x)\le \frac{4(2x)^{2N-2}}{1-2x}.
```

**3. The gap.** Let $`g(x)=e^\top(xI-H)^{-1}e`$. Both $`g`$ and $`f_\sigma`$ vanish at zero, by the block form of $`H^{-1}`$ and the first diagonal entry of $`R_\sigma`$, respectively. Both decrease strictly on $`(0,t)`$ for $`N`$ large enough that $`t<1/4`$. Also $`g(t^-)=-\infty`$ by the choice of $`e`$.

By the Schur complement, the eigenvalues in this interval of

```math
D_\sigma=\begin{pmatrix}H&ee_1^\top\\e_1e^\top&C_\sigma\end{pmatrix}
```

are precisely the zeros of $`F_\sigma=1/g-f_\sigma`$. Its endpoint limits are $`-\infty`$ and $`-f_\sigma(t)>0`$. Moreover,

```math
-g'(x)=\|(xI-H)^{-1}e\|_2^2\ge g(x)^2,
\qquad F_\sigma'(x)\ge1.
```

Each sign therefore gives a unique root $`x_\sigma`$. Since $`F_+>F_-`$, we have $`x_+< x_-`$ and

```math
0 < x_- - x_+\le F_+(x_-)
=f_-(x_-)-f_+(x_-)
\le \frac{4(2t)^{2N-2}}{1-2t}.
```

Finally, take $`D_+\oplus D_-`$ and pad with zeros to order $`n`$. It contains both distinct eigenvalues, all entries satisfy the required bound, and taking logarithms gives the claimed lower bound.
