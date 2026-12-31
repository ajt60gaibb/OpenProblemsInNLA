# SP-47 — Can cycle balance predict eigenvalues of non-Hermitian block Toeplitz systems?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured spectra  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** Cycle identities constrain the symbol pointwise, whereas symmetrization of the finite matrices must control nearly singular blocks. The result would extend spectral predictions to coupled non-Hermitian discretizations.

## Problem statement

Fix $`k`$ and real $`L^2[-\pi,\pi]`$ functions $`f_{ij}`$. Each off-diagonal $`f_{ij}`$ is zero or has $`T_n(f_{ij})`$ positive definite for every $`n`$, with $`T_n(f)=[\hat f_{r-s}]`$. On every index cycle assume the products of the $`f_{ij}`$ in both directions agree almost everywhere. Do the empirical eigenvalue measures of $`[T_n(f_{ij})]_{i,j=1}^k`$ converge to the average over uniform $`\theta`$ of the empirical eigenvalue measure of $`[f_{ij}(\theta)]`$?

## Relevance

This would reduce spectral prediction for large nonsymmetric coupled systems to small matrix eigenproblems at individual frequencies.

## References and status check

Adriani and Tento (2026), Conjecture 5.1. [*A note on the spectral distribution of non-Hermitian block matrices with Toeplitz blocks*](https://arxiv.org/abs/2604.03823).

The authors prove the block-tridiagonal case with bounded symbols and strictly positive essential lower bounds on adjacent off-diagonal symbols. Their proof uses uniform geometric-mean estimates. The repository’s [SP-14](../../eigenvalues-and-inverse-problems/SP-14/README.md) treats a scalar symbol.

## Solution claim — 2026-12-31

[Issue #543](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/543) by `magna2645` reports the following result and discloses AI assistance.

More generally, the asserted weak convergence holds for any fixed-size matrix symbol $`F\in L^2`$ whose eigenvalues are real almost everywhere, even if the symbol is defective. For earlier results on bounded symbols see [Donatelli, Neytcheva and Serra-Capizzano](https://doi.org/10.1007/978-3-0348-0297-0_15).

**Real spectrum.** Each off-diagonal symbol is nonnegative almost everywhere, since testing its Toeplitz sections on Fourier vectors gives nonnegative Fejér means. At a point where all hypotheses hold, draw an arc for each positive off-diagonal entry. Within a strongly connected component every arc lies on a simple directed cycle, so its reverse is present by cycle balance. The ratios $`d_j/d_i=f_{ij}/f_{ji}`$ along these edges define consistent positive weights by the same cycle identities. Conjugating the component by $`\mathrm{diag}(\sqrt{d_i})`$ makes it real symmetric. Ordering the components gives a block triangular matrix with real spectrum.

**Sampling the symbol.** Use normalized circle measure $`\nu`$ and the Frobenius norm in $`L^2`$. After a permutation let $`T_n(F)`$ denote the section with matrix-valued entries. Let $`\bar F_j`$ be the averages on equal circular cells $`I_j`$ centered on the Fourier grid. For the block Fourier unitary $`U_n`$ with the matching sign convention,

```math
n^{-1/2}\left\|U_n^*T_n(F)U_n-\bigoplus_j\bar F_j\right\|_F\longrightarrow 0 .
```

For a fixed trigonometric polynomial the circulant built from center samples differs from the section only in bounded corner blocks, and replacing samples by averages costs $`o(1)`$ in this normalization. Both maps have normalized Frobenius norm bounded by $`\|F\|_{L^2}`$ by Parseval and Jensen respectively. Density gives the assertion.

The averages could lose the real-spectrum property. In each cell choose a value $`F_j`$ of the symbol with real spectrum satisfying

```math
\|F_j-\bar F_j\|_F^2\le 2n\int_{I_j}\|F-\bar F_j\|_F^2\,d\nu .
```

This is possible by averaging. The cell averages converge to $`F`$ in $`L^2`$ by density, so the step function taking values $`F_j`$ does too. We may thus use $`F_j`$ in the preceding approximation.

**Suppressing the strictly upper triangles.** Take a unitary Schur form of each $`F_j`$. For fixed $`0 < \delta < 1`$, multiply on the right by $`S=\mathrm{diag}(1,\delta,\ldots,\delta^{k-1})`$ and on the left by $`S^{-1}`$. Every strictly upper entry shrinks by a factor at most $`\delta`$. Apply this direct sum of similarities, including the Schur bases, to both matrices in the approximation. For the resulting matrix $`A`$ similar to $`T_n(F)`$ and the real diagonal $`D`$ of sample eigenvalues,

```math
n^{-1/2}\|A-D\|_F\le \delta^{1-k}o(1)+
\delta\left(n^{-1}\sum_j\|F_j\|_F^2\right)^{1/2}.
```

In a Schur basis of $`A`$, its strictly upper part has norm at most $`\|A-A^*\|_F/\sqrt 2\le\sqrt 2\|A-D\|_F`$. Deleting it gives a normal matrix with the same eigenvalues. Hoffman–Wielandt against $`D`$ and the triangle inequality now bound the optimal Euclidean matching error of the two eigenvalue lists by $`(1+\sqrt 2)\|A-D\|_F`$. Taking $`n\to\infty`$ first and then $`\delta\downarrow 0`$ makes the bounded Lipschitz distance of their empirical laws vanish.

Finally, averaging a bounded continuous test function over the roots of a fixed-size characteristic polynomial gives a bounded continuous function of the entries. Convergence in measure of the sample step functions therefore gives the required limiting law for $`D`$, and hence for the sections.
