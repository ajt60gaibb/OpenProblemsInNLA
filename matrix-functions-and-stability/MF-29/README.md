# MF-29 — Stable updates of the smallest singular vector in AAA

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Rational approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Each support selection deletes a row as it adds a column, and small singular gaps make vector updates delicate. A stable update would remove a dominant cost of adaptive rational fitting.

## Problem statement

For $`m\ge2n`$ complex samples with distinct nodes $`(z_i,f_i)`$ and successively chosen support sets $`S_k`$ of size $`k=1,\ldots,n`$, form $`L_k=[(f_i-f_j)/(z_i-z_j)]_{i\notin S_k,j\in S_k}`$. Can all successive smallest right singular vectors be computed in $`O(mn^2)`$ operations, each for $`L_k+\Delta_k`$ with $`\|\Delta_k\|_2\le\mathrm{poly}(m,n)u\|L_k\|_2`$ at unit roundoff $`u`$, when supports arrive adaptively?

## Relevance

This would accelerate the dominant least-squares step in constructing rational filters while retaining the precision needed to resolve small singular values.

**Possible first step.** Each new AAA support point removes a row and adds a column. The row deletion is the delicate part of a stable update.

## References and status check

Nakatsukasa & Trefethen (2026), p. 587, closing question 1 on §2, normwise formulation. [DOI 10.1017/S0962492925100263](https://doi.org/10.1017/S0962492925100263).

**Editorial formulation.** The authors ask for stable cubic linear algebra. Recomputing all dense singular value decompositions costs $`O(mn^3)`$. This formulation makes the roundoff requirement explicit. Preprint at [arXiv 2510.16237](https://arxiv.org/abs/2510.16237).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Adaptive updates of the smallest singular direction in AAA

The note proposes a gap-free update in a model with exact floating-point input, unrestricted exponent range and substantial extra internal precision. With $`P=1+\lceil\log_2(1/u)\rceil`$ it estimates total cost $`O(mn^2P^3)`$ and normwise backward error $`O((m+n)^2u\|L_k\|_2)`$. The work bound is quadratic in $`n`$ times $`m`$ at fixed precision. The precision dependence and the implementation of the extra-precision kernels need review.

A useful reduction separates stability of the Gram update from the rectangular backward error. For a scaled tall matrix $`A`$ let $`G=A^*A`$ and write $`A=WG^{1/2}`$ with $`W`$ isometric, extending the polar factor across the kernel. If a computed PSD matrix $`\widehat G`$ has a known smallest eigenvector, that vector is a smallest right singular vector of $`W\widehat G^{1/2}`$, with

```math
\|W\widehat G^{1/2}-A\|_2\le\|\widehat G-G\|_2^{1/2}.
```

This requires Gram accuracy of order $`u^2`$ relative to $`\|A\|_2^2`$ for order-$`u`$ backward error. No singular-value separation enters.

To manage adaptive changes of scale, let $`M_0`$ be the largest absolute real or imaginary component at the start of a phase with $`s`$ columns. If fewer than $`s`$ rows have a component at least $`uM_0`$, take a kernel direction on those rows, padded as columns arrive. Old columns only lose rows, so its small residual persists until the scale falls below $`M_0/2`$. Otherwise maintain a scaled Gram decomposition by row downdates and column borders while $`uM_0\le M\le M_0/u`$ for the current maximum $`M`$. Above this range an old coordinate direction has small relative residual. On reentry apply pending row deletions before appending surviving columns. Falling below $`uM_0`$ forces deletion of at least $`s`$ marked rows, charging the restart cost to those deletions. The proposed complexity further relies on secular root finding and fast Cauchy matrix products with controlled rounding errors.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MF-29 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
