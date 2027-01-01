# SP-29 — Sharp crowding of small singular values under shifts

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** The small-ball exponent scales quadratically with the number of collapsing directions, leaving little room for dimension-dependent losses. Uniform estimates would strengthen smoothed analysis of rank and eigenvalue conditioning.

## Problem statement

Let $`M_{ij}`$ be independent real variables with densities bounded by $`K\sqrt n`$ and let $`A`$ be deterministic real of order $`n`$. With singular values decreasing, is

```math
\Pr[\sigma_{n-k+1}(A+M)\le k\varepsilon/n]\le(CK\varepsilon)^{k^2}
```

for all $`1\le k\le n`$ and $`\varepsilon>0`$ with universal $`C`$?

## Relevance

This controls the probability of a numerical nullspace of dimension at least $`k`$.

## References and status check

Banks et al. (2020), Conjecture 7.3. [*Overlaps, Eigenvalue Gaps, and Pseudospectrum under real Ginibre and Absolutely Continuous Perturbations*](https://arxiv.org/abs/2005.08930).

**Editorial formulation.** The source allows additional moment hypotheses. The fixed-$`k`$ estimates in [arXiv 2301.04981](https://arxiv.org/abs/2301.04981) have the key exponent, with losses or extra assumptions. Uniformity in $`k`$ is essential.

## Solution claim — 2026-12-31

[Issue #532](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/532) by `magna2645` gives this AI-assisted proof.

Let $`n\ge9`$, $`D=n^4`$, $`A=DI_n`$, $`\varepsilon=n^{-5/2}`$ and $`a=\varepsilon/n`$. Use i.i.d. entries of density $`\sqrt n`$ on $`[0,(1-n^{-3})/\sqrt n]\cup[-D-a/2,-D+a/2]`$ and zero elsewhere. The second interval has mass $`n^{-3}`$. With probability $`n^{-2}(1-n^{-3})^{n^2-1}\ge1/(2n^2)`$, exactly one entry falls there and it lies on the diagonal.

Permute it to the first position and write $`A+M=\left(\begin{smallmatrix}b&r^\top\\c&B\end{smallmatrix}\right)`$. Then $`|b|\le a/2`$, $`\|r\|_2,\|c\|_2\le1`$ and $`\|B-DI\|_2\le\|B-DI\|_F\le\sqrt n`$. Testing on $`(1,-B^{-1}c)`$ gives

```math
\sigma_n(A+M)\le |b-r^\top B^{-1}c|\le a/2+(n^4-\sqrt n)^{-1}\le a.
```

Thus the probability divided by $`\varepsilon`$ is at least $`\sqrt n/2`$, disproving the density-only bound for $`k=K=1`$. The variances of $`\sqrt n M_{ij}`$ are unbounded. [Tikhomirov, Theorem 1.3](https://arxiv.org/pdf/1707.09656#page=5) assumes additional decay in (C2).
