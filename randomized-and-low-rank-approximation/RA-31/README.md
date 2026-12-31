# RA-31 — Spectral Toeplitz approximation from few entries

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured low rank  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** An estimator must identify the leading frequency content even when the residual has small operator norm and large total energy. This would extend sublinear spectral computation to stationary covariance models.

## Problem statement

Given entry queries to a real PSD Toeplitz $`n\times n`$ matrix $`T`$, can $`\mathop{\mathrm{poly}}\nolimits(k,\log(n/\delta))`$ queries recover a symmetric Toeplitz $`B`$ of rank $`\widetilde O(k\log(2/\delta))`$ with

```math
\|T-B\|_2\le\mathop{\mathrm{polylog}}\nolimits(n)\sigma_{k+1}(T)+\delta\|T\|_F
```

with probability $`0.9`$, for $`1\le k< n`$ and $`0<\delta<1/2`$?

## Relevance

This asks whether one can learn the structure that controls the first omitted singular value.

## References and status check

Kapralov et al. (2022), Thm. 5 and §5, Question 3. [*Toeplitz Low-Rank Approximation with Sublinear Query Complexity*](https://arxiv.org/abs/2211.11328).

**Editorial formulation.** The spectral bound is existential. The sublinear algorithm at [arXiv 2404.13757](https://arxiv.org/abs/2404.13757) controls a Frobenius tail, which can be much larger.

## Solution claim — 2026-12-31

[Issue #535](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/535) by `magna2645` reports the following result and discloses AI assistance.

The proposed polylogarithmic query bound fails already for $`k=1`$ and $`\delta=1/n`$. In odd dimensions there is an $`\Omega(\sqrt n)`$ lower bound on real positive definite circulants, even allowing an arbitrary output matrix. The argument leaves open the broader question of sublinear query complexity.

The two input distributions differ by a rank-one perturbation. Its operator norm is large, but it shifts each observable entry by much less than the standard deviation of that entry.

Let $`n=2p+1`$, $`u=\mathbf 1/\sqrt n`$, $`b=8\sqrt{\log n}`$ and $`L=n^{1/4}`$. Take independent $`Z_0,\ldots,Z_p\sim N(0,1/n)`$ and define

```math
W_{ij}=Z_{\min(|i-j|,\,n-|i-j|)},\qquad
T_h=bI+W+hLuu^\top,\quad h\in\{0,1\}.
```

These are real symmetric Toeplitz matrices. Each Fourier eigenvalue of $`W`$ is a centered Gaussian

```math
Z_0+2\sum_{j=1}^p Z_j\cos(2\pi aj/n)
```

of variance at most $`(1+4p)/n\le2`$. By a union bound, $`\|W\|_2\le b/2`$ with probability $`1-o(1)`$. On that event both inputs are positive definite and

```math
\sigma_2(T_h)\le 3b/2,\qquad \|T_h\|_F\le(3b/2)\sqrt n+L .
```

Thus the requested error is $`o(L)`$. On success we can distinguish the inputs by comparing $`u^\top B u`$ with $`b+L/2`$, since $`|u^\top W u|\le b/2`$.

Consider the transcripts **before** conditioning on the norm event. Include the algorithm's random seed, cap the run at its query budget $`q`$, and extend its decisions arbitrarily on histories impossible for admissible inputs. A previously queried cyclic distance gives no new information. At a new distance the conditional answers under the two hypotheses are Gaussians of variance $`1/n`$ whose means differ by $`L/n`$. This holds adaptively because the unused $`Z_j`$ are independent of the past under each hypothesis.

The chain rule for relative entropy and Pinsker's inequality give

```math
D_{\mathrm{KL}}(\mathcal P_0\|\mathcal P_1)\le\frac{qL^2}{2n},
\qquad
d_{\mathrm{TV}}(\mathcal P_0,\mathcal P_1)\le\frac{L\sqrt q}{2\sqrt n},
```

where $`\mathcal P_h`$ denotes the transcript law. Success probability at least $`0.9`$ on each admissible input would give a test correct with probability at least $`0.9-o(1)`$ under each hypothesis. Hence the total variation distance is at least $`0.8-o(1)`$, forcing $`q=\Omega(n/L^2)=\Omega(\sqrt n)`$. This contradicts the proposed bound since $`\log(n/\delta)=2\log n`$.
