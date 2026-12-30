# SP-44 — Circular law with an inhomogeneous variance profile

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2026-12-30

**Rating rationale:** Spatial inhomogeneity can defeat estimates based on translation invariance. A circular law across these profiles would provide a common spectral benchmark for a wide range of nonnormal random operators.

## Problem statement

For independent centered entries $`X_{ij}=\sqrt{s_{ij}}\xi_{ij}`$ with unit-variance, uniformly subgaussian, bounded-density atoms (real with uniformly bounded densities, or complex with independent real and imaginary parts each having uniformly bounded densities), suppose $`S`$ is doubly stochastic, $`s_{ij}\le C/W`$, $`W\ge N^{1/2+c}`$ for some fixed $`c>0`$ and the profile obeys the following inverse bound. Does the empirical eigenvalue law converge in probability to the uniform disk law? For each fixed $`0<|z|<1`$ assume there exist $`a,b>0`$ independent of $`N,W`$ such that for $`|y_1+1-|z|^2|,|y_2+|z|^2|\le a`$, the inverse of

```math
I_{2N}-\begin{pmatrix}y_2 S&y_1S^\top\\ y_1 S& y_2 S^\top\end{pmatrix}
```

has induced infinity norm at most $`b(\log N)^b`$.

## Relevance

It tests whether inhomogeneity can obstruct the bulk spectrum predicted by isotropic models.

## References and status check

Han (2026 revision), Appendix A, Conjecture A.2(i). [arXiv 2508.18143](https://arxiv.org/abs/2508.18143).

The author withdrew the broader proof in version 3. Results for periodic profiles in [arXiv 2609.01295](https://arxiv.org/abs/2609.01295) do not cover the full class. The technical inverse bound (A.1) is part of the question.

**Solution claimed.** Han and Song, Theorem 1.1 and the remark on independent non-identical entries on pp. 3–4 of [arXiv 2611.25547](https://arxiv.org/abs/2611.25547), claim the circular law when the maximum variance tends to zero. Here subgaussian tails imply uniform integrability of the squared entries before variance scaling. The bounded-density hypothesis gives concentration at most $`O(t)`$ in every radius-$`t`$ disk, hence the required uniform Dini condition. The theorem would cover this question even without the inverse bound. The proof has not been independently audited here.
