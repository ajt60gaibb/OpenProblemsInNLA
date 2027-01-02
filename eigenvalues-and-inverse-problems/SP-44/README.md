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

## A direct estimate of the determinant second moment

The notes give a separate estimate for the determinant moment in [Han and Song, Proposition 2.11](https://arxiv.org/abs/2611.25547). For $`q=|z|^2>0`$ and $`\delta=\max_{ij}s_{ij}\to0`$, independence and centering leave only matching permutation terms, giving

```math
M=\mathbb E|\det(zI-X)|^2=\mathrm{per}(S+qI),\qquad
\frac{\log M}{N}\longrightarrow
\begin{cases}q-1&q\le1,\\ \log q&q>1.\end{cases}
```

For the lower bound apply Gurvits' permanent inequality with $`A=S+qI`$, $`r=(1-q)_+`$ and doubly stochastic $`B=rS+(1-r)I`$. It bounds $`\log M`$ below by the sum of $`B_{ij}\log(A_{ij}/B_{ij})+(1-B_{ij})\log(1-B_{ij})`$. Splitting the diagonal terms by the log-sum inequality bounds the first contribution below by $`N[-r\log r+(1-r)\log(q/(1-r))]`$. The second contributes at least $`N(r\log r-r)`$ since the derivative of $`(1-x)\log(1-x)`$ is at least $`-1`$. Use continuous limits at zero.

For the upper bound expand over principal sets $`I`$ of size $`k`$ with weight $`q^{N-k}`$. Put $`v=S\mathbf1_I`$ and $`\gamma=\delta^{1/8}`$. Maximizing each row of the minor at fixed sum $`v_i`$ leaves at most one fractional entry, which can be rounded up to $`\delta`$. Brégman's inequality and Stirling's estimate give, for nonzero rows and sufficiently small $`\delta`$,

```math
\mathrm{per}(S_{I,I})\le\prod_{i\in I}\delta(d_i!)^{1/d_i}
\le e^{-k}\prod_{i\in I}(v_i+\gamma),\qquad d_i=\lceil v_i/\delta\rceil.
```

Since $`\|S\|_2\le1`$ and $`\|S\|_F^2\le N\delta`$, truncation at singular value $`\delta^{1/4}`$ leaves rank at most $`N\delta^{1/2}`$. A Euclidean net therefore groups the vectors $`v`$ into $`\exp(o(N))`$ classes of diameter $`O(\delta^{1/4}\sqrt N)`$. Replacing each by a representative from its class changes the log product by at most $`O(N\delta^{1/8})`$. Each representative has sum $`k`$, so Maclaurin's inequality bounds the sum of products per class by $`\binom Nk(k/N+\gamma)^k`$. The binomial entropy estimate gives the maximum of $`(1-t)\log(q/(1-t))-t`$ on $`[0,1]`$, as asserted. This controls a second moment only. The typical logarithmic potential still needs separate estimates.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-44 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
