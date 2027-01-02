# SP-45 — Counting tiny singular values of shifted band matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A shrinking singular-value interval probes local fluctuations beyond the reach of a global circular law. The count controls a delicate contribution to shifted log determinants and eigenvalue stability.

## Problem statement

Let $`X_{ij}=\sqrt{s_{ij}}\xi_{ij}`$ with independent centered unit-variance entries $`\xi_{ij}`$ whose absolute moments of every fixed order are bounded uniformly. Suppose $`S=(s_{ij})`$ is doubly stochastic, $`\max_{ij}s_{ij}\le C/W`$, $`W\ge N^{c_0}`$ for fixed $`c_0>0`$, and the following inverse bound holds. For each fixed $`0<|z|<1`$ assume there exist $`a,b>0`$ independent of $`N,W`$ such that for $`|y_1+1-|z|^2|,|y_2+|z|^2|\le a`$, the inverse of

```math
I_{2N}-\begin{pmatrix}y_2 S&y_1S^\top\\ y_1 S& y_2 S^\top\end{pmatrix}
```

has induced infinity norm at most $`b(\log N)^b`$. Fix a small $`\tau>0`$ and $`\tau\le |z|\le 1-\tau`$. Is the probability that $`\#\{j:s_j(X-zI)\le W^{-1}\}\ge N^{1+\varepsilon}/W`$ of order $`O_{D,\varepsilon,\tau}(N^{-D})`$ for all $`\varepsilon,D>0`$, where $`s_j`$ denotes a singular value?

## Relevance

The logarithmic determinant in Hermitization is sensitive to an entire tail of tiny singular values.

## References and status check

Han (2026 revision), Appendix A, Conjecture A.4 and (A.6). [arXiv 2508.18143](https://arxiv.org/abs/2508.18143).

Han withdrew Theorem 2.1. The conjectured local law would imply this count. A global weak limit alone would not. The moment and inverse hypotheses in A.1 are required.

The circular law in [arXiv 2611.25547](https://arxiv.org/abs/2611.25547) concerns global eigenvalue measures. The present question asks for fine singular-value counts under moment assumptions alone on the standardized entries.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

At a fixed admissible shift $`z`$, the note proposes to bound the first and reciprocal moments of $`\det((X-zI)^*(X-zI)+t^2I)`$ at $`t=2/W`$ and $`4/W`$. Each singular value below $`2/W`$ after truncation contributes a factor of at least $`5/2`$ to the determinant ratio. The proposed count uses only the moment and variance-profile hypotheses and would leave Han’s entrywise local law open.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
