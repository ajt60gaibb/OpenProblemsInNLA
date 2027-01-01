# SP-34 — When do component sizes certify an orthogonal join?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Passing from component counts to orthogonality for every internal edge pattern requires compatible multiplicities across components. A classification would identify when graph sizes alone certify an inverse spectral construction.

## Problem statement

Let $`m,n`$ list the component sizes of two graphs, with lengths $`k\le\ell`$. Put $`\psi=\lceil\ell/k\rceil`$, $`|v|=\sum v_i`$, and $`v_j^*=\#\{i:v_i\ge j\}`$. Assume $`|n|-n_2^*-n_3^*\le|m|\le|n|+m_{\psi+1}^*+m_{\psi+2}^*`$ and $`\min m_i\ge\psi`$. If $`k<\ell`$, also assume

```math
\#\{i:n_i=1\}\le\max\{(\psi-1)k,\psi(\ell-k)/(\psi-1)\}.
```

For which $`(k,\ell)`$ do these tests guarantee that every such graph join is the exact off-diagonal support of a symmetric orthogonal matrix?

## Relevance

It would replace a matrix existence problem by a test on two integer partitions.

## References and status check

Levene, Oblak & Šmigoc (2025), Question 5.5 and Theorem 1.1. [arXiv 2503.20582](https://arxiv.org/abs/2503.20582).

The answer is affirmative for $`k\mid\ell`$, $`k\mid(\ell+1)`$ and $`(3,4)`$, and negative for $`(5,7)`$. The join includes every edge between the two graphs.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

Writing $`u=k\psi-\ell`$, the proposed criterion is $`u\le\psi-1`$ or $`u=k-1`$. It uses the binary compatibility test of Levene, Oblak and Šmigoc to construct matching row sums in the two positive cases. For $`\psi\le u\le k-2`$, the proposed counterexamples join unions of paths of sizes $`m=(\psi,\ldots,\psi)`$ and $`n=(u+3,2,\ldots,2)`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
