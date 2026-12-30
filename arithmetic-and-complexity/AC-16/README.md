# AC-16 — Stability at twelve bilinear additions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Fast multiplication  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Coefficient cancellation can save additions while increasing propagation of roundoff through basis changes. The optimum would quantify the stability cost of a minimal-addition recursive kernel.

## Problem statement

Among exact real alternative-basis $`2\times2`$ multiplication schemes using seven products and twelve additions in the bilinear phase, determine the infimum of the following stability factor. Write the two input encoding matrices as $`\phi U,\psi V`$ and the output decoding matrix as $`\nu W`$, where $`\phi,\psi,\nu`$ are the basis maps. For $`j=1,\ldots,7`$, let $`a_j,b_j`$ be the column sums of $`|\phi|\,|U|`$ and $`|\psi|\,|V|`$ respectively in column $`j`$, with entrywise absolute values. Set $`E=\max_k\sum_{j=1}^7 (|\nu|\,|W|)_{kj}a_j b_j`$.

## Relevance

The factor enters the error bound to the power of the recursion depth. A small improvement changes the asymptotic error exponent.

## References and status check

Schwartz, Toledo, Vaknin and Wiernik (2026), Definition 3.2 and §7. [DOI 10.1007/s00211-026-01531-9](https://doi.org/10.1007/s00211-026-01531-9).

The leading arithmetic coefficient five is attainable. The paper improves the stability bound at that cost but leaves its optimum unresolved. Standard-basis optimizations omit the transformation costs.

The literature check through 30 December 2026 found no complete resolution of the stated target.
