# IE-46 — Selective replacement in rank-deficient block QR

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Orthogonalization  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A replaced column changes which data the second projection must control. A proof would validate a practical safeguard for block orthogonalization near breakdown.

## Problem statement

For Stewart’s block classical Gram–Schmidt with selective replacement and reorthogonalization (Algorithm 5 of the source), prove or refute an $`O(u)`$ bound on $`\|I-\widehat Q^T\widehat Q\|_2`$ upon successful return, even for rank-deficient real input, with dimension factors and dependence on the replacement tolerance made explicit. Here $`u`$ denotes the unit roundoff.

## Relevance

Deflating or replacing nearly dependent columns is routine when a block Krylov basis loses rank.

## References and status check

Carson et al. (2022), §4.3, Table 3. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

**Editorial formulation.** The authors give experiments and flag the role of the orthogonalization-fault check. Bounds for ordinary reorthogonalization without replacement do not cover this branch.

The literature check through 30 December 2026 found no complete resolution of the stated target.
