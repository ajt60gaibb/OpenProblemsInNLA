# IE-48 — Lagged normalization in compact WY block orthogonalization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Orthogonalization  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A normalization delayed by one block lets errors feed back before scaling. Controlling that feedback matters for distributed QR and Krylov methods that combine reductions.

## Problem statement

For the compact WY and inverse compact WY block modified Gram–Schmidt algorithms 11–12 in the source, does $`C u\kappa_2(X)^2<1`$ ensure $`\|I-\widehat Q^T\widehat Q\|_2\le C'u\kappa_2(X)^2`$ on every real full-rank input, using stable intrablock QR where needed and polynomial dimension factors? Here $`u`$ denotes the unit roundoff.

## Relevance

One synchronization per block makes delayed normalization attractive on distributed systems.

## References and status check

Carson et al. (2022), Table 3 and §4.6. [*An overview of block Gram-Schmidt methods and their stability properties*](https://arxiv.org/abs/2010.12058).

**Editorial formulation.** The source conjectures the same order for both compact implementations. The conditioning hypothesis matters because lagged normalization can otherwise lose orthogonality completely.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed analysis of Algorithms 11 and 12 bounds the Gram defect by $`O((m+n+1)^7u\kappa_2(X)^2)`$ when the quantity inside the order symbol is sufficiently small. Keeping each diagonal Gram error multiplied by its triangular block until the end of a prefix avoids an extra factor of the condition number. The argument assumes intermediate Cholesky normalizations, a stable final QR and no overflow or underflow.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
