# RA-38 — Sparsity needed for one-sided subspace injection

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Subspace embeddings  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Overlapping sparse columns can cancel along a direction chosen after observing the sketch. Understanding these cancellations without extra assumptions would bound the cost of rank-preserving transforms in sparse solvers.

## Problem statement

Let $`S\in\mathbb R^{k\times n}`$ be oblivious, $`\mathbb E S^\top S=I`$, with $`k=O(r)`$ and at most $`s`$ nonzeros per column. If $`\Pr(\sigma_{\min}(SU)\ge c)\ge0.9`$ for each fixed orthonormal $`n\times r`$ matrix $`U`$ and absolute $`c>0`$, must $`s=\Omega(\sqrt{\log r})`$ in the worst ambient dimension?

## Relevance

Only a lower singular value bound is needed in several fast factorizations.

## References and status check

Beretta et al. (2026), abstract and lower bound, sharpening Simons Problem 5.5. [*Optimal Injectivity of the SparseStack*](https://arxiv.org/abs/2611.12867).

**Editorial formulation.** SparseStack attains the proposed order. The lower bound loses a factor $`\sqrt{\log\log r}`$ and assumes a row-overlap condition in the transposed convention. The unrestricted bound is an editorial sharpening.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed bound $`s=\Omega_{K,c}(\sqrt{\log r})`$ uses only $`k\le Kr`$, $`\mathbb E\|S\|_F^2\le n`$ and the guarantee for coordinate subspaces when $`n\ge100r^2`$. The argument groups rounded coordinates that frequently occur together and changes the intensity of a Poisson sample to approximate one sampled column by the others. This would remove the overlap hypothesis and match the sparsity order achieved by SparseStack.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
