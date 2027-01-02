# RA-68 — Which completion does small random initialization select?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The time spent near singular matrices can grow as initialization shrinks. The limiting distribution would quantify the bias of a factorized gradient flow in a minimal completion problem.

## Problem statement

Let $`E(W)=\tfrac12\sum_{j=1}^2(W_{jj}-1)^2`$ for real $`2\times2`$ matrices. For fixed $`N\ge2`$, run

```math
\dot W=-\sum_{k=1}^N(WW^T)^{(N-k)/N}\nabla E(W)(W^TW)^{(k-1)/N}
```

from $`W(0)=\delta G`$ with independent standard Gaussian entries in $`G`$. Identify the limiting law as $`t\to\infty`$ followed by $`\delta\downarrow0`$, conditional on the sign of $`\det G`$.

## Relevance

This small example distinguishes attraction to rank-one completions from convergence to an arbitrary point in the affine plane of perfect fits.

## References and status check

Menon (2024), §14.1 equations (14.1)–(14.5), Gaussian specialization. [*The geometry of the deep linear network*](https://arxiv.org/abs/2411.09004).

**Editorial formulation.** Shin and Yun (2026) analyze a deterministic family of factor initializations and report numerical evidence for Gaussian factors. Gaussian initialization of the product itself is a different distribution. [arXiv 2603.04703](https://arxiv.org/abs/2603.04703)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

Using a signed singular value, the note predicts a symmetric limit with diagonal entries one and a common off-diagonal entry $`X`$. For either determinant sign, $`X`$ is uniform on $`\{-1,1\}`$ except when $`N=2`$ and $`\det G>0`$, in which case its proposed density is $`1/(\sqrt{2}(1+x^2)^{3/2})`$ on $`(-1,1)`$. This law assumes Gaussian initialization of the product and takes the infinite-time limit before sending the scale to zero.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
