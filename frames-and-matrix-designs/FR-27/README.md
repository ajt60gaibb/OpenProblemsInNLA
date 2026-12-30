# FR-27 — Full recovery with a single random Fourier diffuser

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** One random mask creates correlated measurement rows, making independent-sample recovery arguments difficult to apply. A sharp algorithmic threshold would inform both fast phase retrieval and optical measurement design.

## Problem statement

Let $`x`$ be uniform on the complex unit sphere in dimension $`n`$, $`m=\lceil\alpha n\rceil\ge n`$, $`P`$ the zero-padding map, $`F`$ the normalized $`m`$-point Fourier matrix, and $`D`$ diagonal with independent uniform unit phases. For $`A=FDFP`$, determine the infimum of $`\alpha`$ allowing a polynomial-time estimator from $`A,|Ax|^2`$ with $`\mathbb E\min_{|\zeta|=1}\|\hat x-\zeta x\|_2^2\to0`$ as $`n\to\infty`$, with $`D`$ independent of $`x`$ and expectation over all randomness.

## Relevance

A sharp threshold would quantify the sampling cost of replacing a dense random measurement matrix by a pair of fast transforms and one mask.

## References and status check

Allain et al. (2025), Phasebook Q6.5, zero-padded algorithmic formulation. [*Phasebook: a survey of selected open problems in phase retrieval*](https://link.springer.com/article/10.1007/s43670-025-00117-0).

**Editorial formulation.** The survey reports an empirical transition near three for the single-diffuser model. It asks for rigorous thresholds. Padding and the computational criterion are specified here.

The literature check through 30 December 2026 found no complete resolution of the stated target.
