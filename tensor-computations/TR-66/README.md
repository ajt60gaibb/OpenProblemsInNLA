# TR-66 — Subcubic relative-error CP fitting

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Quantum approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Maintaining the exact target rank while refining a sampled fit is difficult when the best residual is small. A subcubic guarantee would improve the accuracy of tensor compression with limited access.

## Problem statement

For fixed $`k`$ and $`0<\varepsilon<0.1`$, given coherent fiber access to a real $`n\times n\times n`$ tensor $`A`$ at cost $`O(n)`$ per fiber and access to QRAM, can a quantum algorithm in $`O_{k,\varepsilon}(n^{3-c})`$ time for some $`c>0`$ output classical factors of CP rank at most $`k`$ with squared Frobenius error at most $`(1+\varepsilon)\mathop{\mathrm{OPT}}\nolimits`$ with probability $`0.9`$? Assume an attained positive optimum and the bit-size, factor-norm and residual promises of Thm. G.7 with sufficiently small bit exponent.

## Relevance

This asks whether reading a vanishing fraction of the data permits near-optimal tensor approximation in this access model.

## References and status check

Song, Woodruff & Zhang (2025, revised 2026), concluding questions and Thm. G.7. [*Sublinear Time Quantum Sensitivity Sampling*](https://arxiv.org/abs/2509.16801).

The theorem obtains $`2+\varepsilon`$ under these promises. The question concerns a classical output, so preparing a quantum representation of the factors alone would leave the target open.

Here $`\mathrm{OPT}`$ is the minimum squared Frobenius residual at CP rank at most $`k`$. Theorem G.7 assumes $`O(n^\delta)`$ bits per entry, $`n^\delta\ge\log n`$, $`\varepsilon\ge2^{-n^\delta}`$ and $`\mathrm{OPT}\ge2^{-n^\delta}\|A\|_F^2`$. An optimal triple of factor matrices must have Frobenius norms at most $`2^{O(n^{\delta'_2})}`$, where $`n^{\delta'_2}=C_0 n^\delta 2^{O(k^2/\varepsilon)}`$ as specified in Lemma G.6.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed quantum algorithm samples fibers in all three orientations to approximate the mode spaces, estimates the projected tensor by leverage sampling, and imposes CP rank at most $`k`$ only in a final fixed-dimensional fit. The claimed squared error is at most $`(1+\varepsilon)\mathop{\mathrm{OPT}}\nolimits`$ with probability at least $`0.9`$, with classical output factors. The subcubic time estimate assumes fixed $`k,\varepsilon`$, coherent access and QRAM, an attained positive optimum, and a sufficiently small bit exponent for binary rational or fixed-point entries under the stated promises.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
