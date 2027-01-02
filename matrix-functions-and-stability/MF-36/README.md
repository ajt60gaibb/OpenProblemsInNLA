# MF-36 — Does the rescaled lowest eigenvalue of a three-matrix Karcher mean converge?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix means  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Noncommuting Toeplitz factors interact with a diagonal that degenerates near one boundary. The edge constant would quantify conditioning information absent from the limiting distribution of the mean.

## Problem statement

Write $`T_n(f)=[\widehat f(i-j)]`$, $`D=\mathrm{diag}((j/n)^2)_{j=1}^n`$ and let $`X_n`$ be the positive definite solution of $`\sum_{A}\log(X_n^{-1/2}AX_n^{-1/2})=0`$ for $`A=T_n(3+2\cos\theta),D,DT_n(4-2\cos\theta)D`$. Does $`n^2\lambda_{\min}(X_n)`$ converge to a strictly positive limit, and what is it?

## Relevance

The limit tests whether symbol zeros predict the sharp conditioning of a structured multivariate mean.

## References and status check

Khan (2025), §§4.2.3 and 4.2.8.2, Table 4.2, leading-constant refinement. [*GLT matrix-sequences and few emblematic applications*](https://arxiv.org/abs/2511.06312).

**Editorial formulation.** The table indicates a doubling ratio close to four. The formula here uses the matrices in §4.2.3 because the later discussion prints a different third symbol. Distributional closure was subsequently proved for symbols positive definite almost everywhere. [arXiv 2611.27335](https://arxiv.org/abs/2611.27335)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

With the third symbol $`4-2\cos\theta`$ as in the question, the note predicts that $`a_N=N^2\lambda_{\min}(X_N)`$ decreases to a limit $`L\ge 2^{1/3}`$. Compressing two overlapping restrictions with sine and cosine weights gives the proposed enclosure $`a_N/(1+\pi^2/(8N^2))\le L\le a_N`$. The note also gives a procedure to bound each finite mean by rational matrices.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
