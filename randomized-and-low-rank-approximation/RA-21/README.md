# RA-21 — Can any decoder beat sketch-and-solve for least squares?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized least squares  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A sharp lower bound must control nonlinear estimators that exploit the observed sketch itself. The answer would set a benchmark for one of the standard randomized least-squares solvers.

## Problem statement

Fix $`r+1<\ell< n`$. From $`(S,SA,Sb)`$ alone, with $`S\in\mathbb R^{\ell\times n}`$ oblivious and full row rank, is the smallest possible worst-case ratio $`\mathbb E\|A\hat x-b\|_2^2/\min_x\|Ax-b\|_2^2`$ equal to $`1+\frac{n-\ell}{n-r}\frac{r}{\ell-r-1}`$ over full-column-rank $`A\in\mathbb R^{n\times r}`$ and inconsistent $`b`$, even allowing arbitrary randomized decoders?

## Relevance

This asks whether a better decoder can improve on solving the sketched system exactly.

**Possible first step.** The proposed constant is already attainable. The challenge is a lower bound that covers nonlinear reconstructions from the same compressed data.

## References and status check

Epperly & Webber (2026), Conjecture 7.1(a) and Theorems 2.1–2.2. [*Sharp analysis of sketched least squares and randomized low-rank approximation*](https://arxiv.org/abs/2605.19096).

A Haar orthonormal row sketch achieves the factor. The matching lower bound optimizes the sketch within the standard solver. This is the single-response real version of the stronger conjecture.

The literature check through 30 December 2026 found no complete resolution of the stated target.
