# PF-19 — A polynomial improvement for best separable state

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured optimization  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A spectral method may return a vector of high tensor rank even at the promised optimum. A polynomial gain for product vectors would improve a basic relaxation of nonconvex matrix optimization.

## Problem statement

Given rational $`0\preceq M\preceq I`$ on $`\mathbb R^n\otimes\mathbb R^n`$, suppose the maximum of $`(x\otimes y)^TM(x\otimes y)`$ over real unit vectors is one. Can a polynomial-time algorithm output unit vectors achieving at least $`n^{-1+\delta}`$ for some absolute $`\delta>0`$?

## Relevance

For a projector this asks how well we can approximate a rank-one element of a matrix subspace promised to contain one.

## References and status check

Hopkins and Tiegel (2026), §2.3, polynomial-time target sharpened after Anderson et al. [arXiv 2605.25303](https://arxiv.org/abs/2605.25303).

**Editorial formulation.** Anderson, Hopkins and Rajaraman obtain $`q/n`$ in $`n^{O(\sqrt q)}`$ time. For $`q=n^\delta`$ this time bound is superpolynomial. [arXiv 2608.10147](https://arxiv.org/abs/2608.10147)

The literature check through 30 December 2026 found no complete resolution of the stated target.
