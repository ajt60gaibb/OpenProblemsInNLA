# MF-27 — Do all poles of the best rational approximants escape?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An individual pole can escape the control of asymptotic counting measures. A uniform exclusion region would guide the choice of stable shifted solves for exponential integrators.

## Problem statement

Fix $`j\ge1`$. For best uniform real type-$`(n,n)`$ rational approximants to $`\varphi_j(x)=\sum_{k\ge0}x^k/(k+j)!`$ on $`(-\infty,0]`$, does the minimum distance from any actual pole to this half-line tend to infinity with $`n`$?

## Relevance

The closest pole determines the largest resolvent norm one may encounter when evaluating the partial fractions on a negative semidefinite Hermitian matrix.

## References and status check

Schmelzer (2026), §5, second question and reference [18], Conjecture 1. [arXiv 2609.14489](https://arxiv.org/abs/2609.14489).

The limiting distribution cannot rule out isolated exceptional poles. Computations through degree 20 suggest even linear separation.

The literature check through 30 December 2026 found no complete resolution of the stated target.
