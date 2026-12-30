# RA-51 — Weighted Laplacians in bounded turnstile streams

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** An exact-real sketch lower bound must survive restrictions on both update size and stream length. This transfer would determine a memory barrier for maintaining spectral graph approximations under deletions.

## Problem statement

Must every randomized one-pass algorithm returning a $`1\pm0.1`$ spectral sparsifier with probability $`2/3`$ use $`\widetilde\Omega(n^{6/5})`$ bits on some polynomial-length stream of signed integer edge updates, with polynomially bounded nonnegative final weights on $`n`$ vertices?

## Relevance

This would transfer a lower bound for exact linear measurements to actual storage.

## References and status check

Y. Chen, Y. Chen & M. Yang (2026), streaming discussion. [arXiv 2611.32524](https://arxiv.org/abs/2611.32524).

Their dimension lower bound matches the linear sketch upper bound up to logarithms. The authors flag the stream length and coordinate range as obstacles to a bit-space transfer.

The literature check through 30 December 2026 found no complete resolution of the stated target.
