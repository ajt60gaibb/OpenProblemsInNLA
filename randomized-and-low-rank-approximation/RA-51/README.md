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

## Research note — 1 January 2027

The note proposes an $`\Omega(n^{6/5}\log n)`$ bit lower bound for one pass over at most $`n^{400}`$ signed unit updates, with output determined by the final state and public coins. It encodes the hard distributions of Chen, Chen and Yang by rounding and adding noise, then applies the reduction of Jiang, Liu and Yu to a finite family of tests of Laplacian energies. The construction allows all intermediate edge weights to remain nonnegative.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
