# MI-35 — Is the parameter count sufficient for generic diagonal–circulant products?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured products  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Parameter counting leaves open the rank of the product differential in arbitrary dimensions. Sharp generic depth would bound the length of structured fast-transform factorizations.

## Problem statement

For every $`n\ge2`$, does an open dense full-measure subset of $`\mathbb C^{n\times n}`$ consist of products $`B_1\cdots B_{n+1}`$ with odd factors circulant and even factors diagonal?

## Relevance

Sharp depth would give the shortest generic representation of a dense matrix by alternating convolutions and entry scalings.

## References and status check

Huhtanen and Perämäki (2015), Conjecture 1. [paper](https://math.aalto.fi/~mhuhtane/manu.pdf).

**Editorial formulation.** The authors prove a generic $`2n-1`$ factor bound and report derivative tests through order 20. Unlike unitary synthesis, this allows arbitrary complex factors and asks only for generic coverage.

The literature check through 30 December 2026 found no complete resolution of the stated target.
