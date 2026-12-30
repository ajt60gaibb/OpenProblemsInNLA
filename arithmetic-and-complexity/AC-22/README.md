# AC-22 — Log-rank and deterministic matrix access

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix complexity  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A small-dimensional real factorization need not visibly organize entries into monochromatic rectangles. The conjecture is a central link between algebraic rank and distributed computation.

## Problem statement

For any Boolean matrix of real rank $`r\ge2`$, can two parties who know the matrix and receive a row and a column index separately determine the entry with $`(\log r)^{O(1)}`$ bits of deterministic worst-case communication?

## Relevance

This tests whether small algebraic rank forces an efficient distributed representation for exact entry queries.

## References and status check

Lovász and Saks (1988), restated by Luo (2026), introduction. [*A Subpolynomial Bound for the Log-Rank Problem*](https://hexagonmath.org/pdf/2612.02635v1).

The recent preprint reports $`\exp(O(\sqrt{\log r\log\log r}))`$ bits. This is subpolynomial in rank and still larger than the desired polylogarithmic guarantee.

The literature check through 30 December 2026 found no complete resolution of the stated target.
