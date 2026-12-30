# MF-32 — How much sign symmetry suffices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix stability  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The known endpoint tests leave a range of intermediate minor sizes whose combined effect on the spectrum is unclear. A threshold would quantify the locality of sign-based stability tests.

## Problem statement

For a real order-$`n`$ matrix with all principal minors positive, require $`\det A[I,J]\det A[J,I]\ge0`$ whenever $`|I|=|J|`$ and $`|I\setminus J|\le d`$. Find the smallest $`d=d(n)`$ forcing every eigenvalue into the open right half-plane. Is it bounded independently of $`n`$?

## Relevance

It would quantify how far a local determinant test can certify stability.

## References and status check

Holtz (2002), Problem 2. [*Open problems on GKK tau-matrices*](https://arxiv.org/abs/math/0109030).

**Editorial formulation.** Weak sign symmetry fails in general. Carlson’s theorem handles full sign symmetry. This older question warrants a specialist literature check.

The literature check through 30 December 2026 found no complete resolution of the stated target.
