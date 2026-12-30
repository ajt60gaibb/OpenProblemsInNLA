# SP-49 — The large-girth limit of optimal signing norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral signing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Long cycles permit accurate tree approximations at a fixed radius, yet a global signing must also suppress exceptional eigenvectors. The limit would quantify the effect of local geometry on spectral discrepancy.

## Problem statement

For fixed $`d\ge3`$, let $`K_d(g)`$ be the supremum over finite connected simple $`d`$-regular graphs of girth at least $`g`$ of $`\min_{\sigma}\|A_\sigma\|_2/\sqrt{d-1}`$, where each edge receives a common sign in the two symmetric positions. Does $`K_d(g)\to2`$?

## Relevance

This measures how closely sparse locally tree-like matrices can be made to follow the infinite-tree spectral bound.

## References and status check

Song (2026), §8, question 1. [*Bilu–Linial signing counterexamples of arbitrary girth in every degree*](https://hexagonmath.org/pdf/2612.01064v1).

Song constructs obstructions for every fixed girth, obtaining $`K_d(g)-2\ge c_d(d-1)^{-2g}`$. This shrinking lower bound leaves the limiting question undecided.

The literature check through 30 December 2026 found no complete resolution of the stated target.
