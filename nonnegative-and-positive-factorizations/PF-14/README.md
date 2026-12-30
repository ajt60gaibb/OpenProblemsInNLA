# PF-14 — Exact PSD rank of regular polygons

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** An optimal lift can break the rotational symmetry of the input. Exact rank would give a benchmark for the cost of symmetry in structured matrix factorizations.

## Problem statement

For every $`N\ge3`$, is the real PSD rank of a slack matrix of a regular $`N`$-gon exactly $`1+\lceil\log_2 N\rceil`$, allowing arbitrary PSD trace-product factors without equivariance?

## Relevance

This tests the benefit of dropping symmetry constraints. NR-01 instead minimizes the inner dimension of entrywise nonnegative linear factors.

## References and status check

Vandaele, Glineur and Gillis (2017), Conjecture 1. [*On Ranks of Regular Polygons*](https://doi.org/10.1137/16M1105608).

Bhardwaj, §8 P4, notes that bounded vertex-factor rank gives logarithmic order, leaving the exact unrestricted target. [arXiv 2610.04498](https://arxiv.org/abs/2610.04498)

Bhardwaj, Theorem 7.1 and Corollary 7.7, give rank four for the regular octagon, in agreement with the proposed formula.

The literature check through 30 December 2026 found no complete resolution of the stated target.
