# PF-16 — Removing the logarithmic gap for spanning trees

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Nonnegative rank  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** To detect the missing logarithms, a lower bound must use more information than the zero pattern. This benchmark measures the cost of exact linear optimization over a classical network polytope.

## Problem statement

Is the minimum inner dimension of a real nonnegative factorization of the slack matrix of the spanning-tree polytope of $`K_n`$ of order $`n^3`$? The vertices are incidence vectors of spanning trees and rows are facet inequalities.

## Relevance

This asks whether a cubic-size linear formulation can be asymptotically compressed without requiring symmetry.

## References and status check

Pelleriti and Pokutta (2026), v2, Theorem 1.1, remaining factor. [arXiv 2612.14834v2](https://arxiv.org/abs/2612.14834v2).

The revised preprint reports $`\Omega(n^3/\log^7 n)`$ against $`O(n^3)`$. The support-based rectangle bound grows only as $`n^2\log n`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
