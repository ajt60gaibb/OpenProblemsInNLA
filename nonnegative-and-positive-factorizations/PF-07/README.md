# PF-07 — Real feasibility complexity of cp-rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Positive factorizations  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A reduction must encode arbitrary real feasibility using only inner products of nonnegative vectors. Success would classify the computational difficulty of exact nonnegative Gram factorization.

## Problem statement

Given rational symmetric $`A`$ and a variable positive integer $`r`$, is deciding $`A=BB^T`$ for $`B\in\mathbb R_+^{n\times r}`$ complete for $`\exists\mathbb R`$ under polynomial-time many-one reductions?

## Relevance

This measures the difficulty of finding a short nonnegative Gram representation when the matrix is fully observed.

## References and status check

Majumdar (2026), §6.1, sharpened decision target. [arXiv 2603.19976](https://arxiv.org/abs/2603.19976).

**Editorial formulation.** Affine side constraints allow a hardness reduction even at rank two. They cannot simply be imposed in the fully specified problem. Membership follows by capping the column count at $`n(n+1)/2`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
