# TR-32 — Does a symmetric tensor admit a best symmetric Tucker fit?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tucker approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Averaging optimal projectors over mode permutations can destroy idempotence. A resolution would tell tensor compression methods when they can safely tie all factor spaces together.

## Problem statement

For $`d\ge3`$ and $`1< r< n`$, let $`A\in\mathop{\mathrm{Sym}}\nolimits^d(\mathbb R^n)`$. Can a maximizer of $`\|(P_1\otimes\cdots\otimes P_d)A\|_F`$ over rank-$`r`$ orthogonal projectors always be chosen with $`P_1=\cdots=P_d`$?

## Relevance

This decides whether using a single Grassmann variable can lose accuracy even if the symmetric optimization is solved globally.

## References and status check

Begović Kovač and Kressner (2017), Remark 3.1. [*Structure-preserving low multilinear rank approximation of antisymmetric tensors*](https://arxiv.org/abs/1603.05010).

**Editorial formulation.** Rank one follows from Banach’s theorem. The counterexamples of Mickelin and Karaman concern orthogonal sums of rank-one terms, a stricter model than a Tucker core with arbitrary entries. [arXiv 1906.06407](https://arxiv.org/abs/1906.06407)

The literature check through 30 December 2026 found no complete resolution of the stated target.
