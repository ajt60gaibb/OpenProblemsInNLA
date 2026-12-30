# TR-34 — Exact threshold for finding rank-one matrices in a subspace

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured recovery  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Minors that share matrix entries obey strong dependencies. Showing that only the planted directions matter would give a sharp success criterion for an important tensor recovery step.

## Problem statement

Take $`R`$ generic real $`m\times n`$ matrices $`V_i`$, with the first $`s`$ constrained to have rank one and $`0\le s\le R`$. If $`\binom m2\binom n2\ge\binom{R+1}2-s`$, do the $`2\times2`$ minors of $`\sum_i z_iV_i`$ span all quadratics in $`z`$ with zero coefficients on $`z_1^2,\ldots,z_s^2`$?

## Relevance

This asks whether the linear system for identifying planted rank-one directions succeeds whenever its row count permits. It determines a bottleneck in algorithms for fourth-order tensors.

**Possible first step.** Test the predicted threshold by computing the coefficient matrix of the minors over a finite field. One full-rank example certifies the corresponding generic rank in characteristic zero.

## References and status check

Dastidar, Weicht and Wein (2025), Conjecture 6.1 and equation (5). [*Improving the Threshold for Finding Rank-1 Matrices in a Subspace*](https://arxiv.org/abs/2504.17947).

The reverse strict inequality forces failure. Their exact checks cover 3,703 parameter cases. The asymptotic proven range reaches about $`mn/2`$, short of the predicted $`mn/\sqrt2`$ when both dimensions grow.

The literature check through 30 December 2026 found no complete resolution of the stated target.
