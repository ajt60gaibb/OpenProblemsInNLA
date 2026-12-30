# RA-56 — Can the connectivity threshold alone control PSD support?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The redundancy certificate identifies one replaceable summand at a time. Converting it into simultaneous control in every direction would yield dimension-independent sparsification results for structured operator families.

## Problem statement

For PSD matrices $`A_1,\ldots,A_m`$, set $`\alpha=(\sqrt{7/3}-1)/2`$ and let $`N`$ be one plus the largest size of a subset $`T`$ in which no $`i\in T`$ satisfies $`\alpha A_i\preceq\sum_{j\in T\setminus\{i\}}A_j`$. Can every subset sum be approximated in Loewner order within $`1\pm0.9`$ using nonnegative weights on at most $`CN`$ of its summands for an absolute $`C`$?

## Relevance

It would replace ambient dimension by a measurable redundancy property of matrix-valued data.

## References and status check

Basu, Kothari, Liu & Meka (2025), Defs. 1.3–1.4 and Question 1.12 in the revised paper. [*Sparsifying Sums of Positive Semidefinite Matrices*](https://arxiv.org/abs/2508.08169).

The known support guarantee has extra factors logarithmic in dimension and family size. Optimal bounds for sums of seminorms control a different objective.

The literature check through 30 December 2026 found no complete resolution of the stated target.
