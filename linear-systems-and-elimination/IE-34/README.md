# IE-34 — The leading constant for complete pivoting

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Elimination  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Closing the gap requires sharp control of many coupled pivots at once. The leading coefficient determines the scale of worst-case growth in an important benchmark for elimination strategies.

## Problem statement

Let $`g_n`$ be the worst largest-pivot to initial-max-entry ratio under exact complete pivoting on real nonsingular matrices of order $`n`$. Find $`\limsup_{n\to\infty}\log_2(g_n)/(\log_2 n)^2`$ and decide whether it is a limit.

## Relevance

The leading coefficient controls how much precision a worst-case guarantee actually costs.

## References and status check

Shah & Urschel (2026), Theorem 1.7 and §7. [arXiv 2608.19189](https://arxiv.org/abs/2608.19189).

**Editorial formulation.** This asks for the leading constant in the remaining gap. The lower coefficient is at least $`1/16`$ in base two. The upper bound $`n^{0.2079\ln n+O(1)}`$ has a larger coefficient. Quasipolynomial order itself is settled. [IE-03](../../linear-systems-and-elimination/IE-03/README.md) restricts the input to Hadamard matrices.

The literature check through 30 December 2026 found no complete resolution of the stated target.
