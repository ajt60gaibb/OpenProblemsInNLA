# TR-35 — Single-exponential dependence on CP rank

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor algorithms  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Bounding the number of algebraic unknowns still leaves expensive elimination. A decision procedure with only single-exponential rank dependence would change the parameter range of exact tensor algorithms.

## Problem statement

For a dense rational order-$`d`$ tensor with $`N`$ entries, can one decide complex CP rank at most $`k`$ in $`2^{O(k)}\mathop{\mathrm{poly}}\nolimits(N,d)`$ exact arithmetic operations, deterministically?

## Relevance

This would extend the range of ranks for which exact decomposition tests remain practical in principle.

## References and status check

Bhargava and Shringi (2025), §2 after Corollary 2, explicit-input formulation. [DOI 10.4230/LIPIcs.ICALP.2025.28](https://doi.org/10.4230/LIPIcs.ICALP.2025.28).

**Editorial formulation.** The promised decomposition algorithm uses $`2^{k^{O(1)}}`$ dependence. Their question specifically leaves room for a faster decision procedure.

The literature check through 30 December 2026 found no complete resolution of the stated target.
