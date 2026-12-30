# PF-15 — Worst-case extension complexity of an arbitrary polygon

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Nonnegative rank  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A worst-case construction must handle very uneven edge geometry while keeping the number of nonnegative factors small. The result would quantify compression for a basic family of rank-three matrices.

## Problem statement

Determine the growth of the maximum real nonnegative rank among facet–vertex slack matrices of all convex $`n`$-gons. In particular, is it $`O(\sqrt n)`$?

## Relevance

This is a worst-case compression problem for a geometric class of ordinary rank-three matrices whose regular examples are unusually easy.

## References and status check

Shitov (2026), introduction and main bound, residual growth question. [DOI 10.1112/plms.70137](https://doi.org/10.1112/plms.70137).

The paper gives an upper bound $`147n^{2/3}`$. Generic polygons give lower bounds of order $`\sqrt n`$. No match was identified in the follow-up search.

The literature check through 30 December 2026 found no complete resolution of the stated target.
