# RA-54 — Strong singular-value sparsification with optimal support

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Each residual must respect two potentially singular quadratic forms as well as exact degree constraints. Optimal support would make it cheaper to approximate directed matrix products and random walks.

## Problem statement

Let $`A`$ be an $`n`$-vertex unweighted digraph adjacency matrix, $`D_r,D_c`$ its row and column degree diagonals, and $`P=D_r-AD_c^\dagger A^\top`$, $`Q=D_c-A^\top D_r^\dagger A`$. Is there a nonnegative reweighting $`B`$ of $`O(n/\varepsilon^2)`$ arcs preserving degrees and satisfying

```math
|x^\top(A-B)y|\le\varepsilon\sqrt{x^\top Px\,y^\top Qy}
```

for all real $`x,y`$ and $`0<\varepsilon<1`$?

## Relevance

This approximation controls products of directed walk operators.

## References and status check

Anand (2026), Prop. 2.3 and conclusion. [arXiv 2611.14342](https://arxiv.org/abs/2611.14342).

**Editorial formulation.** There is a logarithmic gap between support bounds. The linear-size Eulerian result in [arXiv 2612.03239](https://arxiv.org/abs/2612.03239) uses a different approximation criterion. Check possible transfers.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed reduction orients a bipartite lift from row vertices to column vertices, so each circulation update preserves both degree sequences. It requires the one-step result of Peng, Sachdeva, Zhang and Zhao (Proposition 4.3 and Lemma 5.10) to apply to the weighted support at every iteration of this lift. After reducing the support to $`O(n/\varepsilon^2)`$ arcs, minimizing the two lifted energies separately gives the required Schur complements $`P`$ and $`Q`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
