# RA-53 — One set of edges for all token-graph Laplacians

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The same weights must work on spaces of subsets whose dimensions can be exponential in the number of vertices. This links graph sparsification to compression of quantum many-body operators.

## Problem statement

For each fixed $`0<\varepsilon<1`$, does every nonnegatively weighted $`n`$-vertex graph admit a reweighted subgraph with $`O_\varepsilon(n)`$ edges whose induced Laplacians on $`k`$-subsets approximate all the originals in Loewner order within $`1\pm\varepsilon`$, simultaneously for every $`k`$? A move swaps an occupied and an unoccupied vertex along an edge of the given weight.

## Relevance

The same sparse operator would approximate every invariant block of the Quantum Cut Hamiltonian.

## References and status check

Basu et al. (2026), Thm. 1.2 and conclusion. [*Quantum Cut Sparsifiers*](https://arxiv.org/abs/2606.09728).

The construction uses $`\widetilde O(n/\varepsilon^2)`$ terms. The explicit question asks for linear support for fixed accuracy across all levels at once.

The literature check through 30 December 2026 found no complete resolution of the stated target.
