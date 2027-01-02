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

## Research note — 1 January 2027

The proposed proof controls every particle number through three matrix inequalities involving the ordinary Laplacian, weighted stars and effective resistances. An identity for swaps of three tensor factors and estimates for the heat semigroup relate these inequalities to exchange energies. Applying Cohen, Nelson and Woodruff’s sparsification theorem to a single augmented matrix would then give one reweighted graph with $`O(n/\varepsilon^2)`$ edges for all levels.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
