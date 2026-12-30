# RA-58 — The leading constant for sparsifying arbitrary graph Laplacians

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The leading constant must hold uniformly over irregular graphs and highly uneven weights. An improvement in this universal bound would sharpen the tradeoff between storage and accuracy in spectral preconditioning.

## Problem statement

Does every nonnegatively weighted undirected $`n`$-vertex graph have a reweighted subgraph with at most $`(2+o(1))n/\varepsilon^2`$ edges approximating its Laplacian within $`1\pm\varepsilon`$ for all real quadratic forms, uniformly in $`n`$ as $`\varepsilon\downarrow0`$?

## Relevance

This would halve the classical leading edge budget for preconditioning arbitrary networks.

## References and status check

Chen, Shi & Trevisan (2021 version), §1.4. [*Cut Sparsification of the Clique Beyond the Ramanujan Bound: A Separation of Cut Versus Spectral Sparsification*](https://arxiv.org/abs/2008.05648).

**Editorial formulation.** The BSS guarantee has leading constant four. The source asks if the clique is extremal. The companion conjecture is a lower bound on one family, whereas this one asks for a universal construction or existence theorem.

The literature check through 30 December 2026 found no complete resolution of the stated target.
