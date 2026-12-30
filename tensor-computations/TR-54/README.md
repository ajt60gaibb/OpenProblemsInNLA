# TR-54 — Exact compatibility of three marginal spectra

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor spectra  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The spectra can be exponentially close to a boundary face in the input bit length. Exact feasibility would give a common computational test for marginal consistency and prescribed mode singular values.

## Problem statement

Given three rational probability lists, decide in polynomial bit time whether some unit complex three-tensor has those eigenvalue lists for the three matrices $`T_{(i)}T_{(i)}^*`$, where $`T_{(i)}`$ denotes mode-$`i`$ unfolding.

## Relevance

This is the spectral feasibility problem for three coupled Gram matrices, with no prescribed starting tensor.

## References and status check

Bürgisser, Christandl, Mulmuley and Walter (2015), §1, KronPolytope. [*Membership in moment polytopes is in NP and coNP*](https://arxiv.org/abs/1511.03675).

**Editorial formulation.** Membership is in NP and coNP. The promise algorithm in [arXiv 1804.04739](https://arxiv.org/abs/1804.04739) allows a tolerance separating feasible from infeasible inputs.

The literature check through 30 December 2026 found no complete resolution of the stated target.
