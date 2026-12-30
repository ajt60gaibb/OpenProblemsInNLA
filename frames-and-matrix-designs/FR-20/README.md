# FR-20 — When can hyperplanes attain the real projection count?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** At the measurement limit even full independence of every basis-sized subset of normals leaves quadratic ambiguities to control. A classification would determine the cost of phaseless sensing with prescribed projection ranks.

## Problem statement

Determine the dimensions $`d\ge2`$ for which $`2d-2`$ unit normals $`u_i\in\mathbb R^d`$ make $`x\mapsto(\|(I-u_iu_i^T)x\|_2^2)_i`$ injective up to sign on all of $`\mathbb R^d`$.

## Relevance

A hyperplane sensor has a prescribed spectrum, unlike the unrestricted quadratic forms of FR-11.

## References and status check

Botelho-Andrade et al. (2017), Problem 2.12 and Thm. 4.1, hyperplane specialization. [*Phase retrieval by hyperplanes*](https://arxiv.org/abs/1703.02678).

**Editorial formulation.** At least $`2d-2`$ hyperplanes are needed, with every $`d`$ normals independent at equality. Generic $`2d-1`$ suffice. The 2026 norm-retrieval results concern weaker identifiability. [arXiv 2601.01111](https://arxiv.org/abs/2601.01111)

The literature check through 30 December 2026 found no complete resolution of the stated target.
