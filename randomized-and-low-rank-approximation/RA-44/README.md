# RA-44 — Sparse one-sided embeddings between different norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Subspace embeddings  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Sparsifying heavy-tailed projections risks losing the uniform lower bound even when the chosen residual is well controlled. The two unequal quantifiers arise naturally in distributed regression.

## Problem statement

Fix $`1< q< p<2`$. Does an oblivious matrix $`T`$ with $`\widetilde O(d\,\mathop{\mathrm{poly}}\nolimits(1/\varepsilon))`$ rows and $`\widetilde O(\mathop{\mathrm{poly}}\nolimits(1/\varepsilon))`$ nonzeros per column exist such that for each $`d`$-space $`U\subseteq\mathbb R^n`$ and fixed $`u\in U`$, with probability $`0.9`$, $`\|Tv\|_q\ge(1-\varepsilon)\|v\|_p`$ for all $`v\in U`$ and $`\|Tu\|_q\le(1+\varepsilon)\|u\|_p`$?

## Relevance

Such a transform could remove a dimension factor from the cost of distributed regression.

## References and status check

Li, Lin & Woodruff (2023), p. 3 and Lemma 5.1. [arXiv 2307.05117](https://arxiv.org/abs/2307.05117).

**Editorial formulation.** Dense stable random variables suffice. The column budget formalizes the authors’ sparse embedding question. The dilation guarantee is only for one preassigned vector.

The literature check through 30 December 2026 found no complete resolution of the stated target.
