# IE-38 — Can long weights be amortized in weighted regression?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A single long weight can enter every normal-equation coefficient. An exact algorithm that avoids this replication would improve the arithmetic of weighted regression and repeated reweighting.

## Problem statement

For full-column-rank integer $`A`$ with $`n`$ columns and $`O(n)`$ rows, positive diagonal integer $`W`$, and integer $`g`$, solve $`A^TWAx=g`$ exactly in $`\widetilde O(n^\omega(b_A+b_W/n+b_g/n))`$ bit operations, or rule out this bound. Here $`b`$ denotes the maximum bit length per entry of the indicated input.

## Relevance

A positive answer would let interior-point solvers reuse a short input matrix even when the weights have grown very long.

## References and status check

Ghadiri, Peng & Vempala (2023), §6, weighted regression question. [*The Bit Complexity of Efficient Continuous Optimization*](https://arxiv.org/abs/2304.02124).

**Editorial formulation.** The shifted-number approach already amortizes the cost of the right-hand side. Forming the weighted matrix explicitly spreads the weight precision across the system. The question is stated here for comparable dimensions.

The literature check through 30 December 2026 found no complete resolution of the stated target.
