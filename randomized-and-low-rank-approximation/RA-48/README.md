# RA-48 — Huber loss with square-root rank distortion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Column selection  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A coefficient choice that controls small squared errors can amplify large absolute errors. Simultaneously controlling both regimes would improve column-based approximations for data with outliers.

## Problem statement

Given $`A\in\mathbb R^{n\times d}`$ and $`1\le k\le\min(n,d)`$, can one select $`O(k\log\log(3k)\log(2d))`$ columns whose linear combinations approximate $`A`$ within $`O(\sqrt{k})`$ of the optimal rank-$`k`$ total entrywise Huber loss, with $`H(t)=t^2/2`$ for $`|t|\le1`$ and $`H(t)=|t|-1/2`$ otherwise?

## Relevance

The loss is quadratic near zero and robust to large corruptions.

## References and status check

Woodruff & Yasuda (2023), Thm. 1.6 and p. 15. [*New Subset Selection Algorithms for Low Rank Approximation: Offline and Online*](https://arxiv.org/abs/2304.09217).

**Editorial formulation.** The original distortion is $`O(k)`$. The improvement in [arXiv 2310.00175](https://arxiv.org/abs/2310.00175), Thm. A.2, reduces the column count to $`O(k\log d)`$. The target concerns distortion.

The literature check through 30 December 2026 found no complete resolution of the stated target.
