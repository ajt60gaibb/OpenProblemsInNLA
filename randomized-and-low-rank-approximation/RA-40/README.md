# RA-40 — Joint dependence on imbalance and accuracy for logistic loss

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Regression coresets  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The rare rows that control nearly separable directions may also need fine numerical resolution. A joint bound would clarify which features of the design drive the storage cost of logistic regression.

## Problem statement

For a signed design $`X\in\mathbb R^{n\times d}`$ with $`O(\log n)`$-bit entries and $`\sup_{Xb\ne0}\|(Xb)_+\|_1/\|(Xb)_-\|_1\le\mu`$, determine up to logarithms the worst-case bits to approximate $`\sum_i\log(1+\exp(x_i^\top b))`$ within $`1\pm\varepsilon`$ simultaneously for every $`b`$, with probability $`2/3`$, as a function of $`n,d,\mu,\varepsilon`$.

## Relevance

The issue is how much storing whole design rows costs compared with arbitrary compression.

## References and status check

Dexter, Drineas & Khanna (2024), §5. [arXiv 2412.02639](https://arxiv.org/abs/2412.02639).

**Editorial formulation.** Lower bounds of order $`d/\varepsilon^2`$ at bounded imbalance and $`d\mu`$ at fixed accuracy leave the joint dependence and the cost per row unresolved, subject to input-size saturation.

The literature check through 30 December 2026 found no complete resolution of the stated target.
