# FR-23 — Sharp strip width for strong two-window recovery

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Proper subgroups in composite orders complicate support arguments in both Fourier domains. The exact boundary would determine when one of two individual measurements is always informative enough.

## Problem statement

For composite $`d`$, set

```math
V_g f(a,b)=\sum_{j\in\mathbb Z_d} f_j\bar g_{j-a}\exp(-2\pi i bj/d)
```

for $`f,g\in\mathbb C^d`$. Suppose $`V_g g`$ has support exactly $`\{-m,\ldots,m\}\times\mathbb Z_d`$ with $`0\le m\le\lfloor d/2\rfloor`$. Determine the sharp threshold in $`m`$ guaranteeing, for every such $`g`$ and every signal $`f`$, that at least one of $`|V_g f|`$ and $`|V_{\hat g} f|`$ by itself determines $`f`$ up to global phase. Here $`\hat g`$ is the discrete Fourier transform.

## Relevance

This quantifies the freedom to choose time- or frequency-domain reconstruction without pooling measurements.

## References and status check

Bartusel (2026), Remarks 2.7 and Cor. 2.8, composite-order remainder. [arXiv 2605.31507](https://arxiv.org/abs/2605.31507).

The author gives $`m>(d-1)/3`$ as sufficient generally and the sharp $`m>(d-1)/4`$ criterion at prime orders.

The literature check through 30 December 2026 found no complete resolution of the stated target.
