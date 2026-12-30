# MF-26 — Common poles for the exponential integrator functions

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Shared poles must accommodate several different tails at negative infinity without slowing the exponential approximation. This would allow shifted factorizations to be reused across an integrator stage.

## Problem statement

Fix $`L\ge1`$ and put $`\varphi_j(x)=\sum_{k\ge0}x^k/(k+j)!`$. For real polynomials $`q,p_0,\ldots,p_L`$ of degree at most $`n`$, with $`q`$ nonvanishing on $`(-\infty,0]`$, let $`E_n`$ be the infimum of

```math
\max_{0\le j\le L}\|\varphi_j-p_j/q\|_{\infty,(-\infty,0]}.
```

Is $`\lim E_n^{1/n}=1/H\approx0.1076539192`$, where $`H`$ is the Halphen constant for the exponential?

## Relevance

For a negative semidefinite Hermitian matrix, the same shifted factorizations could then serve all functions in an exponential integrator without a loss in asymptotic convergence.

**Possible first step.** Start with the exponential and the first integrator function. The numerator correction at zero preserves the poles, leaving a weighted error estimate.

## References and status check

Schmelzer (2026), §5, first question after Theorem 4.4. [arXiv 2609.14489](https://arxiv.org/abs/2609.14489).

Theorem 4.4 proves the rate separately for every fixed function. The paper proposes correcting the numerator of the exponential approximant while leaving its poles unchanged.

The literature check through 30 December 2026 found no complete resolution of the stated target.
