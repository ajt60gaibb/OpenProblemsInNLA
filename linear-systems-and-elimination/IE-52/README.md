# IE-52 — Does a gap between spectral and numerical radii force faster convergence?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Strict contraction at the asymptotic rate must hold over every residual trajectory, including those that repeatedly approach extremal numerical-range directions. This would clarify the role of nonnormality in Anderson acceleration.

## Problem statement

Let $`W`$ be a real matrix with $`\|W\|_2<1`$ and $`\rho(W)< w(W)=\max_{\|v\|_2=1,\,v\in\mathbb C^n}|v^*Wv|`$. For each fixed $`m\ge1`$, must there exist $`\eta(W,m)< w(W)`$ bounding $`\limsup_k\|r_k\|_2^{1/k}`$ for every initial residual of ordinary Anderson acceleration on $`x=Wx+b`$ with window $`m`$? Here $`r_k=Wx_k+b-x_k`$. Choose an affine combination of the most recent $`\min(m+1,k+1)`$ iterates minimizing the Euclidean norm of the corresponding residual, then apply the fixed-point map to that combination.

## Relevance

This would give a strict convergence guarantee for nonnormal problems even when the numerical range suggests a slower rate.

## References and status check

Lerman & Zhang (2026), Thms. 5.1 and 5.4, Table S3 and conclusion. [*When Windowed Anderson Acceleration Converges Faster*](https://arxiv.org/abs/2610.30073).

The paper establishes the bound with $`w(W)`$ and strict improvement under an additional moment condition. The supplementary periodic-orbit argument leaves general trajectories open.

The literature check through 30 December 2026 found no complete resolution of the stated target.
