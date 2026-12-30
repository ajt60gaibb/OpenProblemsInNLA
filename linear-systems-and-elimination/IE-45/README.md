# IE-45 — Accelerated projected updates for weighted least squares

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sketch and project  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The momentum history and the weighted residual interact through random block projections. A rate in terms of their moments would help predict when acceleration benefits weighted regression.

## Problem statement

Minimize $`\tfrac12(J\theta-b)^\top H(J\theta-b)`$ with $`H\succ0`$, $`b\in\mathop{\mathrm{range}}\nolimits(J)`$, $`\theta_0\in\mathop{\mathrm{range}}\nolimits(J^\top)`$ and $`\theta_*=J^\dagger b`$. Sample independent $`k`$-subsets $`S`$ with probabilities proportional to $`\det(J_SJ_S^\top+\lambda I)`$ for $`\lambda>0`$. Put $`g=H(J\theta-b)`$ and $`T_S=J_S^\top(J_SJ_S^\top+\lambda I)^{-1}`$. Starting with $`v=0`$, can $`\mu,\eta`$ be chosen so that $`v\gets\mu v+T_S(g_S-\mu J_Sv)`$, $`\theta\gets\theta-\eta v`$ give

```math
\mathbb E\|\theta_t-\theta_*\|_2^2\le C(1-\sqrt{\alpha/\beta}/(\gamma\kappa_2(H)))^t\|\theta_0-\theta_*\|_2^2
```

with $`C`$ independent of $`t`$ and the following projection moments? Write $`I_S`$ for row selection, $`P_S=T_SJ_S`$, $`P=\mathbb E P_S`$, $`D=((J^\top J)^\dagger)^{1/2}`$ and $`W=DPD`$. For nonzero real $`J`$ and $`1\le k\le\mathrm{rows}(J)`$ use $`\alpha=\lambda_{\min}^+(P)`$, the smallest positive eigenvalue, $`\beta=\|R\mathbb E[P_S^\top P^\dagger P_S]R\|_2`$ with $`R=(P^\dagger)^{1/2}`$, and

```math
\gamma=\|\mathbb E[I_S^\top T_S^\top W^\dagger T_S I_S]\|_2.
```

## Relevance

This tests whether acceleration survives interaction between a sampling scheme and nontrivial residual weights.

## References and status check

Goldshlager, Hu & Lin (2026 revision), Conj. 6.2. [*A Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms*](https://arxiv.org/abs/2508.21022).

Theorem 5.1 bounds the iteration without momentum. Theorem 6.1 connects the unweighted problem to accelerated sketch and project. The conjecture treats the general quadratic and also permits zero regularization when sampling is defined.

The literature check through 30 December 2026 found no complete resolution of the stated target.
