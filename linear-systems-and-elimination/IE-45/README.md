# IE-45 — Accelerated projected updates for weighted least squares

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sketch and project  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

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

## Solution claim — 2026-12-31

[Issue #524](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/524)
by `magna2645` reports this AI-assisted counterexample to
[Conjecture 6.2, (24)](https://arxiv.org/pdf/2508.21022v3#page=9).

Take $`J=H=I_3`$, $`b=0`$, $`\theta_0=e_1`$, $`k=1`$ and $`\lambda=3`$.
Each singleton has weight four. For $`S=\{i\}`$, put $`E_i=e_i e_i^\top`$.
Then $`T_S=e_i/4`$, $`P_S=E_i/4`$ and $`P=W=I_3/12`$. The matrices
averaged in $`\beta`$ and $`\gamma`$ both equal $`3E_i/4`$ and have mean
$`I_3/4`$. Thus $`(\alpha,\beta,\gamma)=(1/12,3,1/4)`$ and the proposed
factor is $`1-(1/6)/(1/4)=1/3`$.

With probability $`(2/3)^t`$ the first coordinate is never sampled in $`t`$
draws. Its velocity then stays zero and its value stays one for all
$`\mu,\eta`$. Since $`\theta_*=0`$, we would need
$`(2/3)^t\le\mathbb E\|\theta_t\|_2^2\le C(1/3)^t`$, forcing $`C\ge2^t`$.
In fact $`\mu=0`$ and $`\eta=4`$ attain the lower bound by zeroing each
sampled coordinate.
