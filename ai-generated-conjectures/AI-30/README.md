# AI-30 — What does a separable heat solver give up?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Solving $`AX+XB=F`$ with positive definite factors can be reduced to approximating $`1/(x+y)`$ on a spectral rectangle. Positive sums of heat operators are attractive because the same construction extends to any number of tensor factors. The best two-factor method has much more freedom. Does that freedom save a fixed number of terms or a growing number?

## Proposed problem

Fix $`K>1`$. On $`[1,K]^2`$ measure a kernel $`g`$ by $`E(g)=\max_{x,y}|1-(x+y)g(x,y)|`$. Let $`Z_m`$ be the infimum over $`\sum_{\nu=1}^m u_\nu(x)v_\nu(y)`$ with arbitrary continuous real factors. Let $`H_m`$ be the infimum over $`\sum_{\nu=1}^m w_\nu e^{-t_\nu(x+y)}`$ with $`w_\nu,t_\nu>0`$. For each fixed $`K`$, the conjecture is

```math
0<\liminf_{m\to\infty}\frac{H_m}{\sqrt m\,Z_m}\le\limsup_{m\to\infty}\frac{H_m}{\sqrt m\,Z_m}<\infty.
```

## What an answer would change

For $`A,B`$ symmetric positive definite with spectra in $`[1,K]`$, replacing the inverse kernel in their eigenbases by $`g`$ gives worst relative Frobenius residual $`E(g)`$ over all such matrices and nonzero loads. Since $`Z_m`$ decays geometrically for fixed $`K`$, a square-root penalty would correspond to a logarithmic number of additional terms. It would quantify the price of a representation that keeps working when a third spatial coordinate is added.

## Evidence and obstacles

A hint comes from first shrinking the interval at fixed $`m`$. Rescale the sum variable to $`1+z`$ with $`|z|\le\delta=(K-1)/(K+1)`$. Gaussian quadrature for the exponential weight leaves a leading moment error $`(m!)^2/(2m)!`$ at degree $`2m`$ in the Taylor expansion. Equioscillating that term and comparing with the small-interval Cauchy error suggests a ratio $`4^m/(2\binom{2m}{m})`$. This grows like $`\sqrt{\pi m}/2`$. Exchanging the two limits is the unproved step.

## A first test

Establish the factor $`\sqrt m`$ for a single fixed interval such as $`[1,2]`$. The power of $`m`$ disappears from arguments that compare only the geometric decay rates.

## Related work

[Moussa](https://arxiv.org/abs/1909.06911) identifies the unrestricted minimax separation error with a Zolotarev problem. The question compares that optimum with positive exponential quadrature at the same rank.

<!-- navigation -->
[← AI-29](../AI-29/README.md) · [All AI-generated conjectures](../README.md) · [AI-31 →](../AI-31/README.md)
<!-- /navigation -->
