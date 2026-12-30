# AI-26 — What is the price of keeping diffusion positive?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

When concentrations are propagated by a diffusion matrix, a small norm error can conceal negative entries in the answer. A code with a single sparse factorization would like to reuse that factorization for every solve and guarantee positivity for every step size. What accuracy can it attain?

## Proposed problem

For $`m\ge1`$ take all probability densities $`p(t)=e^{-\alpha t}q(t)`$ on $`[0,\infty)`$ with $`\alpha>0`$, $`q`$ a real polynomial of degree at most $`m-1`$ that is nonnegative on that half-line, and $`\int t p(t)\,dt=1`$. Set $`r(x)=\int_0^\infty e^{-xt}p(t)\,dt`$ and $`E_m=\inf_p\sup_{x\ge0}|r(x)-e^{-x}|`$. The predicted limit is

```math
\lim_{m\to\infty}m^2 E_m=2\pi^2 e^{-2}.
```

## What an answer would change

The function $`r`$ uses at most $`m`$ solves with the same shifted matrix, by expanding in powers of $`(x+\alpha)^{-1}`$. The integral guarantees entrywise positivity preservation whenever the exact semigroup is nonnegative. The mean constraint gives first-order consistency. For a symmetric positive semidefinite generator the scalar error controls the operator norm. A sharp bound would tell us how many repeated solves positivity costs, apart from roundoff.

## Evidence and obstacles

Taking a gamma density gives $`(1+x/m)^{-m}`$ and only $`O(1/m)`$ error. For odd $`m`$, square a degree-$`(m-1)/2`$ Laguerre expansion chosen to concentrate near $`m`$, then rescale to mean one. At $`m=321`$ the scaled maximum on a test grid was 2.620, versus a predicted limit of 2.671. The proposed constant combines a conjectured localization scale $`\pi^2/m^2`$ for the variance with $`\max_{x\ge0}x^2e^{-x}/2`$. Rare tails make a matching lower bound delicate.

## A first test

First seek two-sided constant multiples of $`m^{-2}`$. A lower bound must control mass near the target time even for densities with a small but very distant tail.

## Related work

[Ait-Haddou](https://arxiv.org/abs/2611.06941) studies the radius of absolute monotonicity for repeated-pole formulas of prescribed order. Here positivity holds on the entire half-line, and the objective is uniform approximation.

<!-- navigation -->
[← AI-25](../AI-25/README.md) · [All AI-generated conjectures](../README.md) · [AI-27 →](../AI-27/README.md)
<!-- /navigation -->
