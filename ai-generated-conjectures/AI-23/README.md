# AI-23 — Should Kaczmarz repeat the first sweep?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Reading the same row order twice is inexpensive for out-of-core data. Reshuffling breaks sequential access, and computing a tailored order can cost a third pass. On isotropic systems, can any second sweep repay that cost if the order must work well for typical starting errors?

## Proposed problem

Fix $`a>0`$, $`m=\lfloor an\rfloor`$, and independent uniform unit row normals $`u_1,\ldots,u_m`$ in $`\mathbb R^n`$. Write $`P_i=I-u_i u_i^T`$ and $`T_\pi=P_{\pi(m)}\cdots P_{\pi(1)}`$. After the identity sweep, define $`L_\pi=n^{-1}\|T_\pi T_{\rm id}\|_F^2`$. The conjecture is that in probability

```math
\min_\pi L_\pi\ \longrightarrow\ e^{-2a}+(a+a^2)e^{-3a},\qquad L_{\rm id}-\min_\pi L_\pi\ \longrightarrow\ 0.
```

## What an answer would change

For a consistent system, $`L_\pi`$ is the mean squared error after two sweeps from an independent uniform unit initial error. Even a permutation chosen after seeing every row would have asymptotically no advantage over replaying the first order. Choosing the order after observing the initial error is a different problem.

## Evidence and obstacles

At $`m=n=900`$ the prediction is 0.23491. Across 15 draws the mean was 0.23483 for replay and 0.27060 for reversal. The replay formula follows formally from a [closed system of four trace moments](replay.md). For the minimum, consider concentration on a product of spheres. Changing one row by distance $`h`$ changes $`L_\pi`$ by at most $`8h/n`$ by trace duality. The resulting concentration exponent for fixed deviations is of order $`n^2`$, enough to cover all $`m!`$ permutations. Comparing their expectations is the harder step.

## A first test

Compare replay with a cyclic shift by a fixed fraction of the rows. This family has the same local order within two long blocks, with their roles interchanged.

## Related work

[Recht and Ré](https://proceedings.mlr.press/v23/recht12.html) compare products arising from sampling with and without replacement. Here every row appears exactly twice and only the relative order changes.

<!-- navigation -->
[← AI-22](../AI-22/README.md) · [All AI-generated conjectures](../README.md) · [AI-24 →](../AI-24/README.md)
<!-- /navigation -->
