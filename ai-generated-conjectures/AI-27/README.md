# AI-27 — How large is one basis for all diffusion times?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Computing one snapshot of a diffusion process is a different task from saving a basis that can reproduce the solution at any future time. If decay rates span several decades, does every decade need its own basis of comparable size? The answer matters even with unlimited time for offline construction.

## Proposed problem

For $`L>1`$ let $`D(L)`$ be the supremum over all finite real symmetric $`A`$ with spectrum in $`[1,e^L]`$ and all real unit vectors $`b`$ of the smallest dimension of a subspace $`V`$ satisfying $`\sup_{t\ge0}\|(I-P_V)e^{-tA}b\|_2\le1/L`$, with $`P_V`$ the orthogonal projector. The conjecture is

```math
\lim_{L\to\infty}\frac{D(L)}{L\log L}=\frac1{\pi^2}.
```

## What an answer would change

The subspace can use the whole matrix and the initial condition. A lower bound thus applies to any linear reduced basis, including one chosen from exact snapshots. The tolerance is measured relative to the initial Euclidean norm. It shrinks with spectral range so that the late part of the trajectory remains relevant. The leading constant would give a storage target for algorithms based on shifts or snapshots.

## Evidence and obstacles

For eigenvalues uniform on a log scale, logarithmic time turns the snapshots into translates of $`e^{-e^u}`$. The Fourier transform of its derivative has modulus $`|\Gamma(1+i\omega)|`$, with exponential factor $`e^{-\pi|\omega|/2}`$. The candidate cutoff $`\omega\sim(\log L)/\pi`$ gives about $`L\omega/\pi`$ real modes. At $`L=2048`$, the sampled mean-square criterion alone required 1,317 modes, against a leading prediction of 1,582. The difficulty is a uniform bound for arbitrary spectral weights, which may concentrate at any resolution.

## A first test

Set all weights equal on a uniform grid of logarithmic eigenvalues. Compare the rank from the average over sampled times with the dimension required for the worst time.

## Related work

[Massei and Robol](https://arxiv.org/abs/1908.02032) give rational Krylov constructions for Laplace–Stieltjes functions. Here the target is the optimal dimension over all subspaces for a whole trajectory.

<!-- navigation -->
[← AI-26](../AI-26/README.md) · [All AI-generated conjectures](../README.md) · [AI-28 →](../AI-28/README.md)
<!-- /navigation -->
