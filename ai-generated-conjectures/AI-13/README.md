# AI-13 — How far can Rayleigh quotient iteration miss its target?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A small residual can certify proximity to the spectrum. The nearby eigenvalue may be the wrong one. Suppose a shift already lies one quarter of a grid spacing from the target. How many neighboring eigenvalues should a code check before trusting the result?

## Proposed problem

Take $`A=\mathop{\mathrm{diag}}\nolimits(-n,\ldots,n)`$ and $`g`$ standard real Gaussian. Normalize $`(A-\tfrac14 I)^{-1}g`$, then apply ordinary Rayleigh quotient iteration with exact solves. Write $`J_n`$ for the limiting eigenvalue, stopping at an exact eigenvector and assigning $`+\infty`$ to breakdown or failure to converge. The conjecture is that the limits exist and

```math
\lim_{m\to\infty}\lim_{n\to\infty}-\frac1m\log\Pr(|J_n|\ge m)=\pi.
```

## What an answer would change

This would give the exponential cost of missing an entire window of eigenvalues. A different exponent would indicate that later shifts can produce rare long excursions even after a good first inverse solve. Cubic convergence near the eventual eigenvector says little about this risk.

## Evidence and obstacles

The first Rayleigh quotient exceeds $`m`$ precisely when $`Y=\sum_{j=-n}^n (j-m)g_j^2/(j-1/4)^2`$ is positive, up to a null set. For $`0< a<4`$, taking the same limits, $`m^{-1}\log\mathbb E e^{amY/2}`$ tends to $`-\pi\sqrt{a-a^2/4}`$ by a symmetric Riemann sum. The strongest exponential bound is at $`a=2`$. The puzzle is whether a sequence of smaller shifts can reach the same destination more cheaply.

## A first test

Bound the probability of reaching index $`m`$ when the first quotient is below $`m/2`$. If the decay is slower than $`e^{-\pi m}`$, then the proposed rate cannot hold.

## Related work

[Friess, Gilbert and Scheichl](https://doi.org/10.1137/23M1622155) use projected Rayleigh quotient iteration to target interior eigenpairs. The proposed tail law concerns the unmodified iteration after one fixed shift.

<!-- navigation -->
[← AI-12](../AI-12/README.md) · [All AI-generated conjectures](../README.md) · [AI-14 →](../AI-14/README.md)
<!-- /navigation -->
