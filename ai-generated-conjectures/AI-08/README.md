# AI-08 — How much does a second pivot candidate buy?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Finding a column maximum can force a parallel LU solver to wait for a global reduction at every pivot. Comparing just two randomly chosen rows costs far less communication for the search. Does a second candidate already change the exponent of element growth?

## Proposed problem

Take an $`n\times n`$ matrix of independent real standard normals. At each elimination step, sample $`\min(d,m)`$ of the $`m`$ active rows uniformly without replacement, independently of earlier random choices given the active rows. Pivot on the largest absolute entry of the current column among those rows. Let $`\rho_{n,d}`$ be the largest absolute entry in any active matrix, including the input, divided by the largest absolute input entry. For every fixed integer $`d\ge2`$, the conjecture is

```math
\frac{\log\rho_{n,d}}{\log n}\ \xrightarrow{\mathbb P}\ \frac12+\frac1d.
```

## What an answer would change

In particular, two choices would give growth $`n^{1+o(1)}`$ in probability. The prediction separates the price of a restricted search from the cost of a row exchange. It addresses element growth alone. Unsampled rows can still produce large multipliers, so backward error would require a further analysis.

## Evidence and obstacles

For the first step, the chance that every candidate has magnitude below $`\varepsilon`$ scales as $`\varepsilon^d`$. This suggests a factor $`n^{1/d}`$ for the worst small denominator across $`n`$ steps on top of a square-root scale. The later candidates share an elimination history, which makes this heuristic precarious. At order 256 the median growth in 80 trials fell from 6,736 with one candidate to 314 with two, 113 with three and 64 with four. These sizes show the gain more clearly than the exponent.

## A first test

For two candidates, first bound the probability that a pivot is tiny relative to the norm of the active column, conditional on the preceding pivots. A small pivot alone need not produce a large Schur complement.

## Related work

[Urschel](https://arxiv.org/abs/2610.06785) analyzes Gaussian elimination without pivoting and with full-column partial pivoting. A fixed number of random candidates lies between these regimes.

<!-- navigation -->
[← AI-07](../AI-07/README.md) · [All AI-generated conjectures](../README.md) · [AI-09 →](../AI-09/README.md)
<!-- /navigation -->
