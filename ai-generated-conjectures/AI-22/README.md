# AI-22 — How much can three signed entries shrink a vector?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A sketch that touches only three locations per input row can be built in one streaming pass. Even on a matrix of coordinate vectors, full rank leaves a practical question unanswered. How much can an initially orthogonal design deteriorate when the sketched QR factor is used as a preconditioner?

## Proposed problem

For each $`n\ge 2`$, draw $`S\in\mathbb R^{2n\times n}`$ with independent columns. Each column chooses three distinct rows uniformly and places independent uniform signs divided by $`\sqrt{3}`$ there, with zeros elsewhere. The conjecture is that for every fixed $`\epsilon>0`$,

```math
\Pr\!\left((\log n)^{-1-\epsilon}\le \sigma_{\min}(S)^2\le(\log n)^{-1+\epsilon}\right)\longrightarrow1.
```

## What an answer would change

The largest squared singular value is between one third of the maximum row occupancy and that occupancy, by a row test and a matrix norm bound. Standard occupancy estimates would then give a condition number of $`(\log n)^{1+o(1)}`$ with high probability. This would quantify the price of fixed sparsity on a maximally coherent subspace even with twofold oversampling.

## Evidence and obstacles

Suppose one column meets $`D`$ other columns at each of its three rows, all $`3D`$ neighbors distinct and their remaining slots disjoint from each other and the central rows. Use coefficients of modulus $`1/D`$ to cancel the center. The Rayleigh quotient of $`S^TS`$ is $`2/(D+3)`$. Such neighborhoods suggest a logarithmic loss. The challenge is to exclude more effective multilevel cancellations. Across 20 trials per size the median squared minimum fell from 0.0557 at $`n=128`$ to 0.0361 at $`n=32768`$. This short range cannot identify the asymptotic exponent.

## A first test

Count disjoint neighborhoods with $`D`$ of order $`\log n/\log\log n`$. This tests the upper estimate on the smallest singular value before tackling the lower estimate.

## Related work

[Cartis, Fiala and Shao](https://arxiv.org/abs/2105.11815) study hashing embeddings for least squares under coherence conditions. Here the input is the coordinate subspace and the column sparsity stays fixed.

<!-- navigation -->
[← AI-21](../AI-21/README.md) · [All AI-generated conjectures](../README.md) · [AI-23 →](../AI-23/README.md)
<!-- /navigation -->
