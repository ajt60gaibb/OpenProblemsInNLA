# AI-20 — How much can eigenvectors help pivoted Cholesky?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Many kernel benchmarks prescribe eigenvalue decay and then choose a convenient eigenbasis. A method that samples actual columns sees both. How far could the very same spectrum move us along the error curve just by changing the eigenvectors? Even the direction of the change can be surprising.

## Proposed problem

Starting with $`R=A\succ0`$, draw $`i`$ with probability $`R_{ii}/\mathop{\mathrm{tr}}\nolimits R`$ and subtract $`R_{:,i}R_{i,:}/R_{ii}`$ from $`R`$. Let $`F_k(A)`$ be the expected trace after $`k`$ such pivots. Define $`G_k`$ as the supremum of $`F_k(D)/F_k(UDU^T)`$ over all orders $`n>k`$, positive diagonal $`D`$ and real orthogonal $`U`$. With natural logarithms, the conjecture is

```math
\log k-G_k=\Theta(\log\log k)\qquad(k\to\infty).
```

## What an answer would change

The leading logarithm allows a growing separation between a diagonal test and the best rotation. The proposed deficit asks how much of that separation is accessible at finite budgets. The block construction uses many extra coordinates to make the last pivot in each block more likely. How many of those coordinates are essential?

## Evidence and obstacles

In the [four-dimensional example](example.md), take $`D=\mathop{\mathrm{diag}}\nolimits(10,30,1,1)`$ and mix the first two coordinates at 45 degrees. The new mean trace is larger after two pivots and smaller after three, falling from 1.1670 to 1.1549. The [supporting calculations](rotation.md) give the bounds $`\log k-O(\log\log k)\le G_k\le 1+\sum_{j=1}^k 1/j`$. The upper estimate uses independent exponential clocks. The lower construction spends many coordinates amplifying the effective rates of its surviving blocks. Can a rotation reuse these coordinates more efficiently?

## A first test

At an almost extremal spectrum, bound how many pivot histories can leave an expensive direction unsampled. Alternatively, exhibit gains $`\log k-o(\log\log k)`$ along a subsequence.

## Related work

[Chen, Epperly, Tropp and Webber](https://arxiv.org/abs/2207.06503) bound the error relative to spectral tails. This question measures the gain from changing only the eigenbasis at the same pivot count.

<!-- navigation -->
[← AI-19](../AI-19/README.md) · [All AI-generated conjectures](../README.md) · [AI-21 →](../AI-21/README.md)
<!-- /navigation -->
