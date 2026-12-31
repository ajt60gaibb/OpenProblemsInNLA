# AI-07 — Does shuffling a Jacobi sweep beat resampling?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A Jacobi eigensolver can draw a fresh pair of indices for every rotation, or shuffle all pairs once and work down the list. Shuffling guarantees a visit to every pair and lets the implementation plan its memory accesses. Yet a rotation can refill an entry just after its only scheduled visit. Can that loss of a second chance outweigh the guaranteed coverage?

## Proposed problem

For real symmetric $`A`$ of order $`n\ge2`$ put $`E(A)=\sum_{i< j}a_{ij}^2`$ and $`N=\binom n2`$. Visit the $`N`$ pairs in a uniformly random order. At $`(i,j)`$ use a Jacobi similarity $`A\gets R^T A R`$ that zeros $`a_{ij}`$ with the smallest absolute angle, choosing the identity at zero and $`-\pi/4`$ in an angle tie. Use the usual counterclockwise rotation in coordinates $`(i,j)`$, $`i< j`$. For the output $`B`$, the conjecture is

```math
\mathbb E E(B)\le (1-1/N)^N E(A).
```

## What an answer would change

The right side is exactly the expected energy after $`N`$ independent draws with replacement. Indeed each step removes the squared current pivot. A proof would give a dimension-independent global rate for independently shuffled sweeps, even with multiple eigenvalues. A counterexample would identify a setting where revisiting the same pair is useful before the first pass is complete.

## Evidence and obstacles

For $`n=3`$ write $`x,y`$ for the two surviving entries after step one. If $`x`$ is next, at most half of $`y^2`$ rotates into the previously visited position. The last pivot removes the rest. Averaging the two orders leaves at most $`(x^2+y^2)/4`$, hence at most $`E(A)/6`$ in expectation. In 128 shuffles per input on 30 fixed matrices of orders 4 through 64, the largest sample mean ratio was 0.3232 rounded up. Nearly equal diagonal entries remain a useful test because tiny pivots can then give large angles.

## A first test

For order four, average over all 720 schedules. Vary a repeated diagonal value through a small perturbation and check both one-sided limits of the rotation angles.

## Related work

[Demmel, Luo, Schneider and Wang](https://doi.org/10.1093/imanum/drag104) prove almost sure convergence with or without replacement (Proposition 1). The question compares the expected energy after a single sweep.

<!-- navigation -->
[← AI-06](../AI-06/README.md) · [All AI-generated conjectures](../README.md) · [AI-08 →](../AI-08/README.md)
<!-- /navigation -->
