# AI-11 — Can rounding preserve both mass and the operator norm?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A doubly stochastic matrix transports mass while keeping the uniform state fixed. Independent rounding can spoil both properties. Normalizing the rows afterward can move the stationary distribution. Can we replace a dense transport step by a small number of equally weighted permutations, keep the conservation laws exact and still approximate its action on every vector?

## Proposed problem

Let $`P`$ be any nonnegative $`n\times n`$ matrix whose row and column sums are one. For every integer $`d\ge1`$, the conjecture is that a random integer matrix $`B`$ exists with all row and column sums exactly $`d`$, each $`B_{ij}`$ either $`\lfloor dP_{ij}\rfloor`$ or $`\lceil dP_{ij}\rceil`$, and

```math
\mathbb E B=dP,\qquad\|B/d-P\|_2\le C/\sqrt d\quad\text{almost surely}
```

for a universal constant $`C`$.

## What an answer would change

Every outcome would store at most $`d`$ entries per row and decompose into $`d`$ permutations after clearing the denominator. A single draw would approximate every input, and repeated independent draws would remain unbiased. The rate is necessary. For the uniform matrix with $`d< n`$, the squared Frobenius error is $`n/d-1`$ and the constant vector is in the kernel of the error.

## Evidence and obstacles

One route starts with dyadic entries of $`dP`$. At the finest denominator $`q`$, odd numerators form a bipartite graph of even degrees at most $`dq`$. Seek an edge signing with zero sum at every vertex and signed adjacency norm $`O(\sqrt{dq})`$. Adding that signing or its negative equiprobably halves the denominator without introducing bias. The resulting errors sum geometrically. Enforcing exact balance while controlling the spectrum is the sticking point.

## A first test

Set $`dP_{ij}\in\{0,1/2\}`$. This gives a regular bipartite graph of degree $`2d`$. Can one split its edges into two degree-$`d`$ graphs with signed adjacency norm $`O(\sqrt d)`$?

## Related work

[Jadbabaie, Saberi and Sra](https://arxiv.org/abs/2609.23855) control spectral discrepancy and signed degrees. The proposed rounding requires exact degrees, unbiased entries and a bound for every outcome.

<!-- navigation -->
[← AI-10](../AI-10/README.md) · [All AI-generated conjectures](../README.md) · [AI-12 →](../AI-12/README.md)
<!-- /navigation -->
