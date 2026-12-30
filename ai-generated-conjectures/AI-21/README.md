# AI-21 — How should three least-squares sketches share randomness?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Three workers each solve a regression on half as many rows and return only their coefficient vectors. Each worker should see an unbiased random orientation. Yet their errors could cancel if the three sketches are chosen together. Three half-dimensional row spaces cannot all be mutually orthogonal.

## Proposed problem

Let $`A\in\mathbb R^{2m\times d}`$ have full column rank, $`1\le d\le m-2`$, and $`b`$ be outside its range. Let $`x_*`$ minimize $`\|Ax-b\|_2`$. For three deterministic $`m\times 2m`$ matrices $`S_i`$ with orthonormal rows, draw one Haar orthogonal $`Q`$ of order $`2m`$ and average the three minimizers of $`\|S_iQ(Ax-b)\|_2`$ to obtain $`\bar x`$. The conjecture is that $`\mathbb E_Q\|A(\bar x-x_*)\|_2^2`$ is minimized over such triples by

```math
S_i=[\cos(\theta_i)I_m\ \ \sin(\theta_i)I_m],\qquad \theta_i=i\pi/3,\quad i=0,1,2.
```

## What an answer would change

The proposed design uses the same local solver and the same communication as independent sketches. It gives each worker a fixed linear combination of the same two rotated data blocks. A proof would specify how to coordinate the workers without inspecting the data.

## Evidence and obstacles

Here $`\sum_i S_i^TS_i=3I_{2m}/2`$. Replacing each sketched normal matrix by its expectation would therefore cancel the averaged first-order error exactly. The true inverse depends on the same sketch as the error. In five dimension pairs, the proposed triple had smaller empirical loss than all 44 competitors per pair, using 10,000 common random frames each. Nearby triples can be difficult to distinguish.

## A first test

For one regressor, express a pairwise covariance as a function of the principal angles between two sketch spaces. Determine whether equal angles minimize the total for three workers.

## Related work

[Bartan and Pilanci](https://stanford.edu/~pilanci/papers/Distributed_Sketching_2023.pdf) analyze averaging in distributed sketching. This question optimizes the dependence of three sketches with identical Haar marginals.

<!-- navigation -->
[← AI-20](../AI-20/README.md) · [All AI-generated conjectures](../README.md) · [AI-22 →](../AI-22/README.md)
<!-- /navigation -->
