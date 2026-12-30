# AI-24 — Does one poorly observed row control matrix completion?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Two sampling patterns may both determine a low-rank matrix uniquely and still amplify small measurement errors very differently. A single underobserved row gives an obvious instability. It is harder to tell whether coordinated changes across many rows and columns can hide even more of a perturbation.

## Proposed problem

Fix an integer $`r\ge1`$ and $`c>1`$. Draw independent real Haar $`n\times r`$ frames $`U,V`$. Independently retain each entry with probability $`p=c\log(n)/n`$ for sufficiently large $`n`$, setting other entries to zero with the mask $`P_\Omega`$. Let $`T=\{UX^T+YV^T:X,Y\in\mathbb R^{n\times r}\}`$. The conjecture is that

```math
\min_{0\ne Z\in T}\frac{\|P_\Omega Z\|_F^2}{p\|Z\|_F^2}\ \xrightarrow{\mathbb P}\ x_c,\qquad 1-\tfrac32 x_c^{1/3}+\tfrac12 x_c=1/c,\quad 0< x_c<1.
```

## What an answer would change

The reciprocal square root of the minimum measures local noise amplification after normalizing the observations. The formula would give a sampling budget for a target local noise amplification. Surprisingly, it predicts the same leading constant for every fixed rank. It concerns local sensitivity and leaves global identifiability separate.

## Evidence and obstacles

Test one row of $`Z`$ along a single column of $`V`$. Approximating its scaled observed energy by a sum of squared standard normals with a Poisson number of terms of mean $`np`$ gives the lower-tail rate $`1-3x^{1/3}/2+x/2`$. Balancing this against $`n`$ possible rows gives the equation. At rank one, $`c=5`$ and $`n=16384`$, ten trials gave a median minimum of 0.233 and a median row-or-column bound of 0.244. The predicted limit is 0.225.

## A first test

At rank one, prove that the least gain differs by $`o(1)`$ from the smaller of the best single-row and single-column tests. A delocalized minimizing perturbation would be an important warning.

## Related work

[Chen, Bhojanapalli, Sanghavi and Ward](https://www.jmlr.org/papers/v16/chen15b.html) give recovery guarantees with leverage-based sampling. The proposal predicts local conditioning under uniform sampling with random singular spaces.

<!-- navigation -->
[← AI-23](../AI-23/README.md) · [All AI-generated conjectures](../README.md) · [AI-25 →](../AI-25/README.md)
<!-- /navigation -->
