# AI-15 — Which components predict the error in CG?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Replacing the squared components of a random right-hand side by their mean makes convergence estimates tractable. This approximation can lose the variability that matters when allocating time for repeated solves. Can one predict what randomness survives even for a perfectly regular spectrum?

## Proposed problem

Let $`A_n=\mathop{\mathrm{diag}}\nolimits(1,\ldots,n)`$ and $`b_n=(g_1,\ldots,g_n)^T`$ from one sequence of independent standard normals. Start CG at zero. In $`H=L^2((0,\infty),u e^{-u}du)`$ put $`\ell_j=L_{j-1}^{(1)}/\sqrt j`$ for $`j\ge1`$ using generalized Laguerre polynomials, and $`h_t(u)=\mathbf 1_{u>t^2}/u`$. For each $`t>0`$, the conjecture predicts convergence in probability to a nonconstant limit

```math
\|A_n^{-1}b_n-x_{\lfloor t\sqrt n\rfloor}\|_{A_n}^2\ \longrightarrow\ \inf_{\substack{f\in H\\f=0\ \mathrm{on}\ (t^2,\infty)}}\sum_{j\ge1}g_j^2|\langle h_t-f,\ell_j\rangle_H|^2.
```

## What an answer would change

This predicts which right-hand sides remain costly at the conventional square-root condition-number scale. It turns uncertainty about CG into a weighted approximation problem whose dimension no longer depends on the number of unknowns.

## Evidence and obstacles

With all weights one, Parseval gives $`\int_{t^2}^{\infty}e^{-u}du/u`$. At $`t=1`$ this is 0.2194, versus 0.2171 in the corresponding solve of order 25,600. For 80 Gaussian right-hand sides, the middle half ran from 0.0525 to 0.2336. Retaining only the first 20 random weights in the proposed limit and setting the rest to one gave a correlation of 0.99956 with the squared errors and a mean absolute difference of 0.00433. The finite minimization projects onto vectors $`\sqrt j\,p(j)`$ with $`\deg p< k`$. The associated Hahn polynomials suggest the Laguerre cutoff. Small random weights complicate passing the infimum to the limit.

## A first test

Replace all weights beyond a fixed index by one. In that model the change in the projection is finite rank. The next step is a truncation estimate uniform in the dimension.

## Related work

[Beckermann and Kuijlaars](https://doi.org/10.1137/S0036142999363188) analyze superlinear convergence using spectral distributions. This question retains the individual random weights near the lower endpoint.

<!-- navigation -->
[← AI-14](../AI-14/README.md) · [All AI-generated conjectures](../README.md) · [AI-16 →](../AI-16/README.md)
<!-- /navigation -->
