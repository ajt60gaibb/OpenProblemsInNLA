# AI-14 — Does a diffusion predict GMRES at the spectral edge?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A preconditioned system may resemble the identity plus a dense random error. As the eigenvalue cloud approaches zero, a fixed number of GMRES steps gives little guidance about the work needed for a small tolerance. Can we predict the whole distribution of the residual at the transition?

## Proposed problem

Fix real $`s`$. Let $`G`$ have independent entries equal to uniform signs or standard real Gaussians, divided by $`\sqrt n`$. Apply unrestarted GMRES from zero to $`[(1+s/\sqrt n)I-G]x=e_1`$. Write $`r_j`$ for the minimal residual at step $`j`$, including breakdown. For $`t>0`$, the conjecture is

```math
\sqrt n\,\|r_{\lfloor t\sqrt n\rfloor}\|_2^2\ \xrightarrow{d}\ S(t)^{-1},\qquad dQ=(s+t/2)Q\,dt+\sqrt S\,dW,\quad dS=Q^2dt,
```

where $`W`$ is standard Brownian motion and $`(Q(0),S(0))=(1,0)`$.

## What an answer would change

For a tolerance proportional to $`n^{-1/4}`$ this predicts the probability of finishing within a given matrix-vector budget. A disparity between signs and Gaussians would identify a limit to using rotationally invariant test problems to benchmark nonnormal solvers.

## Evidence and obstacles

For Gaussian input, put $`q_0=1`$ and $`S_j=\sum_{i=0}^j q_i^2`$. Arnoldi gives $`\|r_j\|_2^2=1/S_j`$ with $`q_j=((1+s/\sqrt n)q_{j-1}+\sqrt{S_{j-1}/n}\,Z_j)/(\chi_{n-j}/\sqrt n)`$, using fresh independent standard normals and chi variables. This suggests the diffusion. Signs lack that independence. At $`s=0,t=1`$, the scaled median was 0.838 in 300 sign trials of order 1,600 versus 0.848 in 30,000 diffusion simulations.

## A first test

Derive the functional limit up to a fixed positive time for Gaussian matrices. Next test whether the conditional drift and quadratic variation survive for signs.

## Related work

[Chen, Greenbaum and Trogdon](https://arxiv.org/abs/2303.02042) give fixed-step results for shifted complex Ginibre matrices. Here both the shift and the iteration count vary with dimension.

<!-- navigation -->
[← AI-13](../AI-13/README.md) · [All AI-generated conjectures](../README.md) · [AI-15 →](../AI-15/README.md)
<!-- /navigation -->
