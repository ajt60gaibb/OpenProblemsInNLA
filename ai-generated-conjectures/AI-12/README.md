# AI-12 — When does refinement recover one weak singular direction?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A matrix may be very well conditioned in all but one direction. Storing it on a coarse grid perturbs the whole matrix, but the error projected onto its weakest mode can be much smaller. At what point does this distinction let iterative refinement succeed? A model with one weak direction isolates storage error from all later rounding.

## Proposed problem

Fix $`c>0`$. Let $`A=U\mathop{\mathrm{diag}}\nolimits(c/\sqrt n,1,\ldots,1)V^T`$ with independent real Haar orthogonal factors. Put $`q(t)=\mathop{\mathrm{round}}\nolimits(4t)/4`$ using nearest integers, and $`B=q(\sqrt n A)/\sqrt n`$ entrywise. For standard normal $`g`$, put $`a=\mathbb E[gq(g)]`$, $`s^2=\mathbb E[(q(g)-ag)^2]`$ and $`R=s/(2a-1)`$. The conjecture is that the probability of convergence of $`x\gets x+B^{-1}(b-Ax)`$ for all starts and right-hand sides tends to

```math
\Pr\!\left\{c+\sum_{j\ge1}\xi_j z^j\ne0\ \text{for all } |z+R|\le R\right\},
```

where $`z\in\mathbb C`$, $`2R\approx0.144<1`$, and the coefficients are independent real standard normals $`\xi_j`$. A singular $`B`$ counts as failure.

## What an answer would change

This would give a reliability curve at condition numbers proportional to $`\sqrt n`$ and fixed storage precision relative to typical entries. A discrepancy would reveal a limitation of modeling deterministic rounding as independent noise.

## Evidence and obstacles

Convergence requires exactly $`\mathop{\mathrm{Re}}\nolimits\lambda>1/2`$ for all eigenvalues of $`A^{-1}B`$. Replacing $`B`$ by $`aA+sG/\sqrt n`$ with independent Gaussian entries in $`G`$ suggests expanding a scalar Schur complement in $`z=s/(\lambda-a)`$. The forbidden half-plane becomes the displayed disk. At $`c=0.15`$, degree-ten truncation predicted 85.1 percent success. Directly rounding 160 matrices of order 256 gave 85 percent. The hard part is controlling outliers under dependent rounding errors.

## A first test

First justify the disk test for the independent Gaussian surrogate. This would separate the outlier calculation from the much harder issue of dependent quantization errors.

## Related work

[Carson and Higham](https://doi.org/10.1137/17M1122918) give refinement criteria for ill-conditioned systems. Here the target is a limiting success probability for deterministic input quantization.

<!-- navigation -->
[← AI-11](../AI-11/README.md) · [All AI-generated conjectures](../README.md) · [AI-13 →](../AI-13/README.md)
<!-- /navigation -->
