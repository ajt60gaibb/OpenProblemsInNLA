# AI-28 — How many directions change after one local defect?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Changing a single site in a large matrix costs one rank-one update. The occupied eigenspace in a model of a conductor can respond over the entire sample. A code updating its density matrix needs to know how many vectors it must retain when the gap closes and the temperature drops together.

## Proposed problem

For even $`n`$, let $`H`$ be the path adjacency matrix with unit off-diagonals and $`K=H+v e_1 e_1^T`$ for fixed $`v>0`$. Write $`f_T(x)=(1+e^{x/T})^{-1}`$ for $`T>0`$ and $`f_0(x)=\mathbf1_{x<0}`$. Put $`a=v/\sqrt{1+v^2}`$. For fixed $`0<\eta< a`$ let $`N_\eta`$ count singular values of $`f_T(K)-f_T(H)`$ exceeding $`\eta`$. The following asymptotic estimate is conjectured uniformly for $`0\le T\le 1/2`$,

```math
N_\eta=\frac{2}{\pi^2}\mathop{\mathrm{arcosh}}\nolimits(a/\eta)\log\!\big(\min\{n,1/T\}\big)+O_{v,\eta}(1),
```

taking $`1/0=\infty`$.

## What an answer would change

This predicts when a local update stops becoming more expensive as the system grows. At fixed temperature the effective rank saturates. At zero temperature it should grow logarithmically, with a coefficient that depends on both the defect strength and the requested error. The bounded remainder would locate the transition to within a constant number of vectors.

## Evidence and obstacles

An end-site defect shifts the zero-energy sine-wave phase by magnitude $`\arctan v`$. Its sine gives $`a`$. The continuum scattering formula suggests the coefficient, while finite level spacing and thermal smoothing yield competing cutoffs. At $`v=1`$, $`n=2048`$ and $`\eta=0.1`$, the respective counts were 4, 5 and 3 for $`T=0,1/n,1/\sqrt n`$. A joint estimate must handle both discrete jumps and a smooth thermal transition.

## A first test

Take $`v=1`$ and $`T=0`$. The overlap of the two eigenvector bases admits a Cauchy representation, suggesting an approach through the singular values of a truncated Hilbert matrix.

## Related work

[Pushnitski](https://arxiv.org/abs/1409.1728) gives a spectral density for regularized differences of spectral projections. This asks for finite paths, a joint size and temperature limit, and bounded counting error.

<!-- navigation -->
[← AI-27](../AI-27/README.md) · [All AI-generated conjectures](../README.md) · [AI-29 →](../AI-29/README.md)
<!-- /navigation -->
