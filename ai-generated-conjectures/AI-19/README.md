# AI-19 — Which matrix is hardest for Hutch++?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Suppose each multiplication by a positive semidefinite matrix costs a PDE solve. Hutch++ spends some solves learning a subspace, evaluates its trace contribution directly, then samples what remains. Every additional basis vector costs two products that could have paid for two independent probes. How should the budget be split if the spectrum is unknown?

## Proposed problem

Let $`A`$ be real positive semidefinite of order $`n`$ with $`\mathop{\mathrm{tr}}\nolimits A=1`$. For integers $`k,m\ge1`$ with $`k< n`$, let $`P`$ project orthogonally onto $`\mathop{\mathrm{range}}\nolimits(A\Omega)`$ for a standard Gaussian $`n\times k`$ matrix. Independently draw $`m`$ standard normal vectors $`g_i`$ in $`\mathbb R^n`$. Put $`B=(I-P)A(I-P)`$. The conjecture is that

```math
\mathop{\mathrm{Var}}\nolimits\!\left(\mathop{\mathrm{tr}}\nolimits(PA)+\frac1m\sum_{i=1}^m g_i^T B g_i\right)\le \frac{1}{2km}.
```

For $`2k\le n`$, equality holds for a rank-$`2k`$ orthogonal projector divided by $`2k`$.

## What an answer would change

For a budget of $`4q`$ products and $`n\ge4q`$, the conjecture gives the exact minimax split within this estimator family. Choose $`k=q`$ and $`m=2q`$. The resulting worst relative root mean square error would be $`1/(2q)`$. A counterexample would identify a spectrum where occasional failures to find a dominant direction matter more than a large flat tail.

## Evidence and obstacles

The conditional mean is one, so the whole issue is whether $`4k\,\mathbb E\|B\|_F^2\le1`$. For a normalized rank-$`r`$ projector the left side is $`4k(r-k)_+/r^2`$. Across 720 nonconstant spectra with 4,000 sketches each, the largest estimate was 0.9863. Rare large residuals remain a possible source of failure.

## A first test

For two nonzero eigenvalue levels, integrate out the relative orientation of the Gaussian range and the two eigenspaces. Does flattening the levels always help at rank $`2k`$?

## Related work

[Meyer, Musco, Musco and Woodruff](https://arxiv.org/abs/2010.09649) introduced Hutch++ and established its query complexity. The proposed bound asks for the sharp finite-sample variance of the Gaussian version.

<!-- navigation -->
[← AI-18](../AI-18/README.md) · [All AI-generated conjectures](../README.md) · [AI-20 →](../AI-20/README.md)
<!-- /navigation -->
