# AI-16 — Can a dense matrix predict Lanczos error on a sparse graph?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

To estimate a graph's expansion, we often run Lanczos until its largest nontrivial Ritz value appears stable. A useful stopping rule must resolve errors comparable with the spacing between the top eigenvalues. Can inexpensive tridiagonal simulations for a dense random model calibrate that budget on a graph with only three neighbors per vertex?

## Proposed problem

For fixed $`d\ge3`$ take a uniform simple $`d`$-regular graph on $`n`$ labeled vertices with $`nd`$ even. Divide its adjacency matrix by $`\sqrt{d-1}`$ and restrict to the orthogonal complement of the constants. Set $`N=\lfloor nd(d-1)/(d-2)^2\rfloor`$. Compare with a real Gaussian orthogonal ensemble matrix of order $`N`$ with off-diagonal variance $`1/N`$ and diagonal variance $`2/N`$. In each model let $`E_k`$ be the largest eigenvalue minus the largest $`k`$-step Ritz value from a uniform unit start, with zero error after exact recovery. For each $`t>0`$, the conjecture predicts a common nondegenerate limiting distribution for

```math
N^{2/3}E_{\lfloor tN^{1/3}\rfloor}.
```

## What an answer would change

A common law would predict a full distribution of iteration errors from the degree and graph size alone. Failure would demonstrate how two problems with matching extreme eigenvalue statistics can require different work to resolve those eigenvalues.

## Evidence and obstacles

Near 2 the graph's limiting density divided by the semicircle density tends to $`d(d-1)/(d-2)^2`$. This selects $`N`$. An endpoint polynomial of degree $`k`$ resolves a layer of width roughly $`k^{-2}`$, suggesting the iteration scale. Finite sizes still differ. At $`t=1`$, the scaled medians in 70 trials were 6.75 for cubic graphs of order 6,000 and 8.87 for the dense model. It remains to control how the rest of the spectrum influences the Lanczos polynomial.

## A first test

Compare the two models for smooth functions of the scaled error at a single value of $`t`$. Conditioning on the eigenvalues leaves a random weighted polynomial problem.

## Related work

[Huang, McKenzie and Yau](https://arxiv.org/abs/2412.20263) establish edge universality for random regular graphs. The question asks about the error of the evolving Ritz approximation.

<!-- navigation -->
[← AI-15](../AI-15/README.md) · [All AI-generated conjectures](../README.md) · [AI-17 →](../AI-17/README.md)
<!-- /navigation -->
