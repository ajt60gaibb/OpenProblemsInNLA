# AI-29 — Can rough coefficients change a separator rank?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

Two distant separators of a heterogeneous grid interact through a dense block after eliminating the interior. Compression depends on singular values that may be exponentially smaller than the largest. Can a homogeneous calculation still predict how many columns to keep?

## Proposed problem

On the square grid $`\{0,\ldots,N\}^2`$, ground the horizontal sides. Give nearest-neighbor edges independent weights 1 or 2 with equal probabilities, halving the resulting weights on edges parallel to and lying on the two vertical sides. Eliminate all interior unknowns from the weighted Laplacian. Write the Schur complement on the left and right sides as $`\begin{pmatrix}A&B\\B^T&D\end{pmatrix}`$ and put $`C=A^{-1/2}BD^{-1/2}`$. For every integer sequence $`1\le j=j(N)=o(\sqrt{N/\log N})`$, the conjecture is

```math
\frac{\sigma_j(C)}{\mathop{\mathrm{sech}}\nolimits(\pi j)}\xrightarrow{\mathbb P}1,
```

with singular values in decreasing order.

## What an answer would change

The diagonal blocks set the natural energy units on the two sides. A positive answer would justify calibrating the rank at increasingly small tolerances from geometry alone in this model. A failure would expose a scale on which microscopic scattering alters the apparent cost of a direct solver despite a homogeneous macroscopic limit.

## Evidence and obstacles

With unit conductances a sine transform gives $`\sigma_j=\mathop{\mathrm{sech}}\nolimits(N\gamma_j)`$, where $`\cosh\gamma_j=2-\cos(\pi j/N)`$. Thus $`N\gamma_j=\pi j+O(j^3/N^2)`$. A scalar effective conductivity also cancels from $`C`$. For random edges a small additive error in the Schur complement could swamp the quantity of interest.

## A first test

For $`j=5`$, the homogeneous prediction is only about $`3.01\times10^{-7}`$. Across ten random grids at $`N=192`$, the observed ratios ranged from 0.974 to 1.034. Test a slowly growing index next.

## Related work

[Hauck, Ma and Peterseim](https://arxiv.org/abs/2610.25230) obtain exponential width bounds for local harmonic approximation. This question asks for individual discrete singular values, including their leading factors, in a random medium.

<!-- navigation -->
[← AI-28](../AI-28/README.md) · [All AI-generated conjectures](../README.md) · [AI-30 →](../AI-30/README.md)
<!-- /navigation -->
