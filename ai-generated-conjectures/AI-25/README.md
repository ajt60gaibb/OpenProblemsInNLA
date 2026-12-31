# AI-25 — How many extra points does greedy interpolation need?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A Gaussian process surrogate can request the next simulation where its posterior variance is largest. Once the value is computed, that location is effectively permanent. An optimal design could relocate every sample whenever the budget changes. How much does the inability to move old samples actually cost?

## Proposed problem

On $`[-1,1]`$ let $`K(x,y)=\exp(-(x-y)^2)`$. For a set $`S`$ of distinct sites define $`v_S(x)=1-K(x,S)K(S,S)^{-1}K(S,x)`$ and $`v_\varnothing=1`$. Let $`V(S)=\max_x v_S(x)`$. Start with $`G_0=\varnothing`$ and add the leftmost maximizer at each step. Is there a fixed integer $`b\ge0`$ such that for all sufficiently large $`k`$

```math
V(G_{k+b})\le\inf_{|S|=k} V(S)\,?
```

The conjecture is that such a $`b`$ exists.

## What an answer would change

The answer would measure the cost of adaptation in actual function evaluations. For a rapidly decaying error curve, matching a convergence exponent can still leave a growing gap in the number of evaluations. An additive bound would put a fixed price on an entire sequence of irreversible decisions.

## Evidence and obstacles

The Gaussian feature expansion has coefficients $`2^j/j!`$ after extracting $`\exp(-x^2-y^2)`$. Factorial decay suggests that a few extra points might offset a polynomial loss in the geometry of the interpolation sites. In 140-digit arithmetic on a 241-point grid, at $`k=32`$ the greedy variance was 6.50 times that of a Chebyshev design. Two more greedy points reduced that ratio to 0.0153. Chebyshev sites are a comparison design, so this does not test the unknown optimum directly.

## A first test

Compare greedy variance with the best degree-$`k`$ monic polynomial on the interval after removing the Gaussian feature weights. Polynomial losses matter in this comparison.

## Related work

[Santin and Haasdonk](https://www.ians.uni-stuttgart.de/anm/publications/files_publication_anm/SH16b_www_p-greedy.pdf) establish convergence rates for the P-greedy algorithm. The proposed comparison counts the additional points required to match the best freely placed design.

<!-- navigation -->
[← AI-24](../AI-24/README.md) · [All AI-generated conjectures](../README.md) · [AI-26 →](../AI-26/README.md)
<!-- /navigation -->
