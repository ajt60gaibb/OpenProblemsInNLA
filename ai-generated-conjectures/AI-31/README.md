# AI-31 — How far can the poles travel in model reduction?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

An iterative rational Krylov algorithm repeatedly solves shifted systems and moves its shifts to the new reduced poles reflected across the imaginary axis. Close to a good reduced model, local convergence theory is helpful. Earlier in the run there is a practical concern. Can the shifts keep returning to regions that the solver already visited?

## Proposed problem

Take distinct $`1\le x_1<\cdots< x_n\le K`$, $`K>1`$, positive $`w_i`$, and $`1\le r< n`$. Start with any sorted shifts $`s^0\in[1,K]^r`$. Let $`s^{m+1}`$ be the ordered zeros of the degree-$`r`$ monic orthogonal polynomial for the measure $`\sum_i w_i\prod_{j=1}^r(x_i+s_j^m)^{-2}\delta_{x_i}`$. The conjecture is that for an absolute $`C`$,

```math
\sum_{m=0}^\infty\|\log s^{m+1}-\log s^m\|_1\le Cr\log K,
```

with logarithms taken componentwise.

## What an answer would change

This is the symmetric single-input, single-output iteration for $`\sum_i w_i/(z+x_i)`$, including the confluent version for repeated shifts. The bound would force convergence from every initialization and control the number of updates whose average logarithmic movement exceeds a prescribed threshold. It allows different limiting models from different starts and makes no assertion of global optimality.

## Evidence and obstacles

For one shift the map is a weighted average of the $`x_i`$. Increasing the shift tilts its weights toward larger $`x_i`$, so the iterates are monotone from the first move and the bound holds with $`C=1`$. For several shifts individual coordinates can move in opposing directions. Across 1,200 runs through order 12, the largest recorded partial sum divided by $`r\log K`$ was 0.962. One run reached the 500-step limit. Long slow paths are the main numerical blind spot.

## A first test

Study two ordered shifts before considering higher orders. A bound on the number of direction changes of each shift, uniform in the number of original poles, would suffice in this case.

## Related work

[Flagg, Beattie and Gugercin](https://arxiv.org/abs/1107.5363) prove local convergence of IRKA at local minima in the symmetric setting. The proposal asks for a global path-length bound over all positive discrete spectral measures.

<!-- navigation -->
[← AI-30](../AI-30/README.md) · [All AI-generated conjectures](../README.md)
<!-- /navigation -->
