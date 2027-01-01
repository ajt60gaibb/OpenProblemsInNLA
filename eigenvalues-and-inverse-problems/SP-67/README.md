# SP-67 — Counting positive eigenvalues with a known gap

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Solution claimed  
**Last checked:** 2027-01-01

**Rating rationale:** A lower bound must exclude algorithms that use the same queries to locate the positive subspace and estimate its dimension. This bears on both numerical inertia estimation and matrix-function trace algorithms.

## Problem statement

Given an exact matvec oracle for a real symmetric $`n\times n`$ matrix with spectrum in $`[-1,-g]\cup[g,1]`$, $`0< g<1/2`$, is $`\Omega(1/(g\varepsilon))`$ work in matvecs necessary in the worst dimension to estimate the number of positive eigenvalues within a factor $`1\pm\varepsilon`$, $`0<\varepsilon<1/4`$, with probability $`2/3`$? Allow adaptive randomized algorithms.

## Relevance

This tests whether the costs of approximating a spectral projector and estimating its trace must multiply.

## References and status check

Dereziński, Epperly & Meyer (2026), closing questions, p. 12 and Thm. 2.4. [arXiv 2602.04842](https://arxiv.org/abs/2602.04842).

**Editorial formulation.** The theorem gives additive bounds. This is a concrete specialization of the proposed relative spectral-sum lower bound to the discontinuous projector function. It concerns arbitrary gapped inputs and a multiplicative count.

## Solution claim — 2026-12-31

[Issue #536](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/536) by `magna2645` gives this AI-assisted reduction. No fixed query budget suffices in all dimensions, even at fixed admissible $`g,\varepsilon`$.

Use the GOE matrix $`W`$ and independent uniform unit vector $`u`$ of [Simchowitz, El Alaoui and Recht, Definition 3.2 and Proposition 6.4, (6.36)](https://arxiv.org/pdf/1704.04548#page=16). For $`h\in\{0,1\}`$ set

```math
M_h=W/\sqrt d+24h uu^\top,\qquad A_h=[1]\oplus(M_h-12I)/15.
```

Each product with $`A_h`$ costs one product with $`M_h`$. For any fixed number of adaptive queries, (6.36) gives transcript total variation $`o(1)`$ as $`d\to\infty`$, also after averaging over independent random seeds.

With probability $`1-o(1)`$, $`\|W/\sqrt d\|_2\le3`$. By Weyl's inequalities the spectrum of $`M_h`$ then lies in $`[-3,3]`$ except for $`h`$ eigenvalues in $`[21,27]`$. Thus $`A_h`$ has spectrum in $`[-1,-3/5]\cup[3/5,1]`$ and exactly $`1+h`$ positive eigenvalues.

Since $`1+\varepsilon<2(1-\varepsilon)`$, successful estimates distinguish the cases. Truncate at the query budget and extend arbitrarily off the promise. The sum of testing errors would be at most $`2/3+o(1)`$, contradicting the total variation lower bound $`1-o(1)`$ on that sum.
