# IE-36 — The limiting pivot permutation for Gaussian symmetric matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Randomized elimination  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Each pivot exposes correlated entries of a symmetric trailing matrix. A limit theorem would show how far permutation models for independent data carry over to symmetric elimination.

## Problem statement

For $`A_n`$ from the Gaussian orthogonal ensemble, let $`\pi_n`$ be the permutation factor in exact GEPP. Does $`n^{-1}\sum_{j=1}^n\delta_{(j/n,\pi_n(j)/n)}`$ converge weakly in probability to uniform area measure on the unit square?

## Relevance

This tests whether the first-pivot bias of a symmetric random matrix persists at macroscopic scale.

**Possible first step.** Track the number of pivot locations in a fixed rectangle of the rescaled permutation plot. Start with its expectation before tackling concentration.

## References and status check

Gunawan, Peca-Medlin & Zhong (2026), Conj. 1 and Prop. 2. [*Random permutations using GEPP*](https://arxiv.org/abs/2610.10481).

The authors quantify a strong finite-size first-pivot bias and provide numerical evidence for the limiting law. This focuses the broader Wigner and independent-entry conjecture on its canonical real symmetric model.

The literature check through 30 December 2026 found no complete resolution of the stated target.
