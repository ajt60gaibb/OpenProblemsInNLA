# RA-45 — Logarithmic accuracy dependence for sums of residual norms

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Regression solvers  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A barrier with iteration count governed by the variable dimension must still admit inexpensive Hessian solves. This would improve high-accuracy algorithms for regression with groups of correlated residuals.

## Problem statement

For $`A`$ with $`n`$ columns and any partition of its rows into $`m`$ blocks, can a polynomial-time interior-point method find a $`(1+\varepsilon)`$-minimizer of $`\sum_i\|A_ix-b_i\|_2`$ with probability $`0.9`$ using $`\widetilde O(\sqrt n\log(1/\varepsilon))`$ Newton steps with block-weighted normal-equation solves, independently of $`m`$ up to logarithms?

## Relevance

This would combine high precision with an iteration count controlled by the number of variables.

## References and status check

Manoj & Ovsiankin (2024 version), after Thm. 3. [*The Change-of-Measure Method, Block Lewis Weights, and Approximating Matrix Block Norms*](https://arxiv.org/abs/2311.10013).

**Editorial formulation.** The two benchmarks are $`\widetilde O(\sqrt m\log(1/\varepsilon))`$ and $`\widetilde O(\sqrt n/\varepsilon)`$. The source asks for the combined iteration bound. The Newton-step formulation specifies the intended algorithmic class.

The literature check through 30 December 2026 found no complete resolution of the stated target.
