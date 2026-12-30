# TR-36 — Generic Comon equality for cubics

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Symmetric tensors  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A generic symmetric tensor can have decompositions with unrelated factors in all three positions. Controlling these alternatives would establish when symmetric compression achieves generic optimality.

## Problem statement

For every $`n`$, does a Zariski-general $`T\in\mathop{\mathrm{Sym}}\nolimits^3\mathbb C^n`$ have CP rank equal to its Waring rank, the least number of symmetric cubes summing to it?

## Relevance

If so, enforcing symmetry on generic cubic data would cost no extra rank.

## References and status check

Li (2026), question (1.2) and Theorem 1.1. [arXiv 2612.30925](https://arxiv.org/abs/2612.30925).

Li proves equality when the alternative summands have the form $`a\otimes a\otimes b`$. Exceptional exact-rank counterexamples leave generic equality undecided. [TR-10](../../tensor-computations/TR-10/README.md) concerns border rank.

The literature check through 30 December 2026 found no complete resolution of the stated target.
