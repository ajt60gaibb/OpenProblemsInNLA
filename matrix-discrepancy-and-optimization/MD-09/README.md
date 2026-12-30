# MD-09 — How many flips destroy full rank?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Lower bounds must rule out adversarial changes spread across many dependent rows. A sharp threshold would quantify the robustness of discrete random rank against sparse corruption.

## Problem statement

For an $`n\times n`$ matrix of independent uniform signs, is the fewest individual sign changes needed to make it singular $`(1/2+o(1))n`$ with probability tending to one?

## Relevance

This is a discrete distance to singularity under adversarial changes.

## References and status check

Vu (2020), Conjecture 11.5. [*Recent progress in combinatorial random matrix theory*](https://arxiv.org/abs/2005.02797).

**Editorial formulation.** Making two rows agree up to sign gives the upper bound. The result for sufficiently rectangular random matrices in [arXiv 1910.03619](https://arxiv.org/abs/1910.03619) does not cover the square case.

The literature check through 30 December 2026 found no complete resolution of the stated target.
