# MI-36 — Are bad product orderings rare for Wishart inputs?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix products  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Extremal norms depend on the order of noncommuting positive factors even at fixed word length. A limiting comparison would indicate whether worst-case ordering failures are typical in covariance products.

## Problem statement

For fixed positive integers $`p,q`$ and a word $`w`$ containing $`p`$ copies of $`A`$ and $`q`$ copies of $`B`$ that can violate $`\|w\|_2\le\|A^pB^q\|_2`$ on positive definite matrices, does the violation probability tend to zero for $`A=XX^T/n,\ B=YY^T/n`$ with independent standard real Gaussian $`n\times n`$ matrices $`X,Y`$?

## Relevance

This separates typical amplification from worst-case behavior when reordering noncommuting products.

## References and status check

Lavault (2026), §8.1, editorial choice of square Wishart model. [Hexagon 2612.05301v1](https://hexagonmath.org/pdf/2612.05301v1).

**Editorial formulation.** The preprint classifies uniform inequalities, with $`A^2BAB`$ a short failure. Counting words differs from taking probability over the inputs to a fixed word.

The literature check through 30 December 2026 found no complete resolution of the stated target.
