# RA-47 — Distortion under entrywise finite powers above two

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Column selection  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Lower-bound examples must force error on enough entries to survive summation at a finite exponent, even after oversampling. This would establish the limits of interpretable column selection for large residuals.

## Problem statement

For each fixed $`2< p<\infty`$ and constant $`C>0`$, are there real $`n\times d`$ matrices for arbitrarily large $`k`$ such that every approximation $`A_{:,S}X`$ with $`|S|\le Ck\log d`$ has entrywise $`\ell_p`$ error at least $`\Omega_{p,C}(k^{1/2-1/p})`$ times the positive optimal rank-$`k`$ error in the same norm?

## Relevance

This tests whether oversampling representative columns overcomes the geometry of a non-Euclidean loss.

## References and status check

Woodruff & Yasuda (2023), Question 1.14, Thm. 1.15 and p. 15. [*New Subset Selection Algorithms for Low Rank Approximation: Offline and Online*](https://arxiv.org/abs/2304.09217).

**Editorial formulation.** The algorithm gives this order from above. The matching max-entry lower-bound example does not extend to finite $`p`$.

The literature check through 30 December 2026 found no complete resolution of the stated target.
