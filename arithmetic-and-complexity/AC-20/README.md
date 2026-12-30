# AC-20 — Waring rank of the cubic trace

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Fast matrix products  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A numerical decomposition supplies neither an exact identity nor a matching lower bound. This small polynomial is a test case for certifying symmetric arithmetic complexity.

## Problem statement

Is the least $`r`$ in $`\mathop{\mathrm{tr}}\nolimits(X^3)=\sum_{j=1}^r\ell_j(X)^3`$ for complex $`3\times3`$ matrices $`X`$ and complex linear forms $`\ell_j`$ equal to eighteen?

## Relevance

This measures symmetric multiplication cost on a single repeated matrix, distinct from the bilinear rank of two independent inputs.

## References and status check

Chiantini et al. (2017), Conjecture 2.8. [*Polynomials and the exponent of matrix multiplication*](https://arxiv.org/abs/1706.05074).

**Editorial formulation.** Proposition 2.6 gives a lower bound fourteen. The source marks its eighteen-term construction as numerical. The conjecture requires exact optimality.

The literature check through 30 December 2026 found no complete resolution of the stated target.
