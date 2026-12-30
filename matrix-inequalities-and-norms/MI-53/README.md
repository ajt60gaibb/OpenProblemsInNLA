# MI-53 — Subpolynomial distortion for the two-to-four norm

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Concentration along an unknown input direction can dominate the fourth moment. Success for arbitrarily small exponents would affect both matrix norm approximation and expansion testing.

## Problem statement

For every fixed $`\epsilon>0`$, is there a polynomial-time algorithm estimating $`\max_{\|x\|_2=1}\|Ax\|_4`$ within a factor $`d^\epsilon`$ for every rational $`n\times d`$ matrix?

## Relevance

A better bound controls directional fourth moments from finite data and improves small-set expansion algorithms.

## References and status check

Hopkins and Tiegel (2026), introduction and §2.3. [arXiv 2605.25303](https://arxiv.org/abs/2605.25303).

Their $`d^{1/8}`$ certificate saturates the Frobenius norm comparison used in its proof. Improving the exponent requires a tighter comparison or a different algorithm.

The cited upper bound gives the requested guarantee for $`\epsilon\ge 1/8`$. The question concerns all smaller positive exponents.

The literature check through 30 December 2026 found no complete resolution of the stated target.
