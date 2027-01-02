# RA-66 — Inverse trace lower bounds at moderate dimension

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The smaller dimension limits how well a random instance can conceal its spectrum from adaptive probes. A lower bound would connect the approximation of a reciprocal to the practical cost of stochastic trace estimation.

## Problem statement

Let $`A`$ be real symmetric of order $`n=\lceil\kappa^3\rceil`$ with spectrum in $`[-\kappa,-1]\cup[1,\kappa]`$. Must an adaptive randomized algorithm using only products $`Av`$ take $`\Omega(\kappa\log n)`$ queries in the worst case to estimate $`\mathop{\mathrm{tr}}\nolimits(A^{-1})`$ to additive error $`5\|A^{-1}\|_F`$ with success probability $`2/3`$?

## Relevance

A dimension-sensitive lower bound would tell when polynomial approximation of reciprocals really controls the cost of this trace estimate.

## References and status check

Dereziński, Epperly & Meyer (2026), §2.4 following Cor. 2.7. [arXiv 2602.04842](https://arxiv.org/abs/2602.04842).

The paper obtains this order for $`n\gtrsim\kappa^{6+\delta}`$ with fixed $`\delta>0`$. The cubic dimension isolates a case inside the unresolved regime. More recent linear-solve lower bounds such as [arXiv 2609.10874](https://arxiv.org/abs/2609.10874) target a different output.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed $`\Omega(\kappa\log n)`$ lower bound at $`n=\lceil\kappa^3\rceil`$ uses two spectra with nonuniform integer multiplicities and disjoint admissible inverse-trace intervals. A Chebyshev construction cancels the low moments before rounding. A direct Hellinger distance estimate for shifted Wishart matrices controls the resulting rounding errors in the simulation of adaptive queries.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
