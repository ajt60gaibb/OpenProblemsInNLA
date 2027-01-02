# RA-42 — Spanning an approximately optimal subspace with few rows

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Regression coresets  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A useful span must contain a single near-minimizer even when a few large residuals dominate the objective. A sharp size guarantee would reduce the search dimension for nonquadratic subspace fitting.

## Problem statement

For fixed $`p>2`$, $`0<\varepsilon<1`$ and vectors $`a_i\in\mathbb R^d`$ spanning at least $`k`$ dimensions, can $`O_p(k/\varepsilon)`$ of them span a space containing a $`k`$-plane $`F`$ with $`\sum_i\mathop{\mathrm{dist}}\nolimits(a_i,F)^p`$ within $`1+\varepsilon`$ of the minimum over linear $`k`$-planes?

## Relevance

The selected vectors become an interpretable search space for robust low-rank fitting.

## References and status check

Woodruff & Yasuda (2024), Def. 1.8 and Question 1.11. [arXiv 2406.02432](https://arxiv.org/abs/2406.02432).

**Editorial formulation.** The lower bound is $`\Omega(k/\varepsilon)`$. The strong uniform cost-preservation results in [arXiv 2608.26047](https://arxiv.org/abs/2608.26047) and repository [RA-05](../../randomized-and-low-rank-approximation/RA-05/README.md) concern a different guarantee.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For fixed $`p>2`$, the proposed existence proof selects $`O_p(k/\varepsilon)`$ vectors using a minimizing plane. A determinant maximization first controls each residual relative to its optimal length. A rank-one update to the map from the minimizing plane into the selected span then increases the reciprocal of the relative cost gap by at least a constant depending on $`p`$ divided by $`k`$ per step.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
