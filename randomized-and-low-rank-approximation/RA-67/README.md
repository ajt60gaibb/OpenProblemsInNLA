# RA-67 — A relative-error scheme for entrywise cubic loss

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Low-rank approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The signs of the residuals change across candidate subspaces, disrupting polynomial representations of the objective. A sharp approximation would broaden loss functions available for low-rank fitting.

## Problem statement

For fixed $`k`$ and $`\epsilon>0`$, given a rational $`m\times n`$ matrix $`A`$, can one produce in polynomial time a rank-at-most-$`k`$ matrix $`B`$ satisfying

```math
\|A-B\|_{\ell_3}\le(1+\epsilon)\min_{\mathop{\mathrm{rank}}\nolimits X\le k}\|A-X\|_{\ell_3},
```

where $`\|Y\|_{\ell_3}=(\sum_{ij}|Y_{ij}|^3)^{1/3}`$?

## Relevance

The first odd exponent above two isolates the obstruction caused by the absolute value in polynomial relaxations of entrywise loss.

## References and status check

Anderson, Bakshi and Hopkins (2026), abstract and introduction, first uncovered integer exponent. [arXiv 2604.22699](https://arxiv.org/abs/2604.22699).

**Editorial formulation.** The new relative-error scheme covers even $`p>2`$. Earlier constant-factor, additive-error and increased-rank guarantees give different outputs. No later extension to cubic loss surfaced.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For fixed $`k`$ and accuracy, the proposed polynomial-time scheme describes a near-optimal fit through two rounds of sampled cubic regression, first on columns and then on rows. Taking the median of loss differences across five blocks controls the cost of atypical responses. Quantifier elimination in a fixed number of parameters and rounding the two factors separately would yield rational output of rank at most $`k`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
