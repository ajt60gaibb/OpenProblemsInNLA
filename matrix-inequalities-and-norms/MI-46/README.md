# MI-46 — Is every norm above two attainable by a binary mask?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schur multipliers  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Prescribing an exact amplification close to two requires compatible lower and upper bounds on every finite restriction of one infinite pattern. This would identify the continuous range of spectral norm losses from entry masking.

## Problem statement

For each real $`t\ge2`$ does a countable binary matrix $`B`$ exist for which the supremum of $`\|B\circ X\|_2/\|X\|_2`$ over nonzero finitely supported complex matrices equals $`t`$, with spectral norm?

## Relevance

This asks which worst-case amplification factors can arise from zeroing entries of arbitrarily large matrices.

## References and status check

Levene (2026), Question 6.1(b). [arXiv 2611.08419](https://arxiv.org/abs/2611.08419).

Theorem 1.1 proves a half-line starting at a much larger threshold. The off-diagonal mask attains two.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed construction covers an interval starting at two by varying the branching numbers of rooted trees attached to three choices of a bipartite core, extending Levene’s method. For larger values it uses Shearer’s caterpillar construction to approximate the desired spectral radius from below. Binary masks built from the finite graphs can then be combined by a countable direct sum to attain the supremum.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
