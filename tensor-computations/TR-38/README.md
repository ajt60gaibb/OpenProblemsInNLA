# TR-38 — Dimension of the bond-two periodic tensor train

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor networks  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The tangent spaces can acquire dependencies around a cycle even after eliminating internal changes of basis. An all-length formula would give a reliable parameter count for periodic tensor networks.

## Problem statement

For $`d\ge5`$, $`n_i\ge2`$, does the affine complex Zariski closure of tensors with entries $`\mathop{\mathrm{tr}}\nolimits(A_{1,j_1}\cdots A_{d,j_d})`$, $`A_{i,j}\in\mathbb C^{2\times2}`$, have dimension $`\min\{\prod n_i,4(\sum n_i-d)+1\}`$?

## Relevance

This would tell whether gauge freedom accounts for all lost degrees of freedom in long tensor rings.

## References and status check

Bernardi, De Lazzari and Gesmundo (2021), Conjecture 5.4, long cycles. [*Dimension of Tensor Network varieties*](https://arxiv.org/abs/2101.03148).

**Editorial formulation.** The authors check lengths five through seven. The conjecture deliberately treats triangles and squares separately. A later triangular classification appears in [arXiv 2602.15114](https://arxiv.org/abs/2602.15114).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed Jacobian argument starts at five binary sites, where a specified $`21\times21`$ minor has determinant $`2`$. Adding a site with identity as its first symbol, or a zero matrix for an additional symbol, preserves this minor and supplies four independent directions per extra nonidentity symbol. The resulting rank $`4\sum_i(n_i-1)+1`$ matches the upper bound obtained from the infinitesimal gauge action.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
