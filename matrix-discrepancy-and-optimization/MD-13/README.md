# MD-13 — Can the unprojected Bures barycenter iteration be dimension-free?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix means  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The iterates may approach poorly conditioned matrices before reaching the barycenter. A dimension-free bound would justify the unmodified covariance averaging method on large matrices.

## Problem statement

For positive weights summing to one and $`\alpha I\preceq A_i,X_0\preceq\beta I`$, put $`H(X)=\sum_i w_i(X^{1/2}A_iX^{1/2})^{1/2}`$. Does $`X_{k+1}=X_k^{-1/2}H(X_k)^2X_k^{-1/2}`$ reduce the gap in

```math
\sum_iw_i\mathop{\mathrm{tr}}\nolimits(X+A_i)-2\mathop{\mathrm{tr}}\nolimits H(X)
```

by a factor $`\epsilon`$ within $`\mathop{\mathrm{poly}}\nolimits(\beta/\alpha)\log(2/\epsilon)`$ iterations, uniformly in matrix size?

## Relevance

This is the full-step iteration used for covariance averaging. The question tests whether the usual implementation has a rate controlled by conditioning alone.

## References and status check

Afham (2026), abstract and introduction, unprojected variant. [arXiv 2609.03762](https://arxiv.org/abs/2609.03762).

**Editorial formulation.** Afham obtains a dimension-independent rate by clipping eigenvalues after each step. A rate for a different barycenter map would not establish this recurrence’s behavior.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For the objective $`F`$, the note proposes $`F(X^+)-F_*\le (1-\alpha/\beta)(F(X)-F_*)`$ from every $`X\succ0`$. Averaging the optimal transport factors bounds the decrease from one step. Normalizing the transport maps by their weighted mean gives a feasible dual point that bounds the current gap by $`\beta/\alpha`$ times this decrease, without a uniform lower spectral bound on the iterates.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
