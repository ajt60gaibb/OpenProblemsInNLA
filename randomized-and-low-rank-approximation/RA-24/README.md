# RA-24 — Sparse approximation from matrix–vector products without a logarithmic loss

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix queries  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Errors propagate as rows and columns are eliminated in a mask-dependent order. A bound on aggregate error without a union bound over the elimination steps would affect sparse recovery from implicit operators.

## Problem statement

Fix $`0<\varepsilon<1`$. Let $`s`$ be the least integer for which repeatedly deleting any row or column containing at most $`s`$ remaining ones clears a given binary $`m\times n`$ mask. Can a polynomial-time randomized algorithm, given the mask, use $`O(s/\varepsilon)`$ nonadaptive products with $`A,A^\top`$ to output a supported matrix whose Frobenius error is at most $`1+\varepsilon`$ times the best supported error with probability $`0.9`$ for every real $`A`$?

## Relevance

For fixed bandwidth or arrow-like structure, a positive result removes dimension dependence.

**Possible first step.** Use a mask that peels in many rounds but has low degree at every removal. Can the same probes be reused without accumulating error?

## References and status check

Musco & Ramesh (2026), Thms. 2–3 and §5. [arXiv 2606.12179](https://arxiv.org/abs/2606.12179).

The upper bound costs $`O(s\log(m+n)/\varepsilon)`$ at fixed success probability. Even exact recovery needs $`\Omega(s)`$ queries. The target depends on the elimination order of the mask, whereas [RE-05](../../randomized-and-low-rank-approximation/RE-05/README.md) counts basis elements of a general linear family.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed decoder reuses $`O(s/\varepsilon)`$ nonadaptive Gaussian products throughout the deletion order in exact real arithmetic. Reverse interpolation recovers all on-mask contributions exactly. To bound the noise from an off-mask pair, the argument isolates one endpoint, estimates the resulting change in the interpolation maps and uses vertex sign symmetry to cancel cross terms.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
