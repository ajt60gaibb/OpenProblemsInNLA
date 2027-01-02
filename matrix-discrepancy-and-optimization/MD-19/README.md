# MD-19 — Second moment of the number of small-norm signings

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral discrepancy  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Pairs of sign vectors share a random matrix component whose size depends on their overlap. The resulting joint spectral rate determines whether counting arguments can certify feasibility.

## Problem statement

Let $`A_i`$ be independent order-$`d`$ GOE matrices with off-diagonal variance $`1/d`$, $`N=\lfloor\tau d^2\rfloor`$, and $`Z_\kappa`$ the number of sign vectors satisfying $`\|\sum_i\sigma_i A_i\|_2\le\kappa\sqrt N`$. For $`\tau>0`$ and $`0<\kappa<2`$, compute $`\lim_{d\to\infty}d^{-2}\log\mathbb E Z_\kappa^2`$ in a form allowing one to decide when it equals twice the first-moment exponent.

## Relevance

This requires controlling two correlated spectra under simultaneous bounds. The answer would locate the failure of a common probabilistic proof technique independently of the true feasibility threshold.

## References and status check

Maillard (2024), Open Question 1.1 and equation (34). [*Average-case matrix discrepancy: satisfiability bounds*](https://arxiv.org/abs/2410.17887).

**Editorial formulation.** The first moment uses a single constrained spectrum. Theorem 1.9 gives conditional evidence that the second-moment technique can fail before signings disappear. Subsequent algorithmic bounds do not evaluate this moment. [arXiv 2610.01591](https://arxiv.org/abs/2610.01591)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The note groups pairs of signings by their absolute overlap $`q`$ and proposes a variational formula balancing the joint GOE confinement exponent against the entropy cost. The predicted equality region in $`\tau`$ is a closed half-line. The maximization includes the limiting value $`(1-\kappa^2/4)^4/2`$ at zero overlap. This threshold concerns the second moment alone and leaves the probability of finding a feasible signing open.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
