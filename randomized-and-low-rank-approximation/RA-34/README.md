# RA-34 — Parallel rounds for certifying a negative direction

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD testing  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Feedback can concentrate measurements on a candidate negative eigenspace. A lower bound must quantify how much information each batch can extract while preserving one-sided correctness, a basic issue in parallel matrix testing.

## Problem statement

Given real symmetric $`A`$ through bilinear queries $`u^\top Av`$, determine up to logarithms the minimum total queries as a function of $`R,\varepsilon`$ in at most $`R`$ adaptive batches. Always accept PSD inputs and reject with probability $`2/3`$ if $`\lambda_{\min}(A)<-\varepsilon\|A\|_*`$, in worst-case dimension.

## Relevance

Sequential depth can dominate the cost of an inexpensive quadratic-form oracle.

## References and status check

Needell, Swartworth & Woodruff (2023 version), Table 1 and concluding questions. [*Testing Positive Semidefiniteness Using Linear Measurements*](https://arxiv.org/abs/2204.03782).

**Editorial formulation.** The reported endpoints are $`\widetilde\Theta(\varepsilon^{-2})`$ without feedback and $`\widetilde\Theta(\varepsilon^{-1})`$ with full feedback. The explicit rounds question also appears in Swartworth’s thesis, §3.8, [paper](https://escholarship.org/content/qt3j7494h8/qt3j7494h8.pdf).

The gap concerns intermediate round budgets between a single batch and unrestricted sequential access.

The literature check through 30 December 2026 found no complete resolution of the stated target.
