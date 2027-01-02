# IE-56 — How hard is inversion on narrow spectral intervals?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Polynomial approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The polynomial can vary freely between tiny spectral neighborhoods, unlike on a full interval. A sharp obstruction would identify the limitations of a widely used approach to finite-precision Krylov analysis.

## Problem statement

For large $`\kappa`$ and $`\eta=\kappa^{-4}`$, can one choose $`O(\log^2\kappa)`$ centers $`\lambda_i\in[1/\kappa,1]`$ such that every real polynomial $`p`$ with $`\max_{x\in\bigcup_i[\lambda_i-\eta,\lambda_i+\eta]}|p(x)-1/x|<1/6`$ has degree $`\widetilde\Omega(\sqrt\kappa)`$?

## Relevance

This asks how much spectral clustering can help convergence estimates based on a polynomial that is accurate around each eigenvalue.

## References and status check

Musco, Musco & Sidford (2024 revision), Thm. 3 and discussion after Cor. 4. [*Stability of the Lanczos Method for Matrix Function Approximation*](https://arxiv.org/abs/1708.07788).

**Editorial formulation.** Their construction gives an exponent of at least $`1/5`$. They propose $`1/2`$ up to logarithms. This is a minimax approximation problem independent of whether an actual floating-point run follows the polynomial bound.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed negative answer gives, for each fixed $`C`$, an approximant of degree $`O_C(\kappa^{1/2-\delta_C})`$ for some $`\delta_C>0`$ for every choice of at most $`C\log^2\kappa`$ centers. The construction redistributes a positive density of zeros of $`1-xp(x)`$ in logarithmic coordinates toward the interval centers, then discretizes it by cumulative mass. The key estimate is uniform over the entire union of intervals of radius $`\kappa^{-4}`$, including overlapping intervals.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
