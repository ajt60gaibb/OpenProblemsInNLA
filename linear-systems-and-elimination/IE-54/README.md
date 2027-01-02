# IE-54 — Best intermediate iterate for a pole in a spectral gap

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Lanczos approximation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Near-singularity of a Ritz matrix can amplify the double pole even for a well-conditioned input. A single safe intermediate iterate would justify selecting among Lanczos approximants for indefinite problems.

## Problem statement

Take real symmetric $`A`$ with spectrum in $`[-\kappa,-1]\cup[1,\kappa]`$, $`b\ne0`$ and $`k\ge2`$. Before breakdown let $`Q_j`$ be the Lanczos basis of $`\mathcal K_j(A,b)`$ and $`T_j=Q_j^\top A Q_j`$. Is

```math
\min_{j\le k,\,T_j\text{ invertible}}\|A^{-2}b-Q_jT_j^{-2}Q_j^\top b\|_2
```

bounded by $`\mathop{\mathrm{poly}}\nolimits(k,\kappa)\min_{y\in\mathcal K_{k-1}}\|A^{-2}b-y\|_2`$ uniformly in dimension?

## Relevance

Individual Ritz values can approach the pole even when $`A`$ is safely invertible.

## References and status check

Amsel et al. (2024 revision), §5 and Appendix E.2. [*Nearly Optimal Approximation of Matrix Functions by the Lanczos Method*](https://arxiv.org/abs/2303.03358).

**Editorial formulation.** The authors propose a best-iterate guarantee for interior poles. This tests a double pole with one step of slack from Thm. 4. The 2026 estimates in [arXiv 2608.07160](https://arxiv.org/abs/2608.07160) assume positive definiteness and a different function class.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed comparison factor is $`1+\kappa^2(\kappa+\sqrt{1+\kappa^2})^2`$, independent of $`k`$. The Lanczos recurrence and the shared leading block preclude both $`T_{k-1}`$ and $`T_k`$ from having a Ritz value of modulus below $`\sqrt{1+\beta_k^2}-\beta_k`$, where $`\beta_k`$ is the next subdiagonal. A residual identity for the better-separated compression then compares its inverse-square iterate with every vector in $`\mathcal K_{k-1}`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
