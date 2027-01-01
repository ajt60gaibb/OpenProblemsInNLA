# IE-31 — The price of small singular-value outliers

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Linear systems  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A lower bound has to survive adaptive probes aimed directly at the exceptional subspace. This would quantify the value of deflating small singular modes in iterative solvers.

## Problem statement

For $`0\le\ell< n`$, $`\sigma_1(A)/\sigma_{n-\ell}(A)\le K`$ and $`A`$ nonsingular of order $`n`$, determine the minimax number of adaptive products with $`A,A^*`$ needed to solve $`Ax=b`$ to relative residual $`\varepsilon`$ with probability at least $`2/3`$. In particular, for $`\ell\ge1`$, is the multiplicative $`\ell K`$ dependence sharp up to logs before saturation at $`n`$?

## Relevance

Near-null modes behave differently from the large modes removed by deflation.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 2.7. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

**Editorial formulation.** This version fixes the oracle and the error metric. The survey cites the Axelsson–Lindskog estimate. The fine-grained lower bound in [arXiv 2602.04842](https://arxiv.org/abs/2602.04842) concerns large outliers.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed minimax bound saturates at exactly $`n`$ queries for $`K>1`$, $`\ell\ge1`$ and $`0<\varepsilon<1`$ when probes and matrices use the same field. With no bound on the full condition number, a vanishing shift of a singular Gaussian Gram matrix can force solutions of unbounded norm while the transcript of fewer than $`n`$ adaptive queries converges in total variation. The note also proposes order $`\ell+1`$ for $`K=1`$ and a Haar unitary lower bound matching the Chebyshev rate up to constants for $`\ell=0`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
