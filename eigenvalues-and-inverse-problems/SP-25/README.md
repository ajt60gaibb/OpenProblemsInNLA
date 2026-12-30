# SP-25 — Worst eigenbasis conditioning of integer matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Repeated eigenvalues allow changes of basis within each eigenspace even when distinct eigenspaces nearly coincide. The extremal condition number governs worst-case precision estimates for eigendecomposition.

## Problem statement

For diagonalizable $`n\times n`$ integer matrices with entries bounded by $`2^b`$, determine the sharp order of $`\max_A\log_2\min_{A=VDV^{-1}}\kappa_2(V)`$ with $`D`$ diagonal. Both factors may be complex.

## Relevance

The cost of reporting an accurate change of basis can exceed the cost of reporting the eigenvalues.

## References and status check

Srivastava (2023), Q4 and equations (5)–(6). [*The Complexity of Diagonalization*](https://arxiv.org/abs/2305.10575).

**Editorial formulation.** The survey gives $`\widetilde O(bn^3)`$ for the logarithm. The sharp order is the target, independent of improvements to this upper estimate alone.

The literature check through 30 December 2026 found no complete resolution of the stated target.
