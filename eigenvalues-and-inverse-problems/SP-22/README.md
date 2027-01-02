# SP-22 — Roundoff in randomized pencil diagonalization

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Local splitting errors can accumulate under repeated changes of coordinates on both sides of a pencil. A global bound would clarify the precision required by fast generalized eigensolvers.

## Problem statement

For $`\|A\|_2,\|B\|_2\le1`$, establish or refute the high-probability backward-error guarantee of the inverse-free RPD algorithm on arbitrary complex square pencils using $`\mathrm{polylog}(n/\varepsilon)`$ bits of precision and $`\widetilde O(n^\omega)`$ operations. Require a common pair of left and right factors for the two matrices with normwise errors at most $`\varepsilon`$. In particular, the output should represent $`(A+E,B+F)=(XD_1Y,XD_2Y)`$ with $`X,Y`$ nonsingular, $`D_1,D_2`$ diagonal, and $`\max(\|E\|_2,\|F\|_2)\le\varepsilon`$.

## Relevance

Inverting a nearly singular pencil coefficient can destroy the computational advantage of a fast generalized eigensolver.

## References and status check

Demmel, Dumitriu & Schneider (2023), §7 and Appendix B. [*Generalized Pseudospectral Shattering and Inverse-Free Matrix Pencil Diagonalization*](https://arxiv.org/abs/2306.03700).

**Editorial formulation.** Appendix B controls parts of the algorithm. A full analysis must propagate the subspace errors through every recursive split.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Additive error transport in pencil diagonalization

A proposed analysis of [Demmel, Dumitriu and Schneider, Algorithms 1–6 and Appendix B](https://arxiv.org/abs/2306.03700v5) measures every node against the same perturbed root pair $`A_0,B_0`$, with the second coefficient scaled as in Algorithm 6. For accumulated isometries $`Q_L,Q_R`$ let $`A_*=Q_L^*A_0Q_R`$ and similarly for $`B_*`$. Track separately the root residual bound $`e`$ on both $`A_0Q_R-Q_LA_*`$ and its analogue for $`B`$, and the discrepancy $`f`$ of stored data from these compressions. For child isometries $`L,R`$ the exact identity

```math
A_0Q_RR-Q_LL(L^*A_*R)
=(A_0Q_R-Q_LA_*)R+Q_L(I-LL^*)A_*R
```

shows that root residuals grow additively by local leakage. Compressing the original node data with these same isometries also increases $`f`$ by at most local arithmetic error. A root edge bound $`\sigma_{\min}(zB_0-A_0)\ge\rho`$ transfers to $`\rho-(1+|z|)e`$ by testing unit vectors, so conditioning estimates can use the root separation provided the accumulated leakage stays small.

A related estimate controls inverse-free squaring. For a coisometry $`[U,Z]`$ satisfying $`UD=ZC`$, the update $`(C,D)\mapsto(UC,ZD)`$ obeys $`UC-z^2ZD=(U\pm zZ)(C\mp zD)`$. For $`|z|=1`$ and a unit row, the two squared norms after multiplication by $`U\pm zZ`$ average to one. Thus the minimum singular value over the unit circle cannot decrease under an exact step. Approximate identities lose at most the norm of their defects.

The proposed full bound uses a shifted grid, randomized rank detection and polar corrections to turn approximate projector ranges into isometries. The additive estimate needs uniformly polynomial leakage bounds for the adaptive splits, preservation of root counts in assigned cells, and control of the assembled inverse basis. Checking these estimates, the sampling model and the cost under the stated primitives remains necessary before inferring a global finite-precision guarantee.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-22 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
