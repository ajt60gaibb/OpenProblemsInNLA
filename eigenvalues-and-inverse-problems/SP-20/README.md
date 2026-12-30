# SP-20 — Bidiagonal SVD in linear work per triple

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Tight singular clusters can force costly reorthogonalization on both sides. A uniform linear cost per triple would make the bidiagonal stage competitive for small and large selections alike.

## Problem statement

For every upper bidiagonal $`B`$ of order $`n`$, for any prescribed $`k`$ singular-value indices compute the corresponding singular triples with unit vectors and nonnegative values in $`O(kn)`$ operations, satisfying $`\|Bv_i-\sigma_i u_i\|_2=O(nu\|B\|_2)`$ and $`|v_i^*v_j|,|u_i^*u_j|=O(nu)`$ for $`i\ne j`$, with $`u`$ unit roundoff.

## Relevance

Both singular-vector families must stay orthogonal even for tightly clustered values.

**Possible first step.** Test tightly clustered singular values. Monitor both orthogonality defects independently of the residual.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 3.8. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

A later MRRR implementation reports substantial empirical progress and difficult clusters. A uniform guarantee remains the target. See [arXiv 2610.30227](https://arxiv.org/abs/2610.30227). The displayed residual is the one in Problem 3.8. Requiring the adjoint residual as well would strengthen the statement.

The literature check through 30 December 2026 found no complete resolution of the stated target.
