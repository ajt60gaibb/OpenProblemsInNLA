# RA-63 — Complex symmetric uniqueness from vertex deletion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix completion  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Complex symmetric factors need not satisfy the positivity properties used for real Gram matrices. Extending the deletion criterion would address identifiability beyond positive semidefinite completion.

## Problem statement

Fix $`d\ge2`$, $`n\ge d+1`$ and a symmetric observation pattern, allowing diagonal entries. After any one index is deleted, assume the Jacobian of the observed entries of $`P^\top P`$ at generic $`P\in\mathbb C^{d\times(n-1)}`$ has the full generic rank of the complete Gram map. Is every generic $`P^\top P`$ on all $`n`$ indices then uniquely determined among complex symmetric matrices of rank at most $`d`$?

## Relevance

Complex transpose factorizations cover real indefinite matrices as well as positive ones.

## References and status check

Garamvölgyi et al. (2025), §8.4, extension of Lemma 1.5(a). [*Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*](https://arxiv.org/abs/2511.00298).

The real framework version concerns real Gram representations. The authors propose complex uniqueness, where transpose is used without conjugation. This uses a different variety from the alternating-matrix conjecture.

The literature check through 30 December 2026 found no complete resolution of the stated target.
