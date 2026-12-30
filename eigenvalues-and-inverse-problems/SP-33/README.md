# SP-33 — Orthogonal support after bordering a hypercube

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Orthogonality forces simultaneous compatibility between the cube blocks and all bordering vectors. A sharp threshold would characterize the minimum augmentation needed for this family of two-eigenvalue realizations.

## Problem statement

Given the $`t`$-cube graph $`Q_t`$, determine the smallest positive $`s`$ for which a real symmetric orthogonal matrix has off-diagonal support exactly $`K_s\vee Q_t`$. The join adds every cross edge between the clique and the cube.

## Relevance

It measures how many densely coupled auxiliary variables are needed to allow just two eigenvalues.

## References and status check

Abiad et al. (2023), §4.2 after Theorem 4.5. [*Bordering of Symmetric Matrices and an Application to the Minimum Number of Distinct Eigenvalues for the Join of Graphs*](https://arxiv.org/abs/2303.07949).

**Editorial formulation.** The source gives an obstruction for small cliques and existence for sufficiently large ones. Results guaranteeing realizations for all component structures are a different requirement.

The literature check through 30 December 2026 found no complete resolution of the stated target.
