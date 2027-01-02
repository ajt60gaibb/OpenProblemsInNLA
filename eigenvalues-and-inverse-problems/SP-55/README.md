# SP-55 — Suppressing high-frequency outliers with variable diffusion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spline discretizations  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Modifying boundary modes also changes approximation properties of the discretization. A simultaneous guarantee would improve reliability of high-frequency eigenvalues in variable-coefficient spline calculations.

## Problem statement

On the unit square with homogeneous Dirichlet data, take a smooth symmetric uniformly elliptic diffusion tensor $`A(x)`$ and tensor-product uniform maximum-continuity splines of fixed degree $`p\ge3`$ and mesh width $`h`$. Can one modify only a fixed number of boundary layers of basis functions, independently of $`h`$, so that every eigenvalue of $`h^2K_hv=\lambda M_hv`$ lies within $`o(1)`$ of the essential range of the interior stiffness-to-mass symbol, retaining order $`p`$ energy-norm accuracy for smooth solutions? Here $`K_h,M_h`$ are the Galerkin stiffness and mass matrices in a basis of the modified space. Merely changing basis within the same space leaves the pencil spectrum invariant.

## Relevance

Isolated high frequencies can dictate stable time steps even if their fraction tends to zero. Here $`K_h,M_h`$ are the Galerkin stiffness and mass matrices.

## References and status check

Serra-Capizzano (2025), RP 6, and Lamsahel et al. (2025), §5, tensor-coefficient formulation. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

**Editorial formulation.** Special spline subspaces remove the outliers of Laplace discretizations. Handling mixed derivatives and preserving approximation at the boundary are additional constraints. [arXiv 2505.01487](https://arxiv.org/abs/2505.01487)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed modification merges a sufficiently large fixed number of cells at each end of each coordinate interval by deleting boundary knots. A local extension and a frozen-coefficient estimate bound the largest scaled eigenvalue by the interior symbol maximum plus $`O(\sqrt h)`$, including mixed diffusion terms. A spline quasi-interpolant preserving the homogeneous boundary data gives the proposed $`O(h^p)`$ energy error for smooth solutions.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
