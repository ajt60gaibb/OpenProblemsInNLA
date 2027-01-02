# SP-16 — Random-start Ritz conditioning for normal matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Eigenvalue computation  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** A random start generates highly dependent Krylov columns even for diagonal input. Controlling the projected eigenbasis would give a stability guarantee for Ritz computations across a broad spectral class.

## Problem statement

For every normal $`A\in\mathbb C^{n\times n}`$ and a uniform complex unit starting vector $`b`$, let $`Q`$ orthonormally span $`\mathcal K_k(A,b)`$ before breakdown. Is the minimum condition number of a diagonalizing eigenbasis of $`Q^*AQ`$ at most $`Cn^c`$ with probability at least $`0.99`$, for universal $`c,C`$?

## Relevance

This would quantify when a small projected residual gives trustworthy eigenvalue information in Arnoldi.

**Possible first step.** Start with diagonal matrices whose eigenvalues lie on two concentric circles. The cyclic shift covers a single special configuration.

## References and status check

Amsel et al. (2026), Simons workshop, Problem 3.5. [*Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*](https://arxiv.org/abs/2602.05394).

The v3 update singles out normal inputs after a badly conditioned nonnormal obstruction. The repository’s [IE-10](../../eigenvalues-and-inverse-problems/IE-10/README.md) has a solution for the cyclic shift. A general normal matrix can have eigenvalues anywhere in the plane. Randomizing the projection changes the algorithm, as in [arXiv 2604.01037](https://arxiv.org/abs/2604.01037).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed counterexample uses diagonal matrices of order $`n=O(t^{14})`$ and Krylov dimension $`4(t+1)^2+t`$. It places closely spaced eigenvalue pairs on concentric rings and repeats each eigenvalue so that a random start reproduces prescribed spectral weights with high probability. A large spectral projection in the limiting compression would force every eigenbasis to have condition number above $`e^{2t}`$ with probability $`1-O(t^{-4})`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
