# FR-21 — Asymptotically flat real circulant orthogonal matrices

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Orthogonal transforms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Exact cyclic orthogonality constrains all Fourier phases simultaneously. Obtaining near-uniform magnitudes in every order would yield fast, uniformly spreading real transforms.

## Problem statement

For every sufficiently large $`n`$, can one choose real circulant orthogonal $`Q_n`$ such that $`\max_{ij}|\sqrt n\,|(Q_n)_{ij}|-1|\to0`$ as $`n\to\infty`$?

## Relevance

Circulant structure would give a fast Fourier implementation of an orthogonal transform spreading each coordinate nearly uniformly.

## References and status check

Jaming and Matolcsi (2015), Problem 1.4. [*On the existence of flat orthogonal matrices*](https://arxiv.org/abs/1505.03668).

**Editorial formulation.** Special arithmetic sequences of orders work. The later construction for unrestricted orthogonal matrices does not impose cyclic symmetry. [arXiv 2511.14653](https://arxiv.org/abs/2511.14653)

Propositions 3.1 and 3.2 cover prime orders, and Corollary 3.3(ii) covers certain composite orders. The challenge is a construction or obstruction for unrestricted sequences of orders.

The literature check through 30 December 2026 found no complete resolution of the stated target.
