# TR-45 — Minimax loading estimation below the initialization threshold

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Statistical tensors  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A weak spike can carry enough information for estimation while failing to separate in a spectral initializer. Bridging this gap would affect noisy tensor factorization and latent-variable inference.

## Problem statement

Observe $`\lambda\sum_{r=1}^R\bigotimes_{j=1}^d u_{jr}`$ plus iid $`N(0,\sigma^2)`$ entries, with $`R\ge2,d\ge3`$ fixed and the $`R`$ vectors in each mode orthonormal in $`\mathbb R^p`$. For $`\sqrt p\ll\lambda/\sigma\ll p^{d/4}`$, can a polynomial-time estimator attain $`O(\sigma\sqrt p/\lambda)`$ maximum sine-angle error after common permutation with high probability uniformly over loadings?

## Relevance

A positive result could give alternating least squares a reliable starting point at lower signal levels.

## References and status check

Tang, Chhor, Klopp and Zhang (2025), Remarks 10–11, balanced formulation. [*Revisit CP Tensor Decomposition: Statistical Optimality and Fast Convergence*](https://arxiv.org/abs/2505.23046).

**Editorial formulation.** Their local analysis attains the rate with a good initializer. Their polynomial-time warm start requires signal of order $`\sigma p^{d/4}`$ in this regime.

The literature check through 30 December 2026 found no complete resolution of the stated target.
