# SP-37 — Reciprocal eigenstructure under a rank constraint

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix polynomials  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Reciprocal pairing degenerates at the fixed points of inversion. Treating those points together with singular blocks would clarify generic behavior in palindromic eigenvalue computations.

## Problem statement

For complex square grade-$`d`$ polynomials satisfying $`P(\lambda)=\lambda^dP(1/\lambda)^T`$ and normal rank at most $`r< n`$, determine the generic bundles for $`d\ge2`$, including forced elementary divisors at reciprocal fixed points and the minimal indices.

## Relevance

A structured solver needs to distinguish forced reciprocal degeneracies from accidental ones.

## References and status check

De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

**Editorial formulation.** The pencil result and unstructured polynomial classification leave the polynomial reversal constraint. Related alternating forms are counted together here.

The literature check through 30 December 2026 found no complete resolution of the stated target.
