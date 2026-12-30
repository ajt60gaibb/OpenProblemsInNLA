# RA-64 — Short exact certificates for Euclidean distance completion

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Distance matrices  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A short witness must certify feasibility even when the corresponding semidefinite constraints have no interior. This connects numerical distance reconstruction with exact complexity questions for convex feasibility.

## Problem statement

With rational nonnegative squared distances in a symmetric hollow partial matrix, is deciding existence of any Euclidean realization in unrestricted dimension in NP in the binary Turing model?

## Relevance

A polynomial certificate would bridge exact feasibility and approximation in a basic semidefinite completion problem.

## References and status check

Fomin et al. (2026), p. 8, EDM completion discussion. [*Algorithms for Euclidean Distance Matrix Completion: Exploiting Proximity to Triviality*](https://arxiv.org/abs/2603.19447).

The SDP formulation yields approximation methods. The question concerns exact feasibility with no prescribed embedding dimension.

The literature check through 30 December 2026 found no complete resolution of the stated target.
