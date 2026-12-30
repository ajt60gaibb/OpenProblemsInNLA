# SP-63 — Does shifting an edge sample by half a mesh change the limiting spectrum?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Locally Toeplitz spectra  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Tiny edge perturbations can be magnified by nonorthogonal eigenvectors. This explicit pair tests whether a change of sampling convention can alter the limiting spectral measure.

## Problem statement

Set $`b(x)=(-4+i)-2x-(3+i)x^2-(3+2i)x^3`$ and $`c(x)=(-4-2i)+(5+5i)x-(4+3i)x^2+(4+5i)x^3`$. For $`t=0,1/2`$ form the symmetric tridiagonal with diagonal $`b(j/N)`$ for $`0\le j< N`$ and both entries on edge $`(j,j+1)`$ equal to $`c((j+t)/N)`$. Does the bounded-Lipschitz distance between the normalized eigenvalue measures tend to zero?

## Relevance

This tests whether two consistent discretization rules can predict different spectral distributions for the same nonnormal model.

## References and status check

Shapiro (2026), §1 after Theorem 1.3, Example (c). [*The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential*](https://arxiv.org/abs/2611.09301).

**Editorial formulation.** The two sequences have the same frozen local spectra. The paper observes visible finite-size differences and asks about invariance to such sampling changes. A norm difference of order $`1/N`$ alone is insufficient here.

The literature check through 30 December 2026 found no complete resolution of the stated target.
