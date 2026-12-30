# MI-50 — A Ky Fan refinement for a deformed commutator

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Commutators  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The two leading singular directions must absorb contributions from the entire trailing subspace. This sharpens the spectral information needed in estimates for deformed commutators.

## Problem statement

For $`q<-1`$ put $`c(q)=(1+q+\sqrt{2(1+q^2)})/2`$. For all complex square $`A,B`$ of common order at least two, is

```math
\mathrm{Re}\,\mathrm{tr}[(BA-AB)^*(BA-qAB)]\le c(q)(s_1(A)^2+s_2(A)^2)\|B\|_F^2
```

where $`s_1,s_2`$ are the two largest singular values?

## Relevance

This asks if only two singular directions control the maximal mixed quadratic form, even when the deformation reverses the sign of the second product.

## References and status check

Nicolas (2026), Open questions 2, Eq. (10.19). [Hexagon 2612.00073v1](https://hexagonmath.org/pdf/2612.00073v1).

Suzuki’s Theorem A gives the Frobenius bound for all $`q<-1`$, covering rank at most two. The stronger one-sided bound is known for structured classes. [arXiv 2612.35172](https://arxiv.org/abs/2612.35172)

The literature check through 30 December 2026 found no complete resolution of the stated target.
