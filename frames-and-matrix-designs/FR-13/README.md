# FR-13 — Which circulant fourth-root Hadamards exist?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix designs  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Exact periodic autocorrelation imposes arithmetic constraints that must hold across many prime factors at once. The classification would delimit a basic family of flat, fast unitary transforms.

## Problem statement

Must a circulant $`n\times n`$ matrix $`H`$ with entries in $`\{1,-1,i,-i\}`$ and $`HH^*=nI`$ have $`n\in\{1,2,4,8,16\}`$?

## Relevance

This asks when a four-phase cyclic convolution can have a perfectly flat singular spectrum.

## References and status check

Kline (2026), opening conjecture and Cor. 8.9. [*Circulant Butson Hadamard matrices BH(n,4) with few odd prime factors*](https://hexagonmath.org/pdf/2612.07921v1).

The preprint excludes all other lengths through $`10^7`$ and all lengths with at most one distinct odd prime factor. The real circulant problem has a different alphabet.

The unresolved candidate lengths must exceed the reported search range and have at least two distinct odd prime factors.

The literature check through 30 December 2026 found no complete resolution of the stated target.
