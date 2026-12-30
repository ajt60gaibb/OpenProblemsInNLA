# SP-68 — Smallest cubic obstruction to a two-sided signing

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral signing  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A minimum requires certificates over an entire finite graph census, with control of both spectral extremes. It would produce a canonical small benchmark for two-sided graph signing.

## Problem statement

Find the least order of a connected simple cubic graph for which every symmetric edge signing gives an adjacency matrix with spectral norm strictly above $`2\sqrt2`$.

## Relevance

A minimal witness would give a small reproducible stress test for signing algorithms and a finite optimality certificate.

## References and status check

Song (2026), §8, question 2. [*Bilu–Linial signing counterexamples of arbitrary girth in every degree*](https://hexagonmath.org/pdf/2612.01064v1).

A cubic obstruction is known from Xu. Song’s sampling through 40 vertices does not certify minimality. [arXiv 2609.15591](https://arxiv.org/abs/2609.15591) One must certify that all smaller simple cubic graphs admit a signing meeting the bound.

The literature check through 30 December 2026 found no complete resolution of the stated target.
