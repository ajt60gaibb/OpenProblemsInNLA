# SP-28 — Can discrete noise regularize every eigenbasis?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Random matrices  
**Difficulty:** challenging  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Atomic perturbations can preserve exact algebraic coincidences, complicating uniform control of the eigenvectors. A positive result would support regularization using only random bits.

## Problem statement

For every fixed $`a>0`$, real $`n\times n`$ contraction $`A`$ and independent random sign matrix $`M`$, do constants $`C,c>0`$ depending only on $`a`$ guarantee that $`A+n^{-a}M/\sqrt n`$ has a complex eigenbasis of condition number at most $`n^C`$ with probability at least $`1-n^{-c}`$?

## Relevance

A sign perturbation would need only a single random bit per entry.

## References and status check

Banks et al. (2020), Problem 7.1. [*Overlaps, Eigenvalue Gaps, and Pseudospectrum under real Ginibre and Absolutely Continuous Perturbations*](https://arxiv.org/abs/2005.08930).

**Editorial formulation.** Quantified specialization of the authors’ question. A least-singular-value bound at one shift is insufficient. The sparse Gaussian model in [arXiv 2411.19926](https://arxiv.org/abs/2411.19926) still uses continuous noise.

The literature check through 30 December 2026 found no complete resolution of the stated target.
