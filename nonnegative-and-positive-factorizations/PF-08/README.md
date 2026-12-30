# PF-08 — Approximating PSD rank within a constant

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Hardness of recognizing one rank threshold leaves open the gap between two separated thresholds. A constant factor would make lift size estimable across a wide range of optimization problems.

## Problem statement

For arbitrary rational nonnegative $`M`$, can one compute $`s`$ in polynomial time with

```math
\mathrm{rank}_{\mathrm{psd}}M\le s\le C\mathrm{rank}_{\mathrm{psd}}M
```

for an absolute $`C`$? Rank is the minimum real PSD factor size in $`M_{ij}=\mathop{\mathrm{tr}}\nolimits(B_iC_j)`$.

## Relevance

A rough estimate of the smallest semidefinite lift may be useful even when its exact size is inaccessible.

## References and status check

Fawzi et al. (2015), Problem 9.7. [*Positive semidefinite rank*](https://arxiv.org/abs/1407.4095).

**Editorial formulation.** Exact variable-rank computation is equivalent to real feasibility in [DOI 10.1137/16M1080616](https://doi.org/10.1137/16M1080616). An approximation to the entries of $`M`$ would answer a different question.

The literature check through 30 December 2026 found no complete resolution of the stated target.
