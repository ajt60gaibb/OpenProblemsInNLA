# TR-53 — Intersection of tensor orbit closures

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor scaling  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The field of invariant functions is too large for naive enumeration. An efficient deterministic intersection test would bring exact equivalence questions for multidimensional data closer to the matrix case.

## Problem statement

Given two rational $`a\times b\times c`$ tensors with all dimensions variable, decide in deterministic polynomial time whether the complex Zariski closures of their $`\mathrm{SL}_a\times\mathrm{SL}_b\times\mathrm{SL}_c`$ orbits intersect.

## Relevance

This tests whether two arrays admit a common limit under volume-preserving changes of basis. Setting one input to zero gives the null-cone problem.

## References and status check

Bürgisser’s workshop problem, restated by Doğan et al. (2026), before Theorem 3. [*Fixed-Parameter Degree Bounds and Complexity of the Orbit Closure Intersection Problem for Tensors*](https://doi.org/10.4230/LIPIcs.CCC.2026.32).

Theorem 3 gives a randomized coRP algorithm for $`n\times n\times m`$ with fixed $`m`$. Both unrestricted format and a deterministic guarantee matter.

The literature check through 30 December 2026 found no complete resolution of the stated target.
