# SP-50 — Can the second eigenvalue multiplicity admit a power saving?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Sparse spectra  
**Difficulty:** extreme  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Obtaining a uniform power saving requires restricting a whole eigenspace using only local degree information. Such a result would bound spectral degeneracy for a broad class of sparse matrices.

## Problem statement

Is there a constant $`c>0`$ such that, for every fixed $`\Delta`$, the second largest adjacency eigenvalue of every connected simple $`n`$-vertex graph of maximum degree at most $`\Delta`$ has multiplicity $`O_\Delta(n^{1-c})`$?

## Relevance

This controls the possible dimension of a repeated leading eigenspace for a sparse symmetric matrix.

## References and status check

Zhao (2024), Open Problem 10. [*Equiangular lines and eigenvalue multiplicities*](https://arxiv.org/abs/2410.20738).

**Editorial formulation.** A sublinear bound of order $`n/\log\log n`$ is known. Constructions attain order $`\sqrt{n/\log n}`$ along a subsequence. [arXiv 2109.13131](https://arxiv.org/abs/2109.13131)

The literature check through 30 December 2026 found no complete resolution of the stated target.
