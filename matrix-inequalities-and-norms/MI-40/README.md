# MI-40 — The exact real Grothendieck constant

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix norms  
**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Closing the gap requires matching the worst possible vector construction with a rounding argument in all dimensions. The optimum controls approximation guarantees across operator theory, optimization and theoretical computer science.

## Problem statement

Determine the least $`K`$ such that for every real rectangular $`A`$, the maximum of $`|\sum_{ij}a_{ij}\langle u_i,v_j\rangle|`$ over real unit vectors of arbitrary common dimension is at most $`K`$ times its maximum over scalar signs.

## Relevance

This is the sharp worst-case loss in replacing an induced $`\ell_\infty`$-to-$`\ell_1`$ norm computation by a semidefinite program.

## References and status check

Saha et al. (2026), abstract and main bounds. [arXiv 2608.11158](https://arxiv.org/abs/2608.11158).

The paper reports a lower bound $`6\pi/11`$ and an upper bound below Krivine’s value. Subsequent numerical bounds still leave a gap. [arXiv 2609.20074](https://arxiv.org/abs/2609.20074)

The literature check through 30 December 2026 found no complete resolution of the stated target.
