# MI-47 — Largest supports stable under arbitrary block sign changes

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Block entries introduce noncommuting products into the Schatten norm. A uniform support bound would show when scalar sparsity choices remain stable for matrix-valued data.

## Problem statement

Fix $`2< p<\infty`$. Do constants $`c_p,C_p>0`$ exist such that every $`n`$ admits $`I\subseteq[n]^2`$ of size at least $`c_p n^{1+2/p}`$ for which

```math
\|[\epsilon_{ij}X_{ij}]\|_{S_p}\le C_p\|[X_{ij}]\|_{S_p}
```

for every common block size, every complex block matrix supported on $`I`$, and every sign pattern?

## Relevance

This tests whether scalar sparsity guarantees survive block discretization independently of the internal degrees of freedom.

## References and status check

Li (2026), §1 after Thm. 3, complete unconditionality question. [*Optimal selection of matrix units and idempotent Schur multipliers*](https://hexagonmath.org/pdf/2612.04486v1).

The preprint obtains optimal support order for scalar entries. Its selection argument leaves size-independent block control open.

For $`p=4`$, use an incidence matrix of a finite projective plane padded to size $`n`$, taking the order to be a power of two comparable to $`\sqrt n`$ that fits. This gives order $`n^{3/2}`$ entries and no four-cycle. In the expansion of $`\mathrm{tr}((X^*X)^2)`$ every surviving term then uses each block sign an even number of times, so the norm is unchanged. The full range of exponents remains at issue.

The literature check through 30 December 2026 found no complete resolution of the stated target.
