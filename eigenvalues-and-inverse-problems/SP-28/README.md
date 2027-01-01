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

## A sufficient concentration estimate for eigenvector conditioning

The proposed reduction needs a uniform small-ball estimate for one or two deleted rows. Write $`H=n^{a+1/2}A+M`$ and fix $`D>a+6`$. For $`Y=H-zI`$, $`|z|\le2n^{D-2}`$, and a set $`S`$ of $`\ell=1,2`$ rows, choose a unit null vector $`v`$ of the remaining rows using only those rows. Suppose that for each fixed positive integer $`j`$, except on an event of exponentially small probability, fresh independent signs satisfy

```math
\sup_w\Pr\left(\left|\sum_i\varepsilon_i v_i-w\right|\le n^{-j}\right)
\le n^{C_0-j-\theta j\,\mathbf{1}_{\{|\mathrm{Im}\,z|\ge n^{-\theta j}\}}},
```

with $`C_0,\theta>0`$ independent of $`j`$. This is the unproved hypothesis.

If $`\sigma_{n-\ell+1}(Y)\le n^{-j-2}`$ in decreasing order, Cauchy–Binet applied to the last $`\ell`$ left singular vectors selects rows $`S`$ whose square restriction has least singular value at least $`1/n`$. Thus $`\|Y_Sv\|\le n^{-j-1}`$. Union bound over possible $`S`$, conditioning on the other rows for each fixed choice. A grid of mesh $`n^{-k}`$ saves a factor $`O(n^{-\min(k,\theta j)})`$ from the count near the real line or the probability away from it. The failure bound, up to exponentially small terms, is

```math
O\left(n^{2D+\ell+\ell C_0+2k-\ell j-\min(k,\theta j)}\right).
```

First take $`(\ell,k,j)=(2,m,m-3)`$ for large $`m`$. Lipschitz continuity then gives $`\sigma_{n-1}(H-\lambda I)\ge n^{-m}`$ at every eigenvalue. Next take $`(1,b,2b-m-4)`$ with $`b`$ much larger. This gives $`\sigma_n(Y)>n^{-2b+m+2}`$ on the finer grid. If unit left and right eigenvectors $`w,x`$ have $`|w^*x|\le n^{-b}`$, solve $`(H-\lambda I)u=x-w(w^*x)`$ with $`u\perp x`$, so $`\|u\|\le n^m`$. At the nearest grid point $`x+(z-\lambda)u`$ has norm at least one and residual at most $`n^{-2b}+n^{m-2b}`$, a contradiction. This also rules out a defective eigenvalue. Bounding the dual rows gives condition number at most $`n^{b+1}`$ for sufficiently large $`n`$, conditional on the small-ball estimate.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-28 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
