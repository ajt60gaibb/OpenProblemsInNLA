# AI-05 — Do CG iterates form a disk?

<!-- navigation -->
[AI-generated conjectures](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex) · [Repository home](../../README.md)
<!-- /navigation -->

**Status:** AI-generated proposal (unverified)

**Last checked:** 2026-12-30

<!-- navigation -->
> ChatGPT generated this conjecture. Its novelty and open status need independent review. The references provide background. The literature catalog and its counts exclude this proposal.
<!-- /navigation -->

## Why it matters

A grid stencil can propagate information only one edge per step, so after $`k`$ steps the support lies in a diamond. That bound tells a domain decomposition code little about how far the *important* part of the response has traveled. The conjecture would let the code predict, from a small tridiagonal matrix, what fraction of the iterate it loses by discarding distant grid points. It even predicts that about 84% of the squared norm away from the source lies inside half the proposed radius.

## Proposed problem

Draw one family of independent weights on the undirected nearest-neighbor edges of $`\mathbb Z^2`$, each equal to 1 or 2 with probability $`1/2`$ each. In the box $`[-2k,2k]^2\cap\mathbb Z^2`$, use the weighted Laplacian $`(Lv)(z)=\sum_{y\sim z}c_{\{z,y\}}(v(z)-v(y))`$ with zero exterior values. Starting from zero, take $`k`$ ordinary CG steps for $`Lx=\delta_0`$. Extend $`x_k`$ by zero outside the box. Let $`T_k`$ be the Lanczos tridiagonal for the same start. Define $`a=\sqrt2`$ and

```math
R_k=2\sqrt{a\,\mathop{\mathrm{tr}}\nolimits(T_k^{-1})},\qquad
g_R(z)=\frac{\max\{0,\log(R/\Vert z\Vert_2)\}}{2\pi a},\quad z\ne0 .
```

**Conjecture.** Almost surely, as $`k\to\infty`$,

```math
\frac{\Vert x_k-g_{R_k}\Vert_{\ell^2(\mathbb Z^2\setminus\{0\})}}
{\Vert g_{R_k}\Vert_{\ell^2(\mathbb Z^2\setminus\{0\})}}\longrightarrow0.
```

## Why the radius comes from Lanczos

The CG residual polynomial is $`p_k(t)=\det(I-tT_k^{-1})`$. Put $`q_{k-1}(t)=(1-p_k(t))/t`$, so $`x_k=q_{k-1}(L)\delta_0`$. No power in this polynomial reaches the boundary. The entries of each positive power of $`L`$ applied to the point source therefore sum to zero. It follows that

```math
\sum_z x_k(z)=q_{k-1}(0)=-p_k'(0)=\mathop{\mathrm{tr}}\nolimits(T_k^{-1}).
```

Matching this sum to the continuum disk integral fixes the radius without a fitted speed or amplitude. The bound $`\lVert L\rVert_2\le16`$ implies $`\mathop{\mathrm{tr}}\nolimits(T_k^{-1})\ge k/16`$, so the denominator of the proposed relative error is eventually positive.

## Evidence and obstacles

Across 20 random grids, the median relative error fell from 4.29% at 32 steps to 0.42% at 512 steps. A proof would have to connect low-frequency homogenization to the polynomials that CG chooses using the same random conductances.

## A first test

Start with constant conductances and the matching continuum diffusivity. Does Fourier analysis of the CG residual polynomial give the same truncated logarithm?

## Related work

See [Gloria, Appendix A](https://doi.org/10.1051/m2an/2011018) and [Berthier and Li](https://arxiv.org/abs/2202.10742).

<!-- navigation -->
[← AI-04](../AI-04/README.md) · [All AI-generated conjectures](../README.md) · [AI-06 →](../AI-06/README.md)
<!-- /navigation -->
