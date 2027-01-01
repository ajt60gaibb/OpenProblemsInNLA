# PF-13 — Can a size-four PSD lift have nine polygon vertices?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** PSD factorizations  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** The remaining vertex counts still admit continuous families of configurations. Deciding their feasibility would locate a sharp threshold for small planar semidefinite lifts.

## Problem statement

Does any convex polygon with at least nine vertices have a slack matrix $`M_{ij}=\mathop{\mathrm{tr}}\nolimits(B_iC_j)`$ with real $`4\times4`$ PSD factors?

## Relevance

This finite problem tests how the geometry of planar projections constrains the ranks and incidences of Gram factors.

## References and status check

Bhardwaj (2026), §8, P3. [*Rank-sensitive vertex bounds for semidefinite lifts*](https://arxiv.org/abs/2610.04498).

Constructions reach eight, and a universal size-four bound leaves only nine through twelve vertices to check. This finite cutoff is stronger here than an asymptotic growth estimate.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A restriction on a low-dimensional span of polygon factors

Following the span approach in [Bhardwaj, §§5–6](https://arxiv.org/abs/2610.04498), assume the edge factors $`B_i`$ span a four-dimensional space $`U`$ containing a rank-one edge factor, and both factor sums are positive definite. Under these extra hypotheses the note bounds the vertex count by eight.

The map $`H\mapsto(\mathrm{tr}(HC_j))_j`$ on $`U`$ has rank three by the slack rank. Its kernel is spanned by an indefinite $`D`$. For $`z\ne0`$ with $`z^\top Dz=0`$, the nonnegative vector $`(z^\top B_i z)_i`$ is in the slack column space. Normalizing by a positive combination of edge slacks equal to one gives a polygon point. Every vertex occurs this way. For $`C_j=LL^\top`$, the traceless matrix $`L^\top DL`$ has an orthonormal basis with zero diagonal by successive restriction to complements of null directions. The resulting columns decompose the vertex slacks, and extremality forces all nonzero summands to represent that vertex. If $`D`$ has rank two, its projective quadric consists of two planes. On each, normalize the denominator to the identity. Both coordinate Rayleigh quotients must be stationary at a vertex, so distinct vertices have orthogonal representatives. This gives at most three per plane.

For higher rank take $`B_i=ff^\top`$ and use the chart $`f^\top z=1`$ off this edge. A generic positive definite $`H\in U`$ separates these vertices by $`z^\top Hz`$. At smooth representatives the value is stationary since the normalized polygon map has zero derivative at an extreme point. Completing the square and diagonalizing in this three-variable chart gives objective $`\|y\|^2`$ plus a constant and constraint $`\sum_\lambda(\lambda\|y_\lambda\|^2+2b_\lambda^\top y_\lambda)+c=0`$. Off the poles, stationarity gives $`(1-t\lambda)y_\lambda=t b_\lambda`$ and

```math
c+2t\|b_0\|^2+
\sum_{\lambda\ne0,\ b_\lambda\ne0}
\frac{\|b_\lambda\|^2}{\lambda}\big((1-t\lambda)^{-2}-1\big)=0.
```

Each active nonzero eigenspace costs at most two degrees, a nonzero $`b_0`$ costs one, and each inactive nonzero eigenspace gives at most one pole value. A singular point is unique if present and cancels the leading coefficient after clearing denominators. An identically zero equation requires $`b=0,c=0`$ and yields only $`y=0`$ off the poles. Thus there are at most six values off the edge, plus its two endpoints. The unrestricted case remains open.

**Source.** [magna2645](https://github.com/magna2645) submitted the [PF-13 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
