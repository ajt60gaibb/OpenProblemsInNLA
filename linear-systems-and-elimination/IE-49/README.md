# IE-49 — Backward accuracy when block GMRES columns converge at different times

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Krylov methods  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The block can become numerically singular while some columns still need many iterations. A columnwise guarantee would guide stopping and deflation for solves with several right-hand sides.

## Problem statement

For nonsingular $`A`$ and full-rank $`B`$, can block GMRES with block modified Gram–Schmidt, Householder intrablock QR and stable reduced least squares attain $`O(u)`$ normwise backward error for every right-hand side, up to polynomial dimension factors, despite early numerical rank loss in the block basis? Specify the breakdown policy and admissible conditioning, or exhibit failure under those conditions. Here $`u`$ denotes the unit roundoff.

## Relevance

A small combined residual can hide columns whose individual solves are unreliable.

## References and status check

Buttari et al., §6, block GMRES discussion around (6.19). [paper](https://www-pequan.lip6.fr/~tmary/doc/modGMRES.pdf).

**Editorial formulation.** This version specifies the orthogonalization and error criterion. The paper identifies the difficulty after the first right-hand side converges. The open issue is reiterated in [arXiv 2408.10109](https://arxiv.org/abs/2408.10109).

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed block GMRES policy continues to a square basis, using selective reorthogonalization and replacing a failed direction with a projected coordinate vector. Two block sweeps reduce the projection error to order $`u`$ up to polynomial dimension factors, allowing a separate backward error estimate for each right-hand side. The argument assumes sufficiently small $`p(n)u\kappa_2(A)`$ for a fixed polynomial $`p`$ and requires no condition bound on $`B`$. It gives a worst-case termination guarantee without a claim of early convergence.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
