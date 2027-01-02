# SP-35 — Generic eigenstructure of singular symmetric polynomials

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix polynomials  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Even grade obstructs the transfer of the usual odd-grade symmetric pencil argument. A classification would predict the singular structure seen under generic rank-preserving symmetric perturbations.

## Problem statement

For complex symmetric $`n\times n`$ matrix polynomials of fixed even grade $`d\ge2`$ and normal rank at most $`r< n`$, identify every generic complete eigenstructure. Give the elementary divisors, including infinity, and minimal indices of the bundles whose closures cover the rank-bounded set.

## Relevance

These are the spectral data one can expect to survive small symmetric perturbations subject to a rank bound.

## References and status check

De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

**Editorial formulation.** The symmetric odd-grade result and the even-grade skew-symmetric result use different structured linearizations. The table and conclusion leave the symmetric even-grade case.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

For even grade the proposed classification gives $`rd/2+1`$ relatively open bundles of normal rank $`r`$, indexed by $`0\le a\le rd/2`$. Both minimal-index lists have sum $`a`$ and differ by at most one between entries. Each bundle has $`rd-2a`$ distinct simple finite eigenvalues and none at infinity. The density argument factors $`P=ESE^T`$, absorbs pairs of determinant roots into the outer factors and perturbs $`E`$ to balance the dual degrees.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
