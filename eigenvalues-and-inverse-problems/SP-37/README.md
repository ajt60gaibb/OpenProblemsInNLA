# SP-37 — Reciprocal eigenstructure under a rank constraint

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix polynomials  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Reciprocal pairing degenerates at the fixed points of inversion. Treating those points together with singular blocks would clarify generic behavior in palindromic eigenvalue computations.

## Problem statement

For complex square grade-$`d`$ polynomials satisfying $`P(\lambda)=\lambda^dP(1/\lambda)^T`$ and normal rank at most $`r< n`$, determine the generic bundles for $`d\ge2`$, including forced elementary divisors at reciprocal fixed points and the minimal indices.

## Relevance

A structured solver needs to distinguish forced reciprocal degeneracies from accidental ones.

## References and status check

De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

**Editorial formulation.** The pencil result and unstructured polynomial classification leave the polynomial reversal constraint. Related alternating forms are counted together here.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed generic bundle has rank $`r`$ and balanced left and right minimal indices, each list summing to $`\lfloor rd/2\rfloor`$. Its only elementary divisor is $`z+1`$ when $`rd`$ is odd, and there are none when $`rd`$ is even. The argument adapts the SP-35 factorization to absorb reciprocal root pairs into the outer factors, using the determinant reversal identity to track the multiplicities at $`\pm1`$.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
