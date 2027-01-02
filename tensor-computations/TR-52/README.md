# TR-52 — Recovering four-way factors near the matricization limit

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor decomposition  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Near saturation, a large matrix subspace contains the desired factors with little codimension to constrain them. Recovery here would increase the density of components accessible to polynomial-time algorithms.

## Problem statement

For each fixed $`0<\epsilon<1`$, can one recover all summands of a generic real order-four side-$`n`$ tensor of CP rank $`r=\lfloor(1-\epsilon)n^2\rfloor`$ in polynomial time in the exact linear algebra model? The factors in all four modes are independently generic in the Zariski sense.

## Relevance

Reshaping into an $`n^2\times n^2`$ matrix reveals the rank but leaves the choice of rank-one generators of its column and row spaces unresolved.

## References and status check

Kothari, Moitra and Wein (2024), §2.4, third bullet. [*Overcomplete Tensor Decomposition via Koszul-Young Flattenings*](https://arxiv.org/abs/2411.14344).

Dastidar, Weicht and Wein raise the generic guarantee to roughly $`n^2/2`$. Even the conjectured threshold for their subspace algorithm stops near $`n^2/\sqrt2`$. [arXiv 2504.17947](https://arxiv.org/abs/2504.17947)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The note proposes deterministic recovery in $`n^{O_\epsilon(1)}`$ exact operations for fixed $`\epsilon>0`$ and sufficiently large $`n`$. A block specialization is used to show that the separately symmetric part of a bounded tensor power of the flattening column space has dimension exactly $`r`$. Contractions then reduce recovery to simultaneous diagonalization. The note also gives a small-size obstruction for $`n=2`$ and $`\epsilon=1/4`$, where the rank-three parametrization has positive-dimensional generic fibers.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
