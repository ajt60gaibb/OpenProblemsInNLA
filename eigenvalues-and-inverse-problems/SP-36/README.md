# SP-36 — Generic Hermitian polynomial eigenstructures with signs

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix polynomials  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Real eigenvalues can carry distinct sign data through structure-preserving perturbations. Sorting the resulting bundles would clarify which degeneracies persist in Hermitian polynomial eigenproblems.

## Problem statement

For Hermitian-coefficient matrix polynomials of grade $`d>1`$ and normal rank at most $`r< n`$, classify the generic complete eigenstructures in the relative Euclidean topology, including the sign characteristics at real eigenvalues and the minimal indices.

## Relevance

Opposite sign characteristics can change how real eigenvalues leave the real axis. They do not arise in complex symmetric classification.

## References and status check

De Terán, Dmytryshyn & Dopico (2024), Table 1 and §6. [*Even grade generic skew-symmetric matrix polynomials with bounded rank*](https://gauss.uc3m.es/fdopico/papers/laa2023-2.pdf).

**Editorial formulation.** The Hermitian pencil case is studied in [arXiv 2209.10495](https://arxiv.org/abs/2209.10495). The cited survey table distinguishes higher grades.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed classification uses the minimal bases of SP-35 and predicts rank $`r`$, balanced left and right indices of common sum $`a`$, and $`D=rd-2a`$ simple finite real eigenvalues. For the ordered signs $`\sigma_j`$, a starting positive inertia $`p_0`$ must keep $`p_j=p_0+\sum_{i=1}^j\sigma_i`$ in $`[0,r]`$ and give $`p_D=p_0`$ in even grade or $`p_D=r-p_0`$ in odd grade. The note proposes sufficiency by distributing the sign changes among scalar polynomial entries, with constant two-dimensional blocks when odd grade leaves fewer than $`r`$ crossings.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
