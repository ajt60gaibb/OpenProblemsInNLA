# SP-31 — Can every cycle spectrum be made transverse?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Inverse eigenvalues  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Repeated eigenvalues enlarge the commutant exactly where the sparsity constraints have to eliminate extra directions. A transverse realization would permit perturbative constructions on graphs containing cycles.

## Problem statement

For any real spectrum realized by a real symmetric matrix with off-diagonal support exactly the cycle $`C_n`$, can a realization $`A`$ be chosen so the only symmetric $`X`$ vanishing on the diagonal and edges with $`AX=XA`$ is zero?

## Relevance

This strong spectral property permits perturbing the sparsity graph while keeping the eigenvalues fixed.

## References and status check

Laikhuram & Lin (2025), §5, p. 19. [*Inverse eigenvalue problem for discrete Schrödinger operators of a graph*](https://arxiv.org/abs/2506.15430).

Ordinary spectral realizability on a cycle is characterized by alternating interlacing. The extra commutator condition is left open.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed construction puts each distinct eigenvalue on one Jacobi path and each repeated eigenvalue on a second path. Flipping an edge sign gives a parity constraint that allows the endpoint weights to be matched. With unrestricted real edge signs, an implicit function argument then joins the paths while preserving the spectrum and making the supported variations span all symmetric eigenspace blocks.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
