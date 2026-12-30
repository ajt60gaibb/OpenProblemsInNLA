# IE-53 — Spectral support of a four-step restarted cycle

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Anderson acceleration  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Candidate eigenvalues must satisfy a quartic constraint and nonlinear consistency conditions on the starting spectral weights. These conditions determine the possible periodic modes of a restarted solver.

## Problem statement

For a nonsingular real symmetric $`A`$, set $`F(v)=(I-A)(I-\alpha(v)A)v`$, $`\alpha(v)=v^\top Av/\|Av\|_2^2`$. Can $`F(F(v))=\lambda v`$ with $`v\ne0`$, $`\lambda\ne0`$ occur when $`v`$ has components in three or four distinct eigenspaces of $`A`$? Characterize the attainable $`\lambda`$ for a given spectrum in those cases.

## Relevance

Such cycles determine which modes can survive successive restarts of memory-one Anderson acceleration.

## References and status check

He (2025), §2.3 following Thm. 2.19 in the preprint, four-step eigenproblem (2.23). [*The worst-case root-convergence factor of GMRES(1)*](https://arxiv.org/abs/2501.10248).

The quartic constraint permits at most four spectral components. Two-component eigenpairs are characterized. This question concerns periodic directions, distinct from the one-cycle norm in [IE-18](../../linear-systems-and-elimination/IE-18/README.md). Later versions renumber the result as Thm. 2.32.

The literature check through 30 December 2026 found no complete resolution of the stated target.
