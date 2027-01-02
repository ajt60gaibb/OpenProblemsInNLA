# SP-53 — Convergence on moving domains without nested grids

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured matrices  
**Difficulty:** hard  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The spaces and normalizing dimensions change at the same time as the sampled data. A convergence theorem would facilitate spectral comparisons of discretizations on approximate domains.

## Problem statement

Let open positive finite-volume domains in a common Euclidean space with null boundaries satisfy $`1_{\Omega_t}\to1_\Omega`$ in $`L^1`$. On the interior grids of §6 take unbounded GLT sequences $`A_{n,t},A_n`$ with symbols $`f_t,f`$ whose zero extensions converge in measure. Pad both matrices by zeros onto the union of the two grids, matching common nodes. Must

```math
\lim_{t\to\infty}\limsup_{n\to\infty}N^{-1}\#\{j:s_j(\widetilde A_{n,t}-\widetilde A_n)>\varepsilon\}=0
```

for every $`\varepsilon>0`$, where $`N`$ is the union size?

## Relevance

This would permit low-rank plus small-norm comparisons between discretizations whose mesh points enter and leave a moving domain.

## References and status check

Adriani and Schiavoni-Piazza (2026), §8(c)–(d), common-node comparison. [arXiv 2602.23879](https://arxiv.org/abs/2602.23879).

**Editorial formulation.** The authors treat fixed-domain exhaustions and ask for convergence when both domains and symbols vary. Matching the physical grid points specifies the comparison used here.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed estimate bounds the limiting fraction above $`\varepsilon`$ by the sum of two terms divided by the union volume. The first is twice the volume of the symmetric difference of the domains, from the rank cost of omitting unmatched rows and columns. The second is the phase-space measure on the intersection where $`|f_t-f|\ge\varepsilon`$, obtained by applying Adriani and Schiavoni-Piazza’s restriction theorem on bounded subsets with common physical nodes.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
