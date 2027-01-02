# SP-58 — Does an operator-valued local symbol determine a constant determinant correction?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured determinants  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** One must control finite-section boundary terms uniformly as the internal operator dimension grows. The constant would extend local determinant asymptotics to coupled infinite-dimensional degrees of freedom.

## Problem statement

Let $`F(x,t)=\sum_{|j|\le b}F_j(x)e^{ijt}`$ have trace-class coefficients smooth in trace norm on $`[0,1]`$ acting on a separable Hilbert space. Put $`K_n=[F_{i-j}((i+j)/(2n))]_{i,j=0}^{n-1}`$. Assume $`I+F`$ and $`I+K_n`$ are Hermitian uniformly bounded below by $`\delta I>0`$. Find the limit, or show failure of convergence, of

```math
\log\det_F(I+K_n)-\frac{n}{2\pi}\int_0^1\int_{-\pi}^{\pi}\log\det_F(I+F(x,t))\,dt\,dx,
```

using Fredholm determinants.

## Relevance

This asks for a boundary correction that survives removal of an internal discretization in each block.

## References and status check

Serra-Capizzano (2025), RP 5, operator-valued specialization of the strong limit problem of Bourget et al. [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544).

**Editorial formulation.** The extension to operator-valued local symbols is a proposed program. A scalar finite-band strong limit is a starting point. [arXiv 1610.00084](https://arxiv.org/abs/1610.00084)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Research note — 1 January 2027

The proposed limit is a series over closed paths with steps bounded by the bandwidth. At each path length, omitted boundary sites give two endpoint terms and the midpoint sampling contributes an integral of ordered products with one differentiated factor. Subtracting the scalar identity term before tracing and using uniform positivity give a summable estimate after grouping by path length.

[Full argument](research-note.md) submitted by [magna2645](https://github.com/magna2645) in [#561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561). The contributor credits ChatGPT 6.3 Astra with the research. The argument awaits independent review.
