# RA-55 — Optimal support in randomized logarithmic space

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Spectral sparsification  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** Eliminating the final logarithm in support may require coordinating many edge choices without retaining the partial sparsifier. This tests how far low-memory implementations can match unrestricted spectral algorithms.

## Problem statement

For simple undirected graphs on $`n`$ vertices and $`0<\varepsilon<1/2`$ with logarithmic-bit encoding, can a randomized algorithm using $`\widetilde O(\log n)`$ work bits and a write-only output produce a $`1\pm\varepsilon`$ Laplacian sparsifier with $`O(n/\varepsilon^2)`$ edges with probability at least $`2/3`$?

## Relevance

Support optimality and auxiliary memory constrain different parts of an implementation.

## References and status check

Doron et al. (2020), discussion of optimal sparsity. [*Spectral Sparsification via Bounded-Independence Sampling*](https://arxiv.org/abs/2002.11237).

**Editorial formulation.** Effective-resistance sampling incurs an extra logarithm in support. The catalytic model of [arXiv 2608.21594](https://arxiv.org/abs/2608.21594) also retains this logarithm and permits additional restored memory.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Optimal support with polylogarithmic workspace

The proposed algorithm uses $`(\log n)^{O(1)}`$ work bits and quasipolynomial time. With $`m`$ current edges, put $`C=L+P`$ for the kernel projector $`P`$ of $`L`$ and $`A_i=w_i C^{-1/2}b_i b_i^\top C^{-1/2}`$. Choose a power of two $`\sigma`$ with $`64n/m\le\sigma^2<256n/m`$. Since $`\sum_i A_i=I-P`$, at most $`m/64`$ edges have trace above $`\sigma^2`$. Freeze those edges. On the remainder $`M_i=A_i/\sigma`$ satisfies $`\sum_i M_i^2\preceq I`$ by rank one.

For $`R=\lceil\log_2(2n)\rceil`$ and $`X=\sum_i z_i M_i`$, the proposed barrier uses $`B_\pm=(uI\mp X)^{-1}`$ and

```math
\Phi=\frac1n\sum_{\pm}\sum_{j=1}^R(j+1)^5\mathrm{tr}(B_\pm^j),
\qquad \Psi=\Phi-\|z\|^2/m .
```

Start at $`z=0,u=1024`$. Try sign increments of size $`\delta=2^{-30}R^{-6}`$ on unsaturated, unfrozen coordinates passing $`\mathrm{tr}(M_iB_\pm^l)\le\sigma/(l+1)^2`$ for $`1\le l\le R`$, raising $`u`$ by $`256\delta^2`$. The local tests control the expected quadratic coefficient because $`\mathrm{tr}(B^lM_i B^kM_i)=\mathrm{tr}(M_iB^l)\mathrm{tr}(M_iB^k)`$. The notes use $`2R`$-wise independent signs for a trace moment estimate and average the two orientations to cancel linear terms.

If $`\Psi`$ decreases by $`\delta^2/4`$ per step with positive barriers until half the coordinates saturate, $`\Psi\ge-1`$ bounds the step count by $`8/\delta^2`$ and $`u\le3072`$. Flipping signs globally then deletes at least a quarter of the edges under reweighting by $`1+z_i`$, with relative error at most $`3072\sigma`$. These errors sum geometrically backwards until $`m=O(n/\varepsilon^2)`$. The proposed implementation keeps successful seeds and orientations and recursively recomputes each weight for the output scan. The barrier decrease and circuit-space estimates need audit. A stricter workspace bound $`O(\log n\,(\log\log n)^{O(1)})`$ does not follow from a polylogarithmic bound alone.

**Source.** [magna2645](https://github.com/magna2645) submitted the [RA-55 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
