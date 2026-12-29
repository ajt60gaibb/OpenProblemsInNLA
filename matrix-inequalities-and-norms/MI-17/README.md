# MI-17 — The Lih–Wang permanent inequality toward the flat matrix

**Difficulty:** extreme  
**Importance:** interesting to specialist  
**Provenance:** explicit conjecture  
**Status:** Solution claimed  
**Last checked:** 2026-12-29

**Rating rationale:** The all-order assertion is a longstanding sharp permanent inequality; its immediate implications are concentrated in stochastic-matrix permanent theory.

## Solution claim — 2026-12-29

Barry Dilouya's 27 December paper claims the Lih–Wang inequality in
every positive order. The Lean statement
`OMA.S_minc_lih_wang_permanent_convexity_inequality.main` uses real
nonnegative matrices with row and column sums one. Its coefficient
$`\alpha\in[1/2,1]`$ is the weight on the flat matrix, as in the
catalog. It covers all orders $`n\ge3`$ in the original question.
[Manuscript](https://github.com/bdilouya/lih-wang-lean/blob/487a03d2bada0999007a12ee9977d73f56daaab3/Paper.md) · [Pinned theorem](https://github.com/bdilouya/lih-wang-lean/blob/487a03d2bada0999007a12ee9977d73f56daaab3/Proof/ExactOfficial.lean).

The pinned Lean 4.33.1 project's README reports a clean build of
3,282 modules, a standard-axiom audit and selected replays. The
catalog reviewed the statement and the public summary. The full
build transcript is pending review, and the separate Lean 4.35.0 port
reached its CI time limit.
[Original record](https://github.com/bdilouya/lih-wang-lean/blob/487a03d2bada0999007a12ee9977d73f56daaab3/README.md) ·
[Port run](https://github.com/bdilouya/lih-wang-palomar/actions/runs/52211988418/job/161457874200).

## Problem statement

For every integer $`n\ge3`$, let $`A=(a_{ij})\in\mathbb R^{n\times n}`$ be doubly stochastic: $`a_{ij}\ge0`$ and every row and every column has sum one. Put $`J_n=\mathbf1\mathbf1^T/n`$, with $`\mathbf1\in\mathbb R^n`$ the all-ones vector. Is

```math
\mathop{\mathrm{per}}\nolimits\bigl(tJ_n+(1-t)A\bigr)
\le t\mathop{\mathrm{per}}\nolimits(J_n)+(1-t)\mathop{\mathrm{per}}\nolimits(A)
\qquad\text{for every }t\in[1/2,1]?
```

Here $`\mathop{\mathrm{per}}\nolimits(C)=\sum_{\sigma\in S_n}\prod_{i=1}^n c_{i,\sigma(i)}`$, so $`\mathop{\mathrm{per}}\nolimits(J_n)=n!/n^n`$. Neither symmetry nor positive semidefiniteness is assumed for $`A`$.

## Relevance

Mixing with the flat matrix is a basic averaging operation on stochastic matrices. The conjecture asks for a sharp bound on the permanent along a specified part of each such segment.

## References

1. K.-W. Lih and E. T. H. Wang, *A convexity inequality on the permanent of doubly stochastic matrices*, Congressus Numerantium 36 (1982), 189–198. Original statement and order-three result; bibliographic attribution and formulation reproduced in reference 2, §1.
2. D. K. Udayan and K. Somasundaram, *Lih Wang's and Dittert's conjectures on permanents*, Special Matrices 12 (2024), 20240006, §1, equation (3), Theorems 2.1–2.2. [Published full text](https://www.degruyterbrill.com/document/doi/10.1515/spma-2024-0006/html); [older arXiv v1](https://arxiv.org/abs/2312.00464).

## Status check — 2026-09-10

The arXiv record remains its December 2023 v1, but the May 2024 published paper has materially narrower claims than that preprint's abstract. Published Theorem 2.1 covers order four; Theorem 2.2 covers only certain order-six matrices and $`t\in[0.7836,1]`$. The general-dimensional assertion survives. Searches used `Lih Wang conjecture 2026 permanent`, `Lih-Wang permanent counterexample proof 2025 2026`, and the exact journal title. No full resolution was located. The full journal theorem statements were read; the 1982 paper was traced through their references. The failed extension to all $`t\in[0,1]`$ is a different assertion.

**Audit update (2026-09-10):** Rechecked the published Theorems 2.1–2.2, rather than substituting the broader preprint abstract, and searched for later Lih–Wang resolutions. Order four and the restricted order-six result leave the general target unresolved. This is a bounded literature check, not a proof that no solution exists.

## Literature update — 2026-11-29

Zhu and Wang's Theorem 1 proves the complete order-five case for every
real doubly stochastic matrix and all $`t\in[1/2,1]`$, with equality
exactly when $`A=J_5`$ or $`t=1`$. The paper denotes this mixing
parameter by $`\alpha`$. Its reduction to the midpoint uses Bernstein
coefficients, followed by an exhaustive Birkhoff-face analysis with
exact rational sum-of-squares certificates. The authors disclose AI
assistance, and Section 6 links the certificate inputs, reconstruction
script and verification instructions. An independent enumeration
reproduced all 489 connected support classes with at least four zeros,
including the three terminal classes, and the classification of all 7,762
one-edge deletions from the 486 nonterminal classes. An exact expansion
also reproduced the midpoint polynomial for the ten-edge terminal
class. The rational sum-of-squares certificate checks are reported by
the authors and have not been replayed for this catalog.
[Theorem 1 and Sections 5–6](https://hexagonmath.org/pdf/2611.01331v1) ·
[Certificate and verification files](https://hexagonmath.org/src/2611.01331v1/files).

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
