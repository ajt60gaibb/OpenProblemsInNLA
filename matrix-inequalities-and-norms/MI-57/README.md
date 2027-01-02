# MI-57 — How large a block gives relative accuracy for a Schur norm?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Schatten norms  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A convergence rate must apply uniformly to symbols with widely different extremizing blocks. It would specify the matrix dimensions needed to approximate completely bounded multiplier norms.

## Problem statement

For $`1< p<\infty`$, $`p\ne2`$, let $`\nu_m(A)`$ be the induced Schatten-$`p`$ norm of $`[X_{ij}]\mapsto[a_{ij}X_{ij}]`$ with $`m\times m`$ blocks. Determine the sharp growth in $`n`$ and $`0<\varepsilon<1`$ of the least $`m`$ with $`\nu_m(A)\ge(1-\varepsilon)\sup_j\nu_j(A)`$ uniformly over complex order-$`n`$ symbols $`A`$.

## Relevance

This gives a stopping rule with certified tolerance even when no block size attains the limiting norm.

## References and status check

Arhancet (2026), Question 9.5. [Hexagon 2612.00960v1](https://hexagonmath.org/pdf/2612.00960v1).

Compactness gives finiteness. The separation examples give qualitative lower bounds without an explicit dependence on the requested tolerance. Exact attainment at a finite block size is a different question.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## From near attainment to a dimension bound for games

Fixed tolerance and shrinking tolerance are linked by tensor powers. Write $`\nu_*(A)=\sup_m\nu_m(A)`$ and $`m_p(n,\varepsilon)`$ for the uniform level in the question. For an order-$`n`$ symbol $`A`$ and an integer $`j\ge1`$,

```math
\nu_m(A^{\otimes j})\le\nu_{n^{j-1}m}(A)^j,\qquad
\nu_*(A^{\otimes j})=\nu_*(A)^j.
```

The first bound applies the multiplier one tensor coordinate at a time, treating all other coordinates as block indices. Tensor products of near-optimal inputs give the reverse bound for the supremum. Consequently, for any fixed $`0<\varepsilon_0<1`$,

```math
m_p(n,\varepsilon)\le n^{j-1}m_p(n^j,\varepsilon_0)
\quad\text{if}\quad j\ge-\log(1-\varepsilon_0)/\varepsilon.
```

Indeed $`(1-\varepsilon_0)^{1/j}\ge1-\varepsilon`$. Thus any computable bound at a fixed tolerance would also bound inverse-polynomial tolerances, albeit at much larger orders.

The note proposes combining this observation with [MI-48](../MI-48/README.md) and [Ji, Natarajan, Vidick, Wright and Yuen, Theorem 12.6](https://arxiv.org/pdf/2001.04383). That theorem supplies finite perfect strategies in the halting case and value at most one half otherwise. The proposed noncomputability conclusion requires a quantitative transfer from near-maximizing blocks to low-loss strategies, including inverse-polynomial control of the perturbation and loss constants and compatibility with the synchronous game encoding. Those steps require further verification.

**Source.** [magna2645](https://github.com/magna2645) submitted the [MI-57 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
