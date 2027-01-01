# FR-24 — Are six phase masks enough in four dimensions?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Unitary synthesis  
**Difficulty:** hard  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** A parameter count can miss exceptional unitaries, so six masks require either global coverage or a certified obstruction. A decision would settle a concrete depth question for optical matrix multiplication.

## Problem statement

Let $`F`$ be the normalized four-point Fourier matrix. Can every $`U\in U(4)`$ be written exactly as $`D_1 F D_2 F D_3 F D_4 F D_5 F D_6`$ for diagonal unitaries $`D_j`$?

## Relevance

The answer fixes the minimum depth of a four-channel optical circuit with a fixed Fourier mixer. The dimension is fixed, so a negative answer could take the form of one certified unreachable unitary.

**Possible first step.** Study where the phase-to-unitary map loses rank. Local surjectivity by itself cannot guarantee coverage of every target.

## References and status check

Álvarez-Vizoso and Barral (2025, revised 2026), after Eq. (6). [*Universality of Layered Programmable Decompositions by Fourier Absorption*](https://arxiv.org/abs/2510.19397).

A transposition cannot be realized with five masks, even approximately to arbitrary accuracy. The paper cites a universal seven-mask construction.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## An obstruction for a two-periodic phase mask

A restriction on either interior mask can be detected from the target. Index modulo four, put $`Se_j=e_{j+1}`$, $`Q=\mathrm{diag}(1,-1,1,-1)`$ and $`H=U^*QU`$. If $`D_2=\mathrm{diag}(u,v,u,v)`$, each $`|H_{j-1,j}|`$ is bounded by the sum of the other three such moduli.

Indeed, writing $`\mathcal A`$ for diagonal unitaries and $`\mathcal B=F\mathcal AF^*`$ for circulant unitaries, the product lies in $`\mathcal A\mathcal B\mathcal A\mathcal B\mathcal A\mathcal BF`$ because $`F^2`$ reverses the indices. The first circulant is in the span of $`I,S^2`$, so the first three factors commute with $`Q`$. Using $`\mathcal BF=F\mathcal A`$ and $`F^*QF=S^2`$ gives

```math
H=D^*CD_0S^2D_0^*C^*D,\qquad D,D_0\in\mathcal A,\quad C\in\mathcal B.
```

Now $`\mathrm{tr}(SDHD^*)=0`$ since $`S`$ commutes with $`C`$ and the remaining shift has step three. The four terms in the trace have the prescribed moduli. Transposition gives the test for a two-periodic $`D_5`$ applied to $`U^T`$. A rotation by $`0<\theta<\pi/2`$ on two adjacent modes fixing the others has just one nonzero adjacent entry in each test, so any realization must break both periodicities. Universality with six unrestricted masks is undecided.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-24 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
