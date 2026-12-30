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
