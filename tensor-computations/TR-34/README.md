# TR-34 — Exact threshold for finding rank-one matrices in a subspace

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Structured recovery  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** Minors that share matrix entries obey strong dependencies. Showing that only the planted directions matter would give a sharp success criterion for an important tensor recovery step.

## Problem statement

Take $`R`$ generic real $`m\times n`$ matrices $`V_i`$, with the first $`s`$ constrained to have rank one and $`0\le s\le R`$. If $`\binom m2\binom n2\ge\binom{R+1}2-s`$, do the $`2\times2`$ minors of $`\sum_i z_iV_i`$ span all quadratics in $`z`$ with zero coefficients on $`z_1^2,\ldots,z_s^2`$?

## Relevance

This asks whether the linear system for identifying planted rank-one directions succeeds whenever its row count permits. It determines a bottleneck in algorithms for fourth-order tensors.

**Possible first step.** Test the predicted threshold by computing the coefficient matrix of the minors over a finite field. One full-rank example certifies the corresponding generic rank in characteristic zero.

## References and status check

Dastidar, Weicht and Wein (2025), Conjecture 6.1 and equation (5). [*Improving the Threshold for Finding Rank-1 Matrices in a Subspace*](https://arxiv.org/abs/2504.17947).

The reverse strict inequality forces failure. Their exact checks cover 3,703 parameter cases. The asymptotic proven range reaches about $`mn/2`$, short of the predicted $`mn/\sqrt2`$ when both dimensions grow.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## A cyclic certificate for a uniform planted-rank bound

The note proposes an explicit sufficient range, uniform in $`0\le s\le R`$,

```math
R\le790\lfloor m/34\rfloor\lfloor n/34\rfloor.
```

Its asymptotic coefficient $`395/578`$ falls short of $`1/\sqrt2`$. The proposal depends on a finite rank calculation that remains to be reproduced.

In one block of order 34, take two lists of 790 rank-one matrices $`a_ib_i^\top,c_ie_i^\top`$. Test independence of the columns $`(a_i\wedge a_j)\otimes(b_i\wedge b_j)`$ for $`i< j`$ together with $`(a_i\wedge c_i)\otimes(b_i\wedge e_i)`$. For each sign also test independence of

```math
(a_i\otimes c_j\pm c_j\otimes a_i)\otimes b_i\otimes e_j
```

on strictly upper triangular positions in the first pair of factors. These tests separate minors within one block, across two blocks sharing one side and across opposite corners of a rectangle. In the last case the two spaces are related by swapping factors. Their intersection would be swap-invariant and therefore contain a symmetric or alternating vector if nonzero, contradicting injectivity of the opposite projection. For an unplanted label, perturb $`a_ib_i^\top`$ by $`t c_ie_i^\top`$, divide its square column by $`t`$ and set $`t=0`$ to recover the extra column in the first test.

The cyclic construction uses five seeds and 158 Fourier labels per seed, with weight $`i+\lfloor158j/34\rfloor`$ modulo 158 at zero-based position $`(i,j)`$. The note specifies NumPy 2.3.5, seed 134 and the integer coefficient matrices after the Fourier change. It reports ranks modulo 127 of 1980 and 1975 for even and odd local weights and 3950 at every weight for each sign. Full rank in all 474 blocks would certify generic independence over characteristic zero by nonvanishing minors. The proposed range is conditional on these checks.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-34 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
