# FR-08 — Hadamard matrices at every admissible order

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Status:** Partially resolved  
**Last checked:** 2026-12-24

**Rating rationale:** This longstanding all-order sign-design conjecture underlies optimal real transforms and has broad consequences in combinatorics, coding and experiment design.

Is it true that, for every positive integer $`m`$, there exists a matrix

```math
H\in\{-1,1\}^{4m\times4m}
\quad\text{such that}\quad H^{T}H=4mI_{4m}?
```

Such an $`H`$ is a real Hadamard matrix. The question concerns all admissible orders, rather than a particular currently unconstructed order.

## Relevance
 The normalized matrix $`H/\sqrt{4m}`$ is an orthogonal transform with entries of equal magnitude. Thus this is an existence problem for perfectly conditioned, maximally flat real sign transforms. It differs from Cryer's complete-pivoting growth conjecture already in the collection, which asks about elimination on matrices that already exist.

## References

- A. Bahmanian and S. Suda, *Hadamard Hypercubes*, arXiv:2605.16722 (2026), §1, opening definition and Conjecture 1.1 ([primary manuscript](https://arxiv.org/html/2605.16722v1)).
- A. F. Ramos, D. B. Hulak, and R. J. G. B. de Queiroz, *Multiplier obstructions for Legendre pairs of length 333*, arXiv:2607.20765 (2026), abstract and introduction; a restricted construction problem, not a general obstruction ([primary manuscript](https://arxiv.org/abs/2607.20765)).

## Status check — 2026-09-10
 The May 2026 source states the universal conjecture explicitly. Searches for “Hadamard conjecture”, “proof”, “2026”, and recent construction papers found no general resolution. Individual-order construction announcements do not settle this statement. Because such announcements can rapidly change the smallest unknown order, no particular order is asserted here to remain open. This bounded literature search is not a proof of open status.

**Audit update (2026-09-10):** Rechecked the May 2026 Conjecture 1.1 and searched for later Hadamard constructions and general proofs. Established infinite construction families do not cover every multiple of four; no newly verified general solution was located. This is a bounded literature check, not a proof that no solution exists.

## Literature update — 2026-11-26

Ronan Egan, Ilias Kotsireas, Stephen London and Pádraig Ó Catháin verify
the twelve constructions announced by Levent Alpöge, Philippe Voinov
and Saul Reynolds-Haertle, including order 668. Together these cover
every multiple of four below 2000. The authors also give constructions
at further orders. Section 4 and Table 5 of the November revision
list 2396 as the smallest order with no known construction in their
survey. Existence at every admissible order remains open.
[Preprint, version 2, §§3–4 and Table 5](https://arxiv.org/html/2610.27175v2).

## Literature update — 2026-11-29

Alexander Kolpakov gives constructions at 34 orders reported as new and
nine infinite families in Theorem 1 of the revised preprint. The listed
orders start at 7572, and the families include $`7572\cdot 5^r`$ for
$`r\ge 0`$. The constructions use exact finite-field correlation identities
and restriction of scalars. The accompanying repository supplies finite
data checks and Lean proof sources. The first Hexagon version contains
18 orders and six families. The expanded counts come from the current
author-hosted manuscript.
[Expanded manuscript, Theorem 1](https://sashakolpakov.github.io/butson_towers/butson-towers-paper.pdf) ·
[Hexagon version 1](https://hexagonmath.org/2611.01070v1) ·
[Verification sources](https://github.com/sashakolpakov/butson_towers).

Charles O’Neill, Max Kirkby and Astra give a bordered Goethals–Seidel
construction at order $`4792=8\cdot599`$, with explicit input data and
programs that check the Gram identity. An independent reconstruction
from the twelve sign masks checked all 11,479,236 distinct row pairs in
exact arithmetic and matched the published matrix checksum. At the time of that release,
$`2396=4\cdot599`$ was listed as the smallest order with no known construction.
Existence at every admissible order remains open.
[Preprint and verification data](https://charlesponeill.com/maths-releases/hadamard-4792/).

For order 2396, Cinna Davis gives a conditional construction from a
Legendre pair of length 1197 on an abelian group. Existence of the required
pair remains open there.
[Construction and Lean scope](https://itsdavis.com/solved-conjectures/results/hadamard-2396/#actual-legendre-pair-matrix-and-quotient-transport).

## Literature update — 2026-12-24

Robert J. Hanson gives a Hadamard matrix of order 2396 with the full
matrix and exact verification code. This settles the smallest order
listed as open in the November survey. The December revision includes
the new constructions and lists 61 orders up to 10,000 with no known
Hadamard matrix, with 3452 the smallest on that list. The conjecture
for every admissible order remains open.
[Hanson's construction and verification data](https://github.com/roberthansonco/hadamard-2396) ·
[Egan–Kotsireas–London–Ó Catháin, version 3, §4 and Table 5](https://arxiv.org/html/2610.27175v3#S4.T5).

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->
