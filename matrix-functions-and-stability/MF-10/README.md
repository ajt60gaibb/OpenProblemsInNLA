# MF-10 — Algebraicity of joint spectral radii from rational input

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** interesting to the community  
**Rating rationale:** Extreme because exact arithmetic character of rational-input growth rates remains a longstanding barrier; community impact concerns representability and certification of spectral computations.  
**Status:** Lean verified

**Last checked:** 2026-12-26

## Resolution — 26 December 2026

**Disproved by Zecheng Li.** Theorem 1 constructs two strictly positive
integer matrices of order 2,239,488 whose joint spectral radius is
transcendental. They give a positive-dimensional, nonempty finite rational
family for which no nonzero integer polynomial vanishes at the joint
spectral radius. The same pair resolves [MF-04](../MF-04/README.md).
[Preprint](https://doi.org/10.5281/zenodo.25294710) ·
[Verification evidence](#lean-proof-and-verification-evidence).

## Context and notation

The joint spectral radius of a nonempty compact set $`\mathcal M\subset\mathbb C^{d\times d}`$ is

```math
\widehat\rho(\mathcal M)=\lim_{k\to\infty}
\max_{A_1,\ldots,A_k\in\mathcal M}\|A_k\cdots A_1\|_2^{1/k}.
```

This definition also applies to finite real matrix sets. The ordinary spectral
radius of one matrix is written $`\rho(A)`$.

## Problem statement

Is it true that, for every $`d\ge1`$ and every finite nonempty
$`\mathcal M\subset\mathbb Q^{d\times d}`$, there exists a nonzero polynomial
$`p\in\mathbb Z[t]`$ such that

```math
p\bigl(\widehat\rho(\mathcal M)\bigr)=0?
```

The claim is about the value being algebraic; it does not assert a uniform
procedure for finding its minimal polynomial.

## Lean proof and verification evidence

[`JSR.Paper.negative`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/PaperProof.lean#L44)
negates the [integer-polynomial assertion](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/Problem.lean#L20)
over every positive dimension and nonempty finite set of rational
matrices. The [Lean statement check](../../references/li-transcendental-jsr-2026-12-16/CatalogJSRAudit.lean) proves the same negation
using the limit of the maximal complex Euclidean operator norm roots
over all words.

The [verification record](../../references/li-transcendental-jsr-2026-12-16/README.md) pins Lean 4.35.0, Mathlib, the
transitive dependencies and the proof source. The catalog rebuilt the
source, checked the statement adapter and replayed the proofs in a fresh
Lean kernel. The audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. [Dated replay log](../../references/li-transcendental-jsr-2026-12-16/replay-2026-12-26.log).

## Reference and status evidence

The [finite common-range reduction](../MF-09/common-range-reduction.md#algebraicity-consequence)
proves algebraicity when a rational family is split into a subfamily with
algebraic joint spectral radius and generators whose images lie in a common
rational subspace, and all maps obtained by returning to that subspace are
simultaneously triangularizable or simultaneously similar to normal
matrices. If the full growth rate exceeds that of the first subfamily,
one finite word attains it. The range dimension and matrix ranks need
not be one. This gives an exact subclass. The unrestricted rational-family question was open when this subclass
was recorded.

Jungers,
[*The Joint Spectral Radius: Theory and Applications*](https://perso.uclouvain.be/raphael.jungers/sites/default/files/kcfinder/files/book.pdf),
§4.4, Open Question 7, printed p. 75 of the author manuscript.
Searches combining “joint spectral radius”, “rational matrices”, “algebraic
number”, “algebraicity”, and “transcendental” located no proof or rational-input
counterexample. The latest explicit formulation located remains the book.

## Scope

Both signs are permitted. A finite-product formula would imply
algebraicity for its particular input, but this question requires no such formula.
It concerns exact representation of a matrix computation's output, separately
from the geometry of the set of all stable inputs.

## Audit — 2026-09-10

Rechecked the indexed text of [Jungers, Open Question 7](https://perso.uclouvain.be/raphael.jungers/sites/default/files/kcfinder/files/book.pdf) and searched rational-input algebraicity and transcendence. No proof or rational counterexample was located. Failure of semialgebraic dependence on input data does not imply a transcendental value for a rational input; recent explicit open-status evidence remains unavailable.
