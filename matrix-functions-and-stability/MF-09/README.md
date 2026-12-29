# MF-09 — Decidability of strict stability for rational matrix families

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** extreme  
**Importance:** broadly interesting  
**Rating rationale:** Extreme because termination at an unpromised strict threshold is a foundational decidability barrier; broad impact includes switched control and algorithmic matrix-product theory.  
**Status:** Lean verified  
**Last checked:** 2026-12-29  

## Lean proof and verification evidence — 2026-12-29

**Negative resolution.** Jun Liu's Theorem 1.1 proves that strict
joint spectral radius stability is undecidable, even for a pair of
strictly positive rational matrices in fixed dimension.
[Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.06421v1).

The declaration `StrictStability.main_reduction` produces two matrices
of a fixed positive order from a program code by a computable map.
The output uses a natural numerator table and a common positive
denominator. Halting on input zero yields joint spectral radius below
one, and nonhalting yields joint spectral radius exactly one. A decider
on the catalog's rational lists would therefore decide halting. The
formal radius is the infimum of positive-length product-norm roots in
the maximum row-sum norm. Submultiplicativity gives the limit formula,
and equivalence of norms in the fixed dimension gives the catalog
radius.
[Declaration](https://github.com/j49liu/strict-jsr-undecidability-lean/blob/dcceed414781fff3d59a7a8ba64aff22b7297b24/StrictStability/Main.lean) ·
[Statement and quantifiers](https://github.com/j49liu/strict-jsr-undecidability-lean/blob/dcceed414781fff3d59a7a8ba64aff22b7297b24/StrictStability/Statements.lean) ·
[Radius and submultiplicativity](https://github.com/j49liu/strict-jsr-undecidability-lean/blob/dcceed414781fff3d59a7a8ba64aff22b7297b24/StrictStability/Growth.lean).

The 22 December report records a successful build and fresh kernel
replay of the 154 project modules under Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
The reduction uses only `propext`, `Classical.choice` and `Quot.sound`.
The catalog matched the pinned source digest to the report and reviewed
the replay and axiom log. Reproduce from the pinned checkout with
`lake exe cache get`, `lake build`, `lake env lean Audit.lean` and
`lake env leanchecker --fresh -v StrictStability`.
[Verification transcript](https://github.com/j49liu/strict-jsr-undecidability-lean/blob/dcceed414781fff3d59a7a8ba64aff22b7297b24/verification.txt) ·
[Reproduction](https://github.com/j49liu/strict-jsr-undecidability-lean/blob/dcceed414781fff3d59a7a8ba64aff22b7297b24/README.md).

## Context and notation

The joint spectral radius of a nonempty compact set $`\mathcal M\subset\mathbb C^{d\times d}`$ is

```math
\widehat\rho(\mathcal M)=\lim_{k\to\infty}
\max_{A_1,\ldots,A_k\in\mathcal M}\|A_k\cdots A_1\|_2^{1/k}.
```

This definition also applies to finite real matrix sets. The ordinary spectral
radius of one matrix is written $`\rho(A)`$.

## Problem statement

Does a Turing machine exist which, on every input consisting of a
finite nonempty list of matrices in $`\mathbb Q^{d\times d}`$, encoded by binary
integer numerators and positive denominators, halts and correctly decides whether

```math
\widehat\rho(\mathcal M)<1?
```

Dimension and list length are part of the input. No separation from the threshold
is promised. The question asks for termination and correctness, without a
polynomial running-time requirement.

## References and status evidence

The [finite common-range reduction](common-range-reduction.md) proves
strict-stability decidability for a rational family split into a
subfamily with decidable strict stability and generators whose images lie
in one rational subspace, when the resulting compressed families have a
strict-stability decider. In particular it gives an unconditional
decision procedure when the first subfamily and all the compressed maps
are each simultaneously triangularizable. The compressed maps may
instead be simultaneously similar to normal matrices. The proof computes
a finite rational set of compressed maps even though words of arbitrary
length can occur between successive visits to the common subspace. It
also decides the equality case at the threshold.

Jungers,
[*The Joint Spectral Radius: Theory and Applications*](https://perso.uclouvain.be/raphael.jungers/sites/default/files/kcfinder/files/book.pdf),
§2.2.3, Open Question 1, printed p. 29 of the author manuscript. Blondel and Tsitsiklis,
[The boundedness of all products of a pair of matrices is undecidable](https://www.sciencedirect.com/science/article/abs/pii/S0167691100000499),
Systems & Control Letters 41 (2000), 135–140, §2, proves undecidability of
the non-strict test $`\widehat\rho\le1`$. That theorem does not answer the
strict test.

[MF-04](../MF-04/README.md) is a proposed finite-product property, whereas this entry asks for a decision
procedure even if such a property fails.

## Audit — 2026-09-10

Rechecked the indexed text of [Jungers, Open Question 1](https://perso.uclouvain.be/raphael.jungers/sites/default/files/kcfinder/files/book.pdf) and strict-stability/decidability searches. No deciding algorithm or applicable undecidability theorem was located. [Daubechies–Lagarias' correction](https://websites.umich.edu/~lagarias/doc/corr-infprod.pdf) independently distinguishes the unresolved subunit test from the undecidable unit-threshold problem. Evidence remains historical and bounded.
