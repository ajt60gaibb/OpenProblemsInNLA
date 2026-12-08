# TR-23 Lean development

The [original statement](ORIGINAL.md#problem-statement), [coordinate
specification](NUMERICAL_TARGETS.md), and [Challenge](Challenge.lean)
describe the exact complex counterexample and its complete asymptotic
rank sublevel. The mathematical source is the pinned paper of Wenqi Zhu,
Qiyuan Chen and Ping Nie.
[Written proof and finite certificate](https://github.com/erenup/asymptotic-rank-sublevels/tree/5e35de12ef4addb8ea26486e365de00146efdfce).

The [geometry checkpoint](NLA/TR23/PowerMinor.lean) proves that all
tensors of the actual sublevel satisfy the appended determinant
constraints. A nonzero four-by-four minor would give a
`4^N`-rank matrix minor in every grouped power, above the cutoff. The
[algebraic cover](NLA/TR23/AlgebraicCover.lean) uses a polynomial
Gram determinant of the augmented minor matrix to impose proportional
slices wherever that polynomial is nonzero. This gives the full
relative Zariski cover once the two explicit witnesses are in the
sublevel. The least rank of every power is proved as well.

Two independent [statement reviews](reviews/STATEMENT_BOUNDARY.md)
approved the frozen boundary. A local [LeanCert kernel
check](verification/local-geometry-2026-12-07/kernel.log) accepted
the three geometry exports using only the standard axioms. The
remaining proof concerns the limit and the asymptotic bounds for the
two witnesses. The catalog status is `Solved`.

The seven geometry files under [TR23/](TR23) come byte for byte from
the authors' pinned companion project and retain its MIT notice.
[Upstream license](TR23/LICENSE).
