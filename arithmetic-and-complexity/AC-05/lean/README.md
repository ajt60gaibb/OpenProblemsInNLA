# AC-05 Lean proof candidate

`NLA.AC05.not_originalConjecture` negates the full [canonical
conjecture](../README.md#problem-statement). The original conjecture in
`Target.lean` uses actual matrix flattening ranks, arbitrary invertible
complex coordinate changes and three injective integer labels on the
nonzero support. It asks for convergence of exact complex rank roots of
corresponding-factor grouped powers to the common factor dimension.

`Coordinates.lean` gives the two-by-two matrix multiplication tensor.
Each flattening has a right inverse selecting one unit-vector column per
row. The three integer labels cancel on its support. `Solution.lean`
identifies this tensor with the pinned upstream definition and uses the
limit theorem and square exponent to obtain the limit \(2^{9/4}>4\).
Uniqueness of the limit disproves the universal conclusion.
[Exact statement contract](NUMERICAL_TARGETS.md) · [Upstream source and attribution](NOTICE.md).

## Reproduction

With Elan and the pinned toolchain, run `lake exe cache get` followed by
`lake build Solution`. The solution prints the axioms of the counterexample
and the rank-limit witness. The isolated Linux configuration compares
`Challenge.lean` with `Solution.lean`, binds the same proposition, and allows
only `propext`, `Classical.choice` and `Quot.sound` with no definition holes.
