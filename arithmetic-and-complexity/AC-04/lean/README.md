# AC-04 Lean proof candidate

The selected theorem `AlgebraicComplexity.Examples.canonicalSmallCW_no_limit_three`
refutes the exact [six-term tensor rank limit](../README.md#problem-statement).
`AC04Target.lean` builds the tensor from the actual three-dimensional complex
standard basis and uses exact rank and corresponding-factor grouped powers.
[Statement contract](NUMERICAL_TARGETS.md).

The easy Coppersmith–Winograd extraction yields a strict lower bound for the
source's actual asymptotic rank. `AC04Rate.lean` proves the rate inequality.
`AC04CrossExponent.lean` transfers the finite square rank witnesses to the
pinned OpenAI exponent formulation. `Solution.lean` applies the lower bound
to the exact six-term tensor and rules out limit three. [Source and attribution](NOTICE.md).

## Reproduction

With Elan, run `lake exe cache get` and `lake build Solution` from this directory.
`Solution.lean` prints the transitive axioms. The isolated Linux Comparator
configuration checks the exact exported limit statement with no definition
holes and permits only `propext`, `Classical.choice` and `Quot.sound`.
