# SP-13 Lean proof

[`NLA.Proofs.SP13.target`](Solution.lean) proves the full
[frozen target](NLA/Statements/SP13.lean) for [SP-13](ORIGINAL.md#statement).
The hypothesis is that the normalized trace norm of an arbitrary complex
perturbation tends to zero. The conclusion transfers the Hermitian input's
eigenvalue distribution with algebraic multiplicities for every continuous
compactly supported complex-valued test function.

The proof follows George Stepaniants's Schur and spectral-comparison strategy.
It proves the triangular estimate needed here using
[accretive determinant monotonicity](NLA/Proofs/SP13/AccretiveDeterminant.lean).
For a positive semidefinite matrix $`B`$, its Hermitian triangular conjugate
$`K`$, and $`t>0`$, the estimate bounds the number of eigenvalues of $`K`$
with absolute value above $`t`$ by $`2\operatorname{Tr}(B)/(t\log 2)`$.
The [trace splitting](NLA/Proofs/SP13/TraceSplit.lean) controls the real and
imaginary parts of the perturbation in the exact Euclidean singular-value
norm from the frozen statement.

The [finite comparison](NLA/Proofs/SP13/SpectralLists.lean) pairs the ordered,
clipped real spectral lists using shifted spectral counts. The summed
imaginary part of the Schur diagonal is bounded by the input trace norm.
[Continuous test transfer](NLA/Proofs/SP13/ContinuousTests.lean) then gives
the claimed limit. [Stepaniants's written proof](../solution.md) · [Randrianantoanina's weak-type theorem](https://doi.org/10.4064/cm91-1-2) · [Source and license notices](NOTICE.md).

## Verification

This package pins Lean 4.33.1, Mathlib and LeanCert. From this directory,
`lake exe cache get` and `lake build Solution` build the proof. The
[Comparator configuration](comparator.json) selects the sole
[Challenge declaration](Challenge.lean). From the repository root, the
following command runs the isolated Linux verification.

```sh
tools/lean/verify.sh eigenvalues-and-inverse-problems/SP-13/lean
```
