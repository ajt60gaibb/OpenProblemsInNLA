# AV-01 Lean development checkpoint

The [geometric characterization](../../../../lean-statements/NLA/Proofs/AV01/Characterization.lean)
proves Theorem 1 of [Matthew J. Colbrook's written resolution](../../../../references/colbrook-intervals-2026-09-11/manuscripts/AV-01.tex)
for the [unchanged AV-01 solution-count predicate](../../statements/AV-01/NUMERICAL_TARGETS.md).
A rational input has exactly `2^n` distinct real solutions if and only if
its right hand side is strictly positive and its paired-inequality region
is compact with strictly positive slacks everywhere. This region is
closed, so compactness is equivalent to the boundedness in the manuscript.

- [Orthant counting](../../../../lean-statements/NLA/Proofs/AV01/Orthants.lean)
  rules out two solutions in one closed orthant when the solution set is
  finite. Exact cardinality then forces a unique, strict solution per
  orthant.
- [Signed systems](../../../../lean-statements/NLA/Proofs/AV01/SignedSystems.lean)
  and [cube determinants](../../../../lean-statements/NLA/Proofs/AV01/CubeDeterminants.lean)
  prove nonsingularity at the sign vertices and strict positivity of the
  determinant and all Cramer numerators throughout the closed real cube.
- [Feasible region](../../../../lean-statements/NLA/Proofs/AV01/FeasibleRegion.lean)
  writes the region as a continuous image of that cube and proves
  strict positivity of the slacks. For the converse, the final module
  proves that the set of feasible parameters is closed by compactness
  and open by inverse continuity. Strict slacks exclude a kernel at a
  feasible signed system, since motion along a nonzero kernel direction
  would give a nonnegative solution with a zero coordinate. Connectedness
  of the cube then gives existence and uniqueness at every sign vertex.

The Lean implementation is by OpenAI Codex and retains mathematical proof
credit with Colbrook. The connected-cube proof of the converse replaces the
polytope vertex argument in the manuscript.

The [recession and zero-slack tests](../../../../lean-statements/NLA/Proofs/AV01/FeasibilityTests.lean)
complete the geometric reduction. The [explicit input arrays](../../../../lean-statements/NLA/Proofs/AV01/LPInputs.lean)
have `n` variables and `2*n+2` inequalities for each of the `n+1` tests.
Two inequalities encode each equality, and the fixed test list checks the
normalized recession direction and each possible zero slack. The
[output bridge](../../../../lean-statements/NLA/Proofs/AV01/LPCertificates.lean)
verifies that a rational primal point implies real feasibility and a
rational Farkas multiplier excludes every real feasible point.

The original `NLA.Statements.AV01.Target` asks for a fixed binary-tape
machine with a polynomial step bound under the published encoding.
OpenAI's pinned feasibility proof supplies a rational RAM program and
polynomial bounds for its instruction count and scalar bit lengths. A
verified implementation of the test-list computation and a binary-tape
simulation with a step bound are still required. The catalog status
remains **Solved**. [Pinned rational RAM theorem](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Optimization/LinearProgramming/Feasibility.lean)

## RAM memory bounds

The [memory bounds](RAMMemoryBounds.lean) apply to the rational LP RAM
instruction set from [OpenAI's pinned source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Optimization/LinearProgramming/RAM/Basic.lean).
Every address register value is bounded by the larger of the initial
address bound and the literal address bound, plus the number of steps.
An explicit finite prefix of each memory bank therefore contains every
register written in a run, given a bound on the initial input and
direct destinations. This proves that bounded RAM traces can use dense
register storage of polynomial size for the LP inputs. The tape program
and its transition-time estimate still need proofs.

## Reproduction

From `lean-statements`, run `lake build NLA.Proofs.AV01.LPCertificates`
with the pinned [toolchain](../../../../lean-statements/lean-toolchain)
and [dependency manifest](../../../../lean-statements/lake-manifest.json).
The local 7 December 2026 replay rebuilt all eight new modules on macOS
arm64 with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
and LeanCert `621a43d7cf21f87872392a01e874f2f1dbddc926`. The final
geometry, explicit LP list and both certificate directions passed
the kernel trust assertion with only `propext`, `Classical.choice`
and `Quot.sound`.

The [26 December replay](kernel-2026-12-26.log) rebuilt the same modules
from the current catalog base and repeated the axiom checks.

The [RAM memory replay](ram-memory-2026-12-26.log) used the same catalog
toolchain and the exact pinned `Basic.lean`. To repeat it, place that
file at `OAI/Optimization/LinearProgramming/RAM/Basic.lean` under a
checkout path stored in `LP_SOURCE`. From `lean-statements`, run

```sh
export LP_SOURCE=/path/to/openai/math/lean
lake env sh -ec '
  export LEAN_PATH="$LP_SOURCE:$LEAN_PATH"
  module="$LP_SOURCE/OAI/Optimization/LinearProgramming/RAM/Basic"
  lean --root="$LP_SOURCE" -o "$module.olean" "$module.lean"
  lean ../docs/lean/proofs/AV-01/RAMMemoryBounds.lean
'
```
