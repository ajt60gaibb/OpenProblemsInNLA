# TR-23 final source review of fidelity and scope

OpenAI Codex, 20 December 2026. This is a post-proof AI review by a
session separate from the proof implementation. Verdict: approve statement
fidelity and scope at proof commit
`8e085fed05fb13220a70138b6dc0f4cd1dc516e4`. The Lean project tree at that
commit is `cfff3d6a8385f28dd2c4f99d35176b615556f869`.

## Correspondence to the retained question

The canonical [problem statement](../../README.md#problem-statement),
the frozen [ORIGINAL.md](../ORIGINAL.md), and [Theorem 1.1 of the
pinned primary source](https://github.com/erenup/asymptotic-rank-sublevels/blob/5e35de12ef4addb8ea26486e365de00146efdfce/paper/main.tex)
agree on the counterexample over the complex numbers in format
`(3,3,3,2)` at the real threshold `62^(1/3)`. The frozen page and the
published canonical page matched byte for byte. This admissible instance
refutes the original assertion, which quantifies over all algebraically
closed fields, allowed formats and nonnegative real thresholds.

[Target.lean](../NLA/TR23/Target.lean) models all 54 independent coordinates.
`HasRankLE` expresses a sum of products of arbitrary complex vectors in
the four ordered modes. `power` uses the full word basis of every mode
and takes products of the original coefficients. The first two
conjuncts of `Target` establish that the rank is an attained minimum
and that the real roots along all positive powers converge.
[RankLimit.lean](../NLA/TR23/RankLimit.lean) proves convergence from
submultiplicativity and treats the zero tensor separately. The sublevel
uses that limit with the weak inequality at the exact cutoff.

The third conjunct requires two ambient complex polynomial zero loci,
two strict relative inclusions, and their union equal to the whole
sublevel. [PowerMinor.lean](../NLA/TR23/PowerMinor.lean) derives the
minor constraints for every sublevel member from the grouped-power rank
bound. [AlgebraicCover.lean](../NLA/TR23/AlgebraicCover.lean) uses one
witness to exclude each relative closed piece. The upper-bound
[bridge](../NLA/TR23/TargetBridge.lean) converts the regrouped
three-mode rank certificate to the actual four-mode power of the first
witness. [Solution.lean](../Solution.lean) supplies both witnesses and
the full cover as conclusions without external assumptions.

## Verification evidence inspected

Challenge and Solution expose the same `NLA.TR23.counterexample : Target`.
The Comparator configuration allows no replaceable definitions. I inspected
the [isolated Linux job](https://github.com/ajt60gaibb/OpenProblemsInNLA/actions/runs/47960229898/job/147120628257)
and matched all 81 input hashes in its receipt to the reviewed project.
The axiom audit lists only `propext`, `Classical.choice`, and
`Quot.sound`. The rejection controls include `sorryAx` and native
execution axioms.

This verdict covers fidelity and scope. A separate final referee is
needed for the proof implementation and attribution review.
