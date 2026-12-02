# AC-04 local kernel replay

On 1 December 2026, Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`
elaborated the shipped `Solution.lean` with the exact pinned OpenAI modules
and the independently checked Ahle compatibility patch. The local run used
compiled dependencies from the matching source trees and the pinned
Mathlib cache. The isolated Linux Comparator run is recorded separately.

```text
'AlgebraicComplexity.Examples.canonicalSmallCW_limit_gt_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AlgebraicComplexity.Examples.canonicalSmallCW_no_limit_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The checkout reproduces the proof with `lake exe cache get` and
`lake build Solution` from the [Lean project](../../../../arithmetic-and-complexity/AC-04/lean/README.md).
[Exact input scope and reviewed source digests](../../../../arithmetic-and-complexity/AC-04/lean/reviews/STATEMENT-AND-SOURCE-REVIEWS.md).
