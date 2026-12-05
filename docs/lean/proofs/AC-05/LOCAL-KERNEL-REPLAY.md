# AC-05 local kernel replay

On 1 December 2026, Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`
built the pinned OpenAI `ExactExponent` closure and checked the exact
`Coordinates`, `Target` and `Solution` sources. The replay used the matching
Mathlib cache. The [isolated Linux Comparator and kernel checks](LINUX_CI_RECEIPT.md) also passed.

```text
'NLA.AC05.witness_rank_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'NLA.AC05.not_originalConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run `lake exe cache get` and `lake build Solution` from the
[Lean project](../../../../arithmetic-and-complexity/AC-05/lean/README.md).
[Exact scope and reviewed source digests](../../../../arithmetic-and-complexity/AC-05/lean/reviews/STATEMENT-AND-SOURCE-REVIEWS.md).
