# NR-02 in Lean

The exported theorem `NLA.NR02.counterexample_exists` proves a strict
failure of additivity for the full slack matrix of a Cartesian square.
The two factors are the same positive-dimensional, full-dimensional real
polytope. Its slack matrix uses all irredundant facet inequalities and all
extreme points. The square uses both row blocks and all ordered pairs of
vertices. The [original statement](ORIGINAL.md#problem-statement) and the
[independently reviewed boundary](reviews/STATEMENT_BOUNDARY.md) give the
exact scope.

- `Rank`, `RankClosed`, and `GraphUpper`–`GraphLower` prove the selected-row
  ranks 14 and 27 for a common parameter larger than any prescribed bound.
  The lower bounds use the limit of the scaled star columns and alternating
  six-cycles inside their blocks. Fixed-width real factorizations form a
  closed set by normalizing generators and using compactness.
- `BaseMinTable`–`BaseGeometry` prove that the 37 irredundant inequalities
  define an 11-dimensional polytope with exactly 39 vertices. The 24
  coordinate facets give the selected graph matrix entry for entry.
- `WedgeRank`, `MultiWedgeRank`, and `WedgeGeometry`–`WedgeSlackRank` prove
  that replacing the omitted facets by wedges gives a compact
  full-dimensional presentation. They identify all vertices and show the
  respective rank increases of two and four per omitted facet. The vertex
  enumeration deduplicates collapsed endpoint choices.
- `BaseTransfer` and `Solution` compose the ranks `14 + 2*k` and `27 + 4*k`,
  where `k` is the number of omitted facets, to prove the strict gap.

## Reproduction

With the recorded Lean and Lake dependency pins, run `lake build Solution`.
Run `lake build Challenge` separately to type-check the independently
reviewed statement boundary with its intentional placeholder. The solution
imports the proof modules directly.

For the local proof audit, run `lake build LeanCert.Tactic.Verification`
and pass the following file to `lake env lean`.

```lean
import Solution
import LeanCert.Tactic.Verification

set_option leancert.trust "kernel"
#assert_trust kernel NLA.NR02.counterexample_exists
#print axioms NLA.NR02.counterexample_exists
```

The required axiom set is `propext`, `Classical.choice`, and `Quot.sound`.
Run the same consumer separately with `import Challenge` replacing
`import Solution` to check rejection of `sorryAx`.

The local replay rebuilt all 27 modules from source with pinned dependency
objects. The positive audit accepted the solution theorem. The negative
audit rejected the intentional placeholder. [Receipt and input hashes](verification/local-2026-12-07/result.json) · [Solution audit](verification/local-2026-12-07/solution-kernel.log) · [Negative control](verification/local-2026-12-07/challenge-negative.log).

The isolated Linux Comparator and default kernel accepted the complete
theorem with only `propext`, `Classical.choice`, and `Quot.sound`.
[Independent source reviews](reviews/FULL_SOURCE.md) ·
[Isolated Linux receipt](verification/linux-2026-12-07/README.md).

## Source and credit

Minhao Liu gives the graph construction, its rank bounds, and the facet
wedge transfer. The local [proof note](../solution.md) uses a limiting
argument in place of Liu's quantitative graph estimates, and the Lean
proof follows that route for the lower bounds. The finite graph and
potential identities use kernel-checked exact arithmetic. The formal
implementation was developed by Codex AI agents. [Liu, Theorem 1 and Sections 2–5](https://arxiv.org/html/2611.33631v1).
