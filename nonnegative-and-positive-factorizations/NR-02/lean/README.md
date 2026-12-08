# NR-02 Lean checkpoint

The [statement review](reviews/STATEMENT_BOUNDARY.md) covers the exact
existential counterexample to the full Cartesian-product slack-matrix
question. The definition requires two positive-dimensional full-dimensional
compact polyhedra, every row of each irredundant facet presentation, and
every extreme point. `Challenge.lean` has the deliberate placeholder for
the complete target.

The current proof files establish these steps of the [informal argument](../solution.md).

- `NLA/NR02/Rank.lean` proves attainment of minimum real nonnegative rank,
  padding and removal of generators, and preservation of a fixed-width
  factorization under column selection and nonnegative column scaling.
- `NLA/NR02/RankClosed.lean` proves closedness of the fixed-width real
  factorization locus. The proof normalizes each nonnegative generator
  column by its coordinate sum and bounds the corresponding coefficient
  by the mass of the column being represented.
- `NLA/NR02/WedgeRank.lean` proves that appending the two endpoint slack
  rows increases nonnegative rank by exactly two when the new slack is
  positive somewhere and each old row has a zero at such a column. This
  is the case of Liu's Lemma 5 used for distinct facets. The same matrix
  theorem covers either block when stacking factors.
- `NLA/NR02/GraphUpper.lean` constructs Liu's six-cluster graph matrices.
  It proves the column decomposition and builds real nonnegative
  factorizations with widths 14 for the matrix and 27 for the stacked
  square, for every nonnegative parameter.
- `NLA/NR02/GraphLimit.lean` constructs both limit matrices and proves that
  excluding widths 13 and 26 at the limits implies exact ranks 14 and 27
  for the finite matrices at a common positive parameter. The lower
  bounds at those limits are hypotheses of this transfer theorem.
- `NLA/NR02/GraphIncidence.lean` verifies the star degree and overlap and
  proves the incidence count used to force a private generator at each
  vertex. For any nonempty vertex subset in the disjoint blocks, its
  incident-edge union exceeds the number of vertices by more than two.

The graph rank lower bounds, the base polytope's facet properties, and
the transfer to the full slack matrix remain to be formalized. The catalog
entry remains **Solved**. This checkpoint has a local Lean build and axiom
audit. A standalone Comparator run belongs to the completed target.

## Reproduce the proof-module check

With the recorded toolchain and Mathlib revision, run `lake build NLA`.
The following Lean input prints the principal axiom sets.

```lean
import NLA.NR02.WedgeRank
import NLA.NR02.RankClosed
import NLA.NR02.GraphLimit
import NLA.NR02.GraphIncidence

#print axioms NLA.NR02.nonnegativeRank_le_iff
#print axioms NLA.NR02.nonnegativeRank_wedgeMatrix
#print axioms NLA.NR02.isClosed_hasNonnegativeFactorization
#print axioms NLA.NR02.LiuGraph.nonnegativeRank_matrix_le
#print axioms NLA.NR02.LiuGraph.nonnegativeRank_stack_matrix_le
#print axioms NLA.NR02.LiuGraph.exists_exact_ranks_of_limit
#print axioms NLA.NR02.LiuGraph.card_add_two_lt_incidence_union
```

`lake build Challenge` checks the independent statement boundary and
reports the expected placeholder warning. The partial proofs do not import
`Challenge`.

## Source

Minhao Liu gives the graph construction, its real nonnegative-rank bounds,
and the facet wedge transfer. The catalog's separate AI-assisted informal
proof uses closedness instead of Liu's quantitative estimates. The Lean
checkpoint is a new formalization by a Codex AI agent. No external Lean
proof source was copied into these modules. [Liu, Theorem 1 and Sections 2–5](https://arxiv.org/html/2611.33631v1).
