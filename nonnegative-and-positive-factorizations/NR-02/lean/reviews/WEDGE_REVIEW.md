# NR-02 independent wedge source review

OpenAI Codex reviewer `/root/tensor`, 7 December 2026. Verdict **approve**
for the source bytes below. I did not implement these wedge modules.
I implemented the separate base-presentation modules, which require
their own independent review. This review covers the geometry and rank
transfer that turn an exact base presentation into full slack matrices.

| File | SHA-256 |
| --- | --- |
| `WedgeGeometry.lean` | `f40a2a8149950a63c9c03f148bd27e8b908884950925525abf47656bbf0a50bf` |
| `WedgeLift.lean` | `341e826059ee63c5865d62ea6f168ce6fa7a050ccfd80c3b4c64c8142216e9b2` |
| `WedgePresentation.lean` | `ad13d4904688066e34a17a560bd31ba1f6dd1a049b40a75257d186b11cad990c` |
| `WedgeVertices.lean` | `c38a48c1b548e4eb6f681fa861a749216c2c07554d8a70c3c0aeb78a9b0a8182` |
| `WedgeSlackRank.lean` | `479ce56d25aec3f90c1a4806c18ba90cca73054ae6bf1c2ebc30f9a59bc16238` |
| `WedgeRank.lean` | `c2972be735f2191f4c2a29e00f13c50a6c60e7d3277180fc28d99d8f369dbd2c` |
| `MultiWedgeRank.lean` | `cccc5d439fe5e8ef6b003e2b5e1246e31ec94b856d7a94b59022482c86a04b91` |
| `BaseTransfer.lean` | `3ae4e945126eef95c42091e1444d71ccda237e23c63f1775c1e24f01d98a7a4d` |
| `Solution.lean` | `ccfa4ca7f2dc94cbee5f030de248bd713498def7bcafd0a70efde889ea9d619e` |

- `WedgeGeometry` obtains strict feasibility of every row from
  interior and irredundancy. It intersects the interior-to-violation
  segment with the selected row and leaves every other row strict.
  Minimizing the other row on this exposed face gives a vertex with
  precisely the zero/positive witness needed by the rank argument.
  The individual existence witnesses also cover single-row and
  cross-factor uses without assuming a simultaneous witness.
- `WedgeLift` gives the exact endpoint criterion in both directions.
  Movement inside a nondegenerate interval contradicts extremality.
  An open segment in the base lifts with the chosen endpoint selector
  because each slack is affine. Conversely, projecting an open
  segment to the base and then applying scalar endpoint extremality
  determines both coordinates. Zero-width intervals are covered.
  The compactness argument parametrizes each interval by a fraction
  in `[0,1]` and handles zero slack separately. The interior proof
  uses strict positive midpoint choices for every omitted facet.
- `WedgePresentation` retains each old row outside the chosen set
  and replaces each chosen row by the lower and upper endpoint
  inequalities. The two inequalities imply the omitted base
  inequality. Irredundancy is witnessed separately for retained rows
  and endpoints. A retained-row violation has every other old
  inequality strict, so the new coordinates can use midpoints.
  An endpoint violation leaves its opposite endpoint inequality
  feasible. The coordinate chart is a continuous linear equivalence.
- `WedgeVertices` identifies every extreme point with a base vertex
  and an endpoint selector, deduplicating coincident endpoint
  choices. The actual ordered list is injective and covers the
  full vertex set. Padding duplicates by a surjective column map
  preserves rank. The two endpoint slacks use the correct signs,
  and `WedgeSlackRank` applies the same padding argument to each
  block of the square's stacked slack matrix.
- `WedgeRank` obtains the upper bound by adjoining two unit
  generators. Below that bound each of the two endpoint rows has
  exactly one active generator. Their active sets are disjoint.
  Zero/positive witnesses force both unit-direction generators to
  vanish on all retained rows, giving the contradiction after
  removing both generators. `MultiWedgeRank` restores compatibility
  for an earlier added row by making its selector inactive at a
  column with positive new slack. In the stacked square, choices
  for the two distinct blocks are independent and are explicitly
  combined. The exact increments are two and four per omitted facet.
- `BaseTransfer` reindexes precisely the image of the 24 retained
  rows and all base columns. Its square uses the product of these
  column equivalences. The final theorem instantiates the same
  full wedge polytope and actual full slack matrix on both sides.
  It uses the strict gap `27 + 4k < 2(14 + 2k)`, with no additional
  assumption on how many facets were omitted.

The transfer agrees with Liu's mathematical construction.
[Liu, Sections 2 and 5.3](https://arxiv.org/html/2611.33631v1#S5.SS3).

The independent local replay rebuilt all nine source modules in the
geometry and rank closure from fresh project objects with Lean 4.33.1.
It checked that every replayed source matched the integration worktree
byte for byte. LeanCert accepted the zero/positive witness,
full presentation, single and simultaneous rank additions, stacked
rank addition, and both full-slack rank equalities. Each has exactly
`propext`, `Classical.choice`, and `Quot.sound` as foundational
axioms. The replay transcript SHA-256 is
`064d1783e2e748cc145723262b4fc171d904fc9dc5fba681d6198f21bbc07634`.
This source review and local replay leave the end-to-end Linux
Comparator to its separate verification run.
