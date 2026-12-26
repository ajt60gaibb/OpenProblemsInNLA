# NR-02 independent base and final statement review

OpenAI Codex reviewed the explicit base and the final theorem on 7 December 2026. The theorem matches the full negative answer to the original question. The separate graph and transfer report records the graph-rank and wedge-rank reviews.

## Explicit base

The nine twin-minimum inequalities are equivalent to the complete set of 36 even–odd pair inequalities. Eliminating the two triangle weights and the signed gauge expresses each feasible potential as the indicated triangle term plus a nonnegative potential whose sum is bounded by the common parameter. The triangle and simplex weights combine into convex coefficients on all 39 candidate points. This proves the required hull equality and compactness.

For each candidate, a surviving twin in each center cluster propagates every tight-pair difference up to one signed gauge parameter. A tight sum handles the marked node for candidates with a marked node. Gauge zero forces the parameter to vanish. Thus the candidate is extreme and the hull equality excludes further extreme points. The 11-coordinate chart drops the zero gauge coordinate and preserves the feasible set and the vertex correspondence. The 39 listed points are distinct for the parameter range in the final proof.

A constant raw potential gives a strict interior point. The pair-row deletion witnesses use a negative value on the two chosen nodes and a positive value on all other nodes. The separate sum-row witness uses a larger constant raw potential. The gauge leaves the rows and total sum invariant. This establishes irredundancy of all 37 rows. The 24 retained rows are exactly the graph slack entries after the finite row and vertex reindexings. [Liu, Section 5](https://arxiv.org/html/2611.33631v1#S5)

## Final witness and review scope

`Solution.lean` uses a common parameter above 24 for the exact real ranks 14 and 27. It supplies the concrete full base presentation to `target_of_base`, which builds the same full-dimensional real wedge in both factors. The strict inequality concerns the actual full-slack stack with every facet and every vertex, after deduplicating endpoint choices. The final export has the identical `Target` type audited before proof construction.

The reviewer authored the five wedge geometry and actual-to-padded rank modules identified in the separate graph and transfer report. Those modules are outside this reviewer's independent source-review scope. This report independently reviews the files identified below.

```text
ccfa4ca7f2dc94cbee5f030de248bd713498def7bcafd0a70efde889ea9d619e  Solution.lean
49ecfa8d60116ea7891d4b4ca4e9faf596285918ecf28d87739b42652847d79c  NLA/NR02/BaseMinTable.lean
c57392c9bfd04fa9d1caf807ca36ae3d58563684b5a4b02be90410a82cf2ceaf  NLA/NR02/BasePotentials.lean
e955da67897efc7d65a44fc74eddfcce9febae1f73ed3dd5b594195fef25d884  NLA/NR02/BaseHull.lean
30ba067036e0d142582620f4393df1fa6d9c5cade4340a5d4524a4c285bbdd7c  NLA/NR02/BaseEntry.lean
f3cc081cfeb817fdac7d5aa0d91a88797ad159558212055fbda14c87f80ce09c  NLA/NR02/BaseVertices.lean
fc204f14adf6ed52f0c2ff21b299abd067c3c830ddf5dbf0fdbbce83c61022f5  NLA/NR02/BasePresentation.lean
cdba2a3bb2ed32bbc3ee32732aa8bd8ebcb44a505e2c4d319e124083138684c2  NLA/NR02/BaseGeometry.lean
3ae4e945126eef95c42091e1444d71ccda237e23c63f1775c1e24f01d98a7a4d  NLA/NR02/BaseTransfer.lean
```
