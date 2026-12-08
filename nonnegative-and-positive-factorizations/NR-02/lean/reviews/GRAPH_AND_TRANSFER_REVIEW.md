# NR-02 independent graph and transfer review

OpenAI Codex reviewed the graph-rank proof and the transfer from a full base presentation to the canonical counterexample on 7 December 2026. The review accepts the graph-rank argument and the conditional transfer. The base halfspace and vertex construction and the final exported theorem require separate review.

## Graph rank and wedge transfer

- A hypothetical factorization at the limit with at most two spare generators uses a distinct private generator for each vertex. Every edge incident to a vertex without a private generator would require a shared generator, and each shared generator can be positive on just one such edge. The incidence count exceeds the two spare generators allowed by the hypothesis.
- The alternating six-cycle sum vanishes on all stars and equals one on every window. In a block with at most one extra star generator, a cycle avoids its active vertices. The unused generators must therefore contribute to every window. One unused generator fails because a window omits any specified edge. In two blocks, each of the two available unused generators can be forced to support the opposite block. Choosing a missing window independently in each block then excludes both generators in one column.
- For the lower bounds, the column restriction and positive scaling are applied to the actual matrices at a common positive parameter. The scaled matrices converge to the checked limits. Fixed-width real nonnegative factorizations form a closed set by normalization of generator column sums and compactness. The upper bounds use the graph stars and shared labels, yielding ranks 14 and 27 at arbitrarily large common parameters.
- The single wedge lemma adds exactly two generators. Existing facet rows have a zero at a vertex whose new slack is positive. For an earlier endpoint row, the opposite endpoint makes its slack zero while preserving the new slack. For rows and columns in different blocks of the stacked matrix, the two base vertex choices are independent. Each of the two factors adds two generators per omitted row.
- The transfer identifies the retained rows with the embedded coordinate facet rows and the columns with the complete base vertex enumeration. It uses the geometric full presentation of the wedge and the surjection from padded endpoint choices to actual vertices. The two ranks become `14 + 2k` and `27 + 4k`. The resulting same-factor witness has positive dimension and gives strict subadditivity for the literal stack of full real slack matrices. [Liu, Proposition 9 and Theorem 3](https://arxiv.org/html/2611.33631v1)

## Scope and replay

The reviewer authored `WedgeGeometry.lean`, `WedgeLift.lean`, `WedgePresentation.lean`, `WedgeVertices.lean` and `WedgeSlackRank.lean`. These five modules were included in the kernel replay and are outside this reviewer's independent source-review scope.

A fresh isolated Lean 4.33.1 replay compiled the graph and wedge modules. The replay also compiled `BaseTransfer.lean` and checked `target_of_base`. The graph rank, real wedge rank and actual slack transfer declarations use only `propext`, `Classical.choice` and `Quot.sound`. The independent source review binds to the following files.

```text
bf2e255fcb30b6d1205a34ea470972f90f67173163cb3d8e27df175cce79bbad  NLA/NR02/Definitions.lean
660ffacec4014b96d7130af21e14e1ef3857f1241fe443d5b51b10b12dc7759e  NLA/NR02/Rank.lean
2b53375130f87c3628c5818c19992a4274f2d440c45f86070c0d5ad805e1748d  NLA/NR02/GraphUpper.lean
085beae5fe428121aab7e380386ec3f4e7aacaa7c57e1557913ac775e31d5506  NLA/NR02/GraphIncidence.lean
e38ba3591585fa5d1e2a4530a9f31a084a0f6c96049682a73f55951880589633  NLA/NR02/GraphPrivate.lean
c8b21d897212ea723dbb57f512b97808b2944a13ec3ca302e4a1c807d6e68201  NLA/NR02/GraphCycle.lean
e875b681a28430fcc3cbb2cc2a084ea72d57ad7c0d78ac7d5b766d2ceb224a92  NLA/NR02/GraphObstruction.lean
45f33e51fa152fc5be11d47764f975f4d7e69f3d4aa8f4fa050ec0e8b1d65a4d  NLA/NR02/RankClosed.lean
bfdd07a3d1f7bb45aa2081f31f64319709c8504c05811a0aa25820796512e683  NLA/NR02/GraphLimit.lean
f1a9d45d51e05dfecd0456921aee22824e3131eaf3e36e091a20640073d20ddf  NLA/NR02/GraphLower.lean
c2972be735f2191f4c2a29e00f13c50a6c60e7d3277180fc28d99d8f369dbd2c  NLA/NR02/WedgeRank.lean
cccc5d439fe5e8ef6b003e2b5e1246e31ec94b856d7a94b59022482c86a04b91  NLA/NR02/MultiWedgeRank.lean
3ae4e945126eef95c42091e1444d71ccda237e23c63f1775c1e24f01d98a7a4d  NLA/NR02/BaseTransfer.lean
```
