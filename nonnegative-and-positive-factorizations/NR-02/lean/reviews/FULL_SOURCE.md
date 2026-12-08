# NR-02 independent final proof-source reviews

Two Codex AI reviewers, `/root` and `/root/tr28_referee`, approve the full
proof at `b7052f996f8df7b6af4f7a4abfe94a68626c5cb9`. Neither implemented the
NR-02 proof modules. The [statement-first review](STATEMENT_BOUNDARY.md)
records the immutable target and the corresponding canonical page.

- `Solution.lean` has SHA-256
  `ccfa4ca7f2dc94cbee5f030de248bd713498def7bcafd0a70efde889ea9d619e`.
  Its theorem exports the original strict inequality for full real slack
  matrices. The two polytopes are identical, which suffices to refute the
  universal equality. Every facet and every extreme point is included.
- The real rank proof uses the explicit graph generators for the upper
  bounds. On the exact one- and two-block limit matrices, private star
  generators and an alternating cycle force a contribution from a
  generator unused by the stars. The two-block proof excludes two such
  generators by choosing the two stack labels independently. Closedness
  of fixed-width real nonnegative factorization then gives both exact
  ranks at one sufficiently large parameter. `GraphLower.lean` has
  SHA-256 `f1a9d45d51e05dfecd0456921aee22824e3131eaf3e36e091a20640073d20ddf`.
- The explicit real base has eleven coordinates, 37 irredundant rows and
  39 distinct extreme points. The minimum table gives its convex-hull
  description, with exact coordinate-facet slacks matching the graph
  matrix. Deletion witnesses establish irredundancy and strict feasibility
  proves nonempty interior. `BaseGeometry.lean` has SHA-256
  `cdba2a3bb2ed32bbc3ee32732aa8bd8ebcb44a505e2c4d319e124083138684c2`.
- Simultaneous wedges replace each omitted facet with two endpoint
  facets. Their full presentation and complete vertex enumeration are
  verified, including equal endpoint choices when an interval collapses.
  Repeated endpoint columns have the same rank as the actual vertex
  columns. The one-factor and square ranks increase by two and four per
  omitted facet, respectively. The strict gap therefore persists for the
  full real slack matrices. `BaseTransfer.lean` has SHA-256
  `3ae4e945126eef95c42091e1444d71ccda237e23c63f1775c1e24f01d98a7a4d`.

Both reviewers inspected the local receipt. Its 31 input hashes match
this source. The positive LeanCert check used only the standard axioms,
and the deliberate Challenge placeholder was rejected for `sorryAx`.
The local source review and replay are separate from the isolated Linux
verification. [Local replay receipt](../verification/local-2026-12-07/result.json).

The proof adapts Minhao Liu's construction and the catalog's limiting
argument. [Liu's paper](https://arxiv.org/html/2611.33631v1) ·
[Catalog proof note](../../solution.md).
