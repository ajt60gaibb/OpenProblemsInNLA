# TR-29 Lean proof

[`Target.lean`](NLA/TR29/Target.lean) expresses the full
[original problem](ORIGINAL.md#problem-statement) in ordered tensor
coordinates. A coordinate specifies one of the two basis vectors in every
mode. Each summand uses one vector repeated throughout each fixed block.
The product of W tensors has coefficient one exactly when each block
contains one occurrence of the second basis vector.

[`NLA.TR29.target`](Solution.lean) proves the original quantifiers
`k ≥ 2` and `d i ≥ 3`, the existence of a complex decomposition with
`2^(k-1) * (∑ i, d i - 2*k + 2)` terms, and the matching lower bound
for every exact decomposition.

- The [upper bound](NLA/TR29/Upper.lean) uses Zhu and Nie's lattice and
  character construction. The quotient has the exact required order,
  and complex roots absorb the weights into the first block.
- [Affine moments](NLA/TR29/Moments.lean) follow from an explicit coordinate
  change on the ordered coefficients. The moment rule holds on the whole
  degree box for arbitrary exact decompositions, including repeated or
  zero nodes and zero weights.
- The [lower bound](NLA/TR29/Lower.lean) uses one rational chart for all
  coordinates. The [chart construction](NLA/TR29/AntiPolynomial.lean)
  clears denominators in each anti-diagonal matrix, specializes all but
  one variable to establish a nonzero determinant, then chooses finite
  parameters simultaneously avoiding poles and all determinant zeros.
  Orthogonal nonsingular Gram blocks give the exact term count.

The six Lean files under [`TR29/`](TR29) are byte-identical to Zhu and
Nie's pinned MIT-licensed formal algebraic core. The local
[license notice](TR29/LICENSE) applies to those six files. The catalog
proof completes the statement and the bridges from the written proof
to the actual tensor rank.
[Zhu and Nie, Sections 1–8 and upstream Lean core](https://github.com/erenup/w-tensor-product-rank/tree/b60a62dd7fc4595fa82dafdd56649e462440b38f) · [Canino, Casarotti and Santarsiero, Theorem 1.1](https://arxiv.org/html/2512.05828v1).

## Reproduction

From this directory with the pinned Lean version and a populated Lake cache:

```sh
lake exe cache get
lake build Solution LeanCert.Tactic.Verification
python3 reproduce.py --lean "$(elan which lean)" \
  --packages .lake/packages --output /absolute/path/to/new-output
```

The [local replay](verification/local-2026-12-07/README.md) builds fresh
project objects, checks each dependency
revision, and runs a separate LeanCert consumer against the Solution and
the Challenge. The Solution theorem passes kernel trust and reports only
`propext`, `Classical.choice` and `Quot.sound`. The Challenge declaration
elaborates and the consumer rejects its `sorryAx`.

The [Comparator configuration](comparator.json) compares the sole theorem
`NLA.TR29.target` against its exact Challenge type. Independent reviews approved the
[frozen statement](reviews/STATEMENT_BOUNDARY.md) and [proof sources](reviews/FULL_SOURCE.md).
The [isolated Linux receipt](verification/linux-2026-12-07/README.md)
records Comparator, raw-kernel replay and LeanCert verification of the
same proof files. The catalog records TR-29 as `Lean verified` on
7 December 2026.

From the repository root on a [supported Linux host](../../../tools/lean/HARNESS.md):

```sh
tools/lean/bootstrap.sh /absolute/path/to/new-tools
tools/lean/verify.sh tensor-computations/TR-29/lean /absolute/path/to/new-tools
```
