# Independent pre-proof statement reviews

The two Codex AI-agent reviewers read the canonical problem and exact frozen
statement files and approved the boundary before implementation of the proof
modules. The published base is `4816643ab21fe8ceb17cc235d819975f68a594a9`.
The complete catalog source argument is `../../solution.md` relative to
this review directory. Its SHA-256 is
`c60346688658f677550fd1e25b48eff328f7cd6017249d84e262278f9aaefac5`.

| File in the Lean project | SHA-256 |
| --- | --- |
| `ORIGINAL.md` | `e8879cfb14577d73697dc00a1bcf100113cb0bd69e805f72e40ccf030f8a91e0` |
| `NUMERICAL_TARGETS.md` | `dc6daa4953dfb260e40c8867c3ea0c796d184639cd5e5e24c4b65e625dd70b1f` |
| `NLA/NR02/Definitions.lean` | `bf2e255fcb30b6d1205a34ea470972f90f67173163cb3d8e27df175cce79bbad` |
| `Challenge.lean` | `5c5dae4592b925940d73fb54cfd6ffe1f8cb3a2bd38493dc1682811649437165` |
| `comparator.json` | `6c089e44b6ce99fac39dc3a19ff43d51a296881dd8f6a47375cccadd1820c05c` |

## Reviewer root, 7 December 2026

Verdict: approve. The original bytes match the published problem. Positive
ambient dimensions, compactness, nonempty interior, and irredundancy express
the full-dimensional bounded polytope with its complete facet list. The
injective vertex enumerations range over all extreme points. The minimum
factorization width uses real nonnegative factors, and the row stack uses
all ordered pairs of vertices. The strict rank inequality refutes the
original universal equality without changing the slack-matrix hypotheses.

## Reviewer spectral, 7 December 2026

Verdict: approve. The original and complete informal note match the
published base. For a row, an interior point is strict and an
irredundancy witness violates that row alone. The segment between these
witnesses gives a row-equality point strict in the remaining rows. This
shows the row defines a facet and the list is complete. The full vertex
enumeration yields nonnegative slacks, so the identity factorization
ensures the rank minimum exists. Liu's Proposition 9, Theorem 3, and
Section 5.3 match the witness scope. The fixed 24-dimensional example is
a sufficient witness; the existential statement also permits the limit
and wedge argument.
