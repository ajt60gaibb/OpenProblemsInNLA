# TR-28 Lean development

The [original statement](ORIGINAL.md#problem-statement), [coordinate
specification](NUMERICAL_TARGETS.md), and [Challenge](Challenge.lean)
state the complete Dicke subrank entropy formula. Two independent
[statement reviews](reviews/STATEMENT_BOUNDARY.md) approved the frozen
boundary before the proof development.

The current proofs establish the following results.

- Every grouped power has a greatest admissible natural subrank.
- The subrank is supermultiplicative in the power and its logarithmic
  rate has a limit. It remains bounded above by the entropy computed
  from the multiplicities.
- The finite upper bound applies to every admissible diagonal
  restriction with arbitrary independent complex maps.
- The two-mode case attains the exact entropy rate.
- The balanced joint-type cardinality loses only a fixed polynomial
  factor. The finite coset log-fiber entropy is supermodular, and the
  standard rational permutation action on zero-sum coordinates is
  irreducible. The integer support labeling is tight, and its one-mode marginal sizes are exact.

The shared-mode collision estimate is proved for every rational
difference subspace. The project also proves the finite average-free
sphere construction and its quantitative finite-field version, exact
single-edge and shared-mode pair survival counts, and modular rank
transfer for columns drawn from any fixed finite integer alphabet.

The universal lower bound for three or more modes still requires
assembling the finite-field collision and isolation estimates into
actual Dicke restrictions and proving their asymptotic rate. The catalog
status is `Solved` on the strength of the written proof.

The six files under [`TR28/`](TR28) are byte-identical upstream Lean
sources from Zhu, Liu, Zou, and Nie at the pinned revision. Their
[MIT notice](TR28/LICENSE) applies to those files.
[Written proof and upstream Lean core](https://github.com/erenup/dicke-tensor-subrank/tree/e344c05618a8a76941fc6dc166b22ed54384f6cf).

The development compiles with pinned Lean 4.33.1 and the checked-in Lake
manifest. From this directory:

```sh
lake exe cache get
lake build NLA.TR28.TwoMode NLA.TR28.BalancedType NLA.TR28.DickeEntropy
lake build NLA.TR28.AverageFreeMod NLA.TR28.RankTransfer
```

A fresh local replay compiled 19 project modules and ran a separate
[LeanCert consumer](verification/local-checkpoint-2026-12-07/Audit.lean.txt).
Its [kernel log](verification/local-checkpoint-2026-12-07/kernel.log)
reports only the three standard foundational axioms for the stated
partial results.

The second [local kernel replay](verification/local-collision-2026-12-07/kernel.log)
checks the collision entropy, sphere and finite-field average-free
constructions, both hash counts, and the modular-rank transfer lemma. The modular-rank transfer was
implemented independently by the Codex reviewer `/root/spectral`.
