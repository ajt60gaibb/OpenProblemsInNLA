# TR-23 Lean development

The [original statement](ORIGINAL.md#problem-statement), [coordinate
specification](NUMERICAL_TARGETS.md), and [Challenge](Challenge.lean)
state the exact counterexample to irreducibility. Two independent
[statement reviews](reviews/STATEMENT_BOUNDARY.md) approved the frozen
statement before the proof development.

[Solution.lean](Solution.lean) proves that the full complex sublevel in
ordered format `(3,3,3,2)` at threshold `62^(1/3)` has two proper
relatively Zariski-closed pieces that cover it. The proof establishes
the actual finite tensor rank and convergence of the root sequence.
A nonzero appended minor would force rank at least `4^N` in the N-th
power, so the minor equations vanish on the sublevel. A polynomial
Gram determinant of the augmented minor matrix then imposes
proportional slices wherever it is nonzero.

The first witness's rank bound uses the finite Fourier exchange,
three-mode coordinate matchings, polynomial interpolation, and a
finite rank batching argument. The second witness has an explicit
two-term decomposition. The mathematical counterexample and Fourier
exchange are due to Wenqi Zhu, Qiyuan Chen and Ping Nie.
[Written proof and finite certificate](https://github.com/erenup/asymptotic-rank-sublevels/tree/5e35de12ef4addb8ea26486e365de00146efdfce).

The companion Lean sources in [TR23/](TR23) retain their MIT notice.
Four equivalent tactic-name replacements in `ExchangePermutation.lean`
allow the pinned catalog compiler to run the original proof. The
[hashing dependencies](reviews/SOURCE_PROVENANCE.md) are copied from
the catalog's checked TR-28 project and retain their upstream notice.
[TR-23 upstream license](TR23/LICENSE) · [TR-28 upstream license](TR28/LICENSE).

From this directory, build with the pinned toolchain and manifest.

```sh
lake exe cache get
lake build Solution
```

[The replay script](reproduce.py) checks the exact dependency pins,
builds all local source modules into a fresh directory, and runs
separate positive and negative LeanCert kernel controls.

```sh
python3 reproduce.py --lean "$(lean --print-prefix)/bin/lean" \
  --packages .lake/packages --output /tmp/tr23-replay
```

The catalog status is `Lean verified`. See the [isolated Linux receipt](verification/linux-2026-12-08/README.md)
and the [independent replay and final review](../verification/independent-review-2026-12-25.md).
